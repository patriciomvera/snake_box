import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s32801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98959939239947) (lf 57349) (lf 57349)) (node (lf 10773348927599370608674) (lf 1035913683047759900) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314768067) (lf 1008916274136809530) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419117745) (lf 1130534359763107882) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10537279629) (lf 1026930675532202056) (lf 10537279629) (lf 10537279629)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1117015860944044096) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 999903580276899852) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626131) (lf 702645108646051864) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 1080962874132086836) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418591) (lf 1008923972731666518) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 1071961175925571620) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 8855337958876459368472) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570650179) (lf 900819985864589366) (lf 5570650179) (lf 5570650179)) (node (lf 8121000009) (lf 1080990362862747750) (lf 8121000009) (lf 8121000009)) (lf 3539315))) (node (node (node (lf 1335443) (lf 98964502642699) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 1117012562409111610) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 138004682752110) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1053962168901124186) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 1116987273641459756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761481) (lf 136347898544192) (lf 1761481) (lf 1761481)) (node (lf 3227913) (lf 909831588266197012) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 8043555118842196099096) (lf 47832447000599) (lf 47832447000599)) (node (lf 846776247694688404) (lf 8633977045384704884788) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17248821457) (lf 8412724223781565628506) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 8191291214212866113584) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 981868290106933272) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543875) (lf 8855337975369133785142) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498218) (lf 1130525561388253192) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506559))) (node (node (node (lf 10000375941) (lf 123151745237003) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 8486484144393913319452) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192777) (lf 1080992560946430010) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 828750301493461000) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 123153758814219) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8412697176895033917484) (lf 12819226791) (lf 12819226791)) (node (lf 16711753881) (lf 8412724213885960978504) (lf 16711753881) (lf 16711753881)) (node (lf 3211543) (lf 855771900465643546) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 819738698957897752) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 9150566944242804670516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442819) (lf 1053962168028708954) (lf 15772442819) (lf 15772442819)) (node (lf 3359063) (lf 1071978769856446558) (lf 3359063) (lf 3359063))) (node (node (lf 35736342732825) (lf 1053925884144992280) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503909059) (lf 981884782781349942) (lf 15503909059) (lf 15503909059)) (node (lf 69826572574827) (lf 138001461198870) (lf 69826572574827) (lf 69826572574827)) (lf 85765799510027))) (node (node (node (lf 13490135177) (lf 119852807749643) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 9150620974244193681436) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1026938369496236096) (lf 5839151123) (lf 5839151123)) (node (lf 2056411) (lf 8191291192222633558024) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 1117019159478976523) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 8855491092258906521644) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868826) (lf 9150639012831959007304) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227941) (lf 855777398426517536) (lf 3227941) (lf 3227941))) (node (node (lf 10805780617) (lf 1116976278525132824) (lf 10805780617) (lf 10805780617)) (node (lf 172627285327898) (lf 1035926878798266420) (lf 172627285327898) (lf 172627285327898)) (node (lf 16040911075) (lf 9150666047623862812768) (lf 16040911075) (lf 16040911075)) (lf 3457381)) (node (node (lf 2886000675) (lf 819740898383806492) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 9150639002936354357302) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994799) (lf 138001058660388) (lf 131407411994799) (lf 131407411994799)) (lf 1116978477548142603)))) (node (node (node (node (lf 548869) (lf 981883684142137396) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 900805692213428252) (lf 12148056227) (lf 12148056227)) (node (lf 14027415693) (lf 1080973869248479290) (lf 14027415693) (lf 14027415693)) (node (lf 9445818464107209818288) (lf 1130514568956166192) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11610988677) (lf 1080973869248479243) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510409228) (lf 900814488306401324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1540295949585891350) (lf 1080989262411497536) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3252619) (lf 7674521155976508391444) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 8264843990133075312664) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 963869282075672628) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008928926708973774) (lf 9150611998930776129622) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309873) (lf 909828291207708714) (lf 3309873) (lf 3309873))) (node (node (lf 1946378253) (lf 8265105198911463276568) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 1026920777310011446) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 1117024657439916144) (lf 61030076604459) (lf 61030076604459)) (lf 3424633))) (node (node (node (lf 872488965) (lf 963870381587218443) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150485866255372320796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1080987063388209210) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 119855223881739) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 16711868617) (lf 8486466154184659615816) (lf 16711868617) (lf 16711868617)) (node (lf 3293453) (lf 6493974572352735019030) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 6715425574329711493144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396146124410372118) (lf 8043744285419708792884) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 122058542874718) (lf 3506491) (lf 3506491))) (node (node (lf 846764701413228692) (lf 8855446045267516456984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495621) (lf 8265105215404137693238) (lf 13490495621) (lf 13490495621)) (node (lf 16175177963) (lf 138001461116940) (lf 16175177963) (lf 16175177963)) (lf 900803493189844999))) (node (node (node (lf 13221666949) (lf 125353654517818) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 8412724189696705167388) (lf 12416589989) (lf 12416589989)) (node (lf 15101206729) (lf 136347898544186) (lf 15101206729) (lf 15101206729)) (node (lf 16712130775) (lf 8781370829800298774536) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879587985) (lf 1053967666459263076) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 6376087627) (lf 9150593976835685220424) (lf 6376087627) (lf 6376087627)) (node (lf 3408153) (lf 104465953931290) (lf 3408153) (lf 3408153))) (node (node (lf 88520954929301) (lf 8412535036313332006936) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 8634085131775761973300) (lf 12416639157) (lf 12416639157)) (node (lf 6778806309) (lf 8486529217773582450784) (lf 6778806309) (lf 6778806309)) (lf 3391835)) (node (node (lf 53330676293657) (lf 8412490002516081475612) (lf 53330676293657) (lf 53330676293657)) (node (lf 126458200129730) (lf 8855446061760190873654) (lf 126458200129730) (lf 126458200129730)) (node (lf 69826438324327) (lf 1130500273828397082) (lf 69826438324327) (lf 69826438324327)) (lf 981870486713761803))) (node (node (node (lf 221195) (lf 126450682822667) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 1080949680932519964) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728707) (lf 1117010363385823296) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 6272586616372495335436) (lf 2105581) (lf 2105581))) (node (node (lf 12013723795) (lf 1080992560946429963) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1080958477025542188) (lf 3691421747) (lf 3691421747)) (node (lf 745501) (lf 1117002667207360584) (lf 745501) (lf 745501)) (node (lf 3260711) (lf 882806692772347936) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 981868287690801176) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9150666023434607001652) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 8855473108646722584676) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 15235063971) (lf 8264961085922410414108) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1116992771602710582) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317913600174) (lf 1130496976098770982) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 94561892663307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798285323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1026906483658850332) (lf 11611185285) (lf 11611185285)) (node (lf 15906414733) (lf 1008923970718318650) (lf 15906414733) (lf 15906414733)) (node (lf 974899) (lf 16845881528) (lf 974899) (lf 974899))) (node (node (lf 139271) (lf 1035945568885194759) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 1116987273641410604) (lf 103915728511141) (lf 103915728511141)) (node (lf 1827031) (lf 1080990361923141696) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))) (node (node (lf 12147957909) (lf 8855139800492854706200) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 1035926877187342388) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610177982670) (lf 9150621006130030886998) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473717) (lf 909831589742592042) (lf 3473717) (lf 3473717))) (node (node (lf 1946329101) (lf 8855401009271242670104) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 1116992771199598646) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 1130493675550572552) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1080963973643681803) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 8412679153700431380508) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 1053967664244621370) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 828744803935240200) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 1026943869671735392) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 900814491930394668) (lf 7449468967) (lf 7449468967)) (node (lf 2040033) (lf 963880279876485192) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 855777397755428886) (lf 3260687) (lf 3260687))) (node (node (lf 100065759912082) (lf 7896017195049270280216) (lf 100065759912082) (lf 100065759912082)) (node (lf 1396180759362191382) (lf 8634040095779488186420) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7181459523) (lf 9150612001129799385178) (lf 7181459523) (lf 7181459523)) (node (lf 3408193) (lf 999910180299456586) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 8855464059666025971736) (lf 2214846491) (lf 2214846491)) (node (lf 1876165) (lf 8855401025763917086774) (lf 1876165) (lf 1876165)) (node (lf 16175177957) (lf 1130496974890811412) (lf 16175177957) (lf 16175177957)) (lf 1008889885857349643))) (node (node (node (lf 319495) (lf 128649974464523) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 9150593952646429409308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16174948497) (lf 1026930672914726976) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 936849886690279432) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1117018059967332359) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8634103141776224976940) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909905947) (lf 8855464086054305038408) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 1071961175254482970) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 900803493190123544) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622839) (lf 8486529193584326639668) (lf 16711622839) (lf 16711622839)) (node (lf 129757741859012) (lf 1026943868799320160) (lf 129757741859012) (lf 129757741859012)) (lf 3211615)) (node (node (lf 123705863938193) (lf 8043591149838238384156) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416069) (lf 8634103147273783115830) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 1130496975696117792) (lf 69826438291503) (lf 69826438291503)) (lf 1026906483658555403))) (node (node (node (lf 1269899) (lf 8456241163) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8264952087519248678956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 1035947767908483136) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 828750301761896460) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 128651317035019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034775) (lf 8855419057754612645974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 882809991307231264) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 1053925882802470936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564846) (lf 963870381587251254) (lf 1564846) (lf 1564846)) (node (lf 7584145509) (lf 9150639028225121796196) (lf 7584145509) (lf 7584145509)) (lf 3285391)) (node (node (lf 12013887651) (lf 9150404801462079504412) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 123151745286202) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211025) (lf 1130514568285077542) (lf 7584211025) (lf 7584211025)) (lf 1035922479140667403)))) (node (node (node (node (lf 1597573) (lf 1080962874132037643) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1116978477548437532) (lf 15369281669) (lf 15369281669)) (node (lf 129755929673868) (lf 1008926169741606970) (lf 129755929673868) (lf 129755929673868)) (node (lf 1666396739890462770) (lf 138001864179780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 981879282807078956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761431) (lf 1117021358502264896) (lf 1761431) (lf 1761431)) (node (lf 3547567) (lf 855774099086278676) (lf 3547567) (lf 3547567))) (node (node (lf 6641530511650192507012) (lf 774702702684110872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332689952801) (lf 1053959969005453398) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 8781559999676346351658) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638235) (lf 8412697165899917639704) (lf 103914654638235) (lf 103914654638235)) (node (lf 13490495683) (lf 8265042165009354391606) (lf 13490495683) (lf 13490495683)) (node (lf 131407411962027) (lf 138001058430984) (lf 131407411962027) (lf 131407411962027)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 109960491499578) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 9150548916650155622428) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827023) (lf 1053968763756265530) (lf 1827023) (lf 1827023)) (node (lf 8121147447) (lf 7674539163777948139528) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 1080987065200279648) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 8486466138791496826924) (lf 16040468655) (lf 16040468655)) (node (lf 2039961) (lf 8634058121173113978952) (lf 2039961) (lf 2039961)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157))) (node (node (lf 117659959222418) (lf 8633886957998994522136) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 8265123228703135580212) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 9150621008329054142554) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 999906882167226436) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 9150620972045170425880) (lf 6375596059) (lf 6375596059)) (node (lf 15503794371) (lf 8412697182392592056374) (lf 15503794371) (lf 15503794371)) (node (lf 15906676909) (lf 1130534358286712852) (lf 15906676909) (lf 15906676909)) (lf 1116976279800709144))) (node (node (node (lf 9731907717) (lf 136348770959418) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275464) (lf 8855464061865049227292) (lf 101166882275464) (lf 101166882275464)) (node (lf 8855446076609906933904) (lf 1117002666804314176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130745) (lf 999903580008464392) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1053968763756265483) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 8634112148975479734316) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 8855473093253559795784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 6272640670563140157472) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349909) (lf 1026904284635545624) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116994424628740248) (lf 1026919679543509044) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 129757741613220) (lf 1035951068054077536) (lf 129757741613220) (lf 129757741613220)) (lf 3514795)) (node (node (lf 123156108083344) (lf 8855247889082935050268) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399365) (lf 8855473083357955145782) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090799) (lf 1130534359092019232) (lf 132507192090799) (lf 132507192090799)) (lf 1053928081825431563))) (node (node (node (lf 80999653353768227677749252) (lf 981894679258415176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7379517379178834346028) (lf 1417261) (lf 1417261)) (node (lf 1728661) (lf 1026943867054456896) (lf 1728661) (lf 1728661)) (node (lf 17249018097) (lf 104465953816588) (lf 17249018097) (lf 17249018097))) (node (node (lf 29138736029701) (lf 136347898544139) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 8486511197877514797142) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 8781650066171335786528) (lf 3375405) (lf 3375405))) (node (node (lf 981870491076804746) (lf 8265042148516679974936) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 21475368992) (lf 1053942375476838454) (lf 21475368992) (lf 21475368992)) (node (lf 7584145481) (lf 1117018060370149476) (lf 7584145481) (lf 7584145481)) (lf 3359091)) (node (node (lf 55528894275619) (lf 963856087936090140) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 131948912050234) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363537) (lf 138001461362730) (lf 141303419363537) (lf 141303419363537)) (lf 1116987273641295879))))) (node (node (node (node (node (lf 90117) (lf 98960341893131) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 1080949679992553500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 1026930672914726970) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731837136) (lf 138001058758704) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11611021453) (lf 1035937872303685639) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458404) (lf 8633895976193365557292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641470487) (lf 123153758814272) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 1071961174314958860) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 7379400274593406222360) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1116991671687921716) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 8486529212276024311894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 8781442903887011250214) (lf 3178801) (lf 3178801))) (node (node (lf 2214830107) (lf 9150485864056349065240) (lf 2214830107) (lf 2214830107)) (node (lf 1614019) (lf 963870381587300406) (lf 1614019) (lf 1614019)) (node (lf 8121098313) (lf 1117019159881777254) (lf 8121098313) (lf 8121098313)) (lf 3252619))) (node (node (node (lf 1597587) (lf 100059450884107) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 8412616103305648078876) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449747535) (lf 119855223881786) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130514570298343492) (lf 2056419) (lf 2056419))) (node (node (lf 113261375783050) (lf 1080983766665396314) (lf 113261375783050) (lf 113261375783050)) (node (lf 8707709976289488437388) (lf 94566456229932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2040023) (lf 8043744296414825070664) (lf 2040023) (lf 2040023)) (node (lf 3178765) (lf 999903580813770772) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 8412490000317058220056) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163456660) (lf 8855337974269622157364) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101206689) (lf 8486511200076538052698) (lf 15101206689) (lf 15101206689)) (node (lf 3391803) (lf 107764891713604) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 8412724187497681911832) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543875) (lf 9150485880549023481910) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234301610) (lf 1130534357481406472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539327))) (node (node (node (lf 11074117765) (lf 123154631229498) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 8855419025868775440412) (lf 12416589991) (lf 12416589991)) (node (lf 14027448521) (lf 1117021358502264890) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 855771899257683976) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 123154631475296) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253129368) (lf 8486511190180933402696) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3227927) (lf 8191075029336124031002) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 7379517368183718068248) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 981883683269722164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 9150666044325327929434) (lf 15772442787) (lf 15772442787)) (node (lf 3408215) (lf 7674755369545411149892) (lf 3408215) (lf 3408215))) (node (node (lf 53328528777241) (lf 9150666008041444212760) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503909071) (lf 8412724203990356328502) (lf 15503909071) (lf 15503909071)) (node (lf 69826572574823) (lf 1130534358420930582) (lf 69826572574823) (lf 69826572574823)) (lf 85766202163211))) (node (node (node (lf 900803498022609028) (lf 119856096297024) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 58827831894059) (lf 1035913684658733084) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 1035945568885194816) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 9150638997438796218412) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331803290) (lf 1053952272424058952) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 828759099197227040) (lf 3162407) (lf 3162407))) (node (node (lf 12416458905) (lf 83571339903000) (lf 12416458905) (lf 12416458905)) (node (lf 1414162721943142426) (lf 8855491096656953032756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526567) (lf 1080987064327864416) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 11208532131) (lf 7379517370382741323804) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 1053942376819408950) (lf 1646729) (lf 1646729)) (node (lf 1080995317913796814) (lf 138001461313572) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1116978478823964700)))) (node (node (node (node (lf 286727) (lf 1008905279020367879) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 963856087936139292) (lf 15369281699) (lf 15369281699)) (node (lf 13624713357) (lf 1117002666804314170) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731607728) (lf 1130517867491098672) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11611119757) (lf 1080973871060746312) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292645) (lf 1008900880973905964) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540295950055694358) (lf 1117018059967332416) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3260675) (lf 6272586620770541846548) (lf 3260675) (lf 3260675))) (node (node (lf 10537345173) (lf 8412417942723020161048) (lf 10537345173) (lf 10537345173)) (node (lf 101716973740181) (lf 981883680853590068) (lf 101716973740181) (lf 101716973740181)) (node (lf 123160269373654) (lf 1026938371241181270) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375413) (lf 999900283755282474) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 8412679151501408124952) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 1035927976698970166) (lf 1663171) (lf 1663171)) (node (lf 1630363545429098570) (lf 1130485978969063432) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 981884780365135883) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 900805695837372444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 1117015860944044090) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 1130534363252768862) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 119856096591962) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8486403088396713525292) (lf 7449485359) (lf 7449485359)) (node (lf 14430052505) (lf 8634040106774604464200) (lf 14430052505) (lf 14430052505)) (node (lf 3162383) (lf 828750302432985110) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 810731499703140376) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396180759362289702) (lf 8265105214304626065460) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6913040483) (lf 1008926171754922074) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 130854635896942) (lf 3522875) (lf 3522875))) (node (node (lf 846764701413228684) (lf 9150593950447406153752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369576645) (lf 8412679167994082541622) (lf 15369576645) (lf 15369576645)) (node (lf 15906726117) (lf 1130514566540247052) (lf 15906726117) (lf 15906726117)) (lf 900803493189845003))) (node (node (node (lf 13221798021) (lf 126450682773515) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 8486511165991677591580) (lf 11879620745) (lf 11879620745)) (node (lf 16174948553) (lf 963880277192015936) (lf 16174948553) (lf 16174948553)) (node (lf 16712130743) (lf 855777396815904776) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 1080989262411497479) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087579) (lf 1008916276150272072) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 936849887898239002) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 8486322012608304431128) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 8855446060660679245876) (lf 101717107974297) (lf 101717107974297)) (node (lf 6778560549) (lf 8634103170363527299168) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 53330676293649) (lf 9150359765465805717532) (lf 53330676293649) (lf 53330676293649)) (node (lf 126458200178888) (lf 9150593966940080570422) (lf 126458200178888) (lf 126458200178888)) (node (lf 69826438324303) (lf 138001461231642) (lf 69826438324303) (lf 69826438324303)) (lf 981870490002604060))) (node (node (node (lf 352267) (lf 128649974513675) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 1116978477951549468) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728659) (lf 117656200593472) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 1080992562758418538) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1116987274044571692) (lf 3959857203) (lf 3959857203)) (node (lf 794653) (lf 8265123247394833252438) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 936849888300892192) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 1008889885857677336) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915929829532) (lf 1080962875072053300) (lf 103915929829532) (lf 103915929829532)) (node (lf 16040911015) (lf 9150621013826612281444) (lf 16040911015) (lf 16040911015)) (lf 3457387)) (node (node (lf 11476983971) (lf 8412535038512355262492) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 109955995140154) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317645164718) (lf 1130500274633703462) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 900814488306286599)))) (node (node (node (node (lf 1138821) (lf 1026919680415924276) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1035913683047809052) (lf 15369347237) (lf 15369347237)) (node (lf 129756332376260) (lf 1026938369496236090) (lf 129756332376260) (lf 129756332376260)) (node (lf 811091) (lf 138002669437008) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1035945568885194763) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577716439) (lf 1117019159478976576) (lf 16577716439) (lf 16577716439)) (node (lf 3416479) (lf 828750302298767380) (lf 3416479) (lf 3416479))) (node (node (lf 10537312389) (lf 9150287705672744402968) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447589) (lf 1053941275965259828) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 1035945570495938646) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 936853187506864170) (lf 3506485) (lf 3506485))) (node (node (lf 10477894764999764770828) (lf 9150548914451132366872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 100064014368822) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 1130494775062216712) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 100064014286859) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 8486466129995403804700) (lf 12282355879) (lf 12282355879)) (node (lf 1695947) (lf 1080989262411497530) (lf 1695947) (lf 1695947)) (node (lf 8523817079) (lf 855766401699463176) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 8043744281021662281772) (lf 11879702699) (lf 11879702699)) (node (lf 1843353) (lf 8265123239698251857992) (lf 1843353) (lf 1843353)) (node (lf 3293455) (lf 104465953898518) (lf 3293455) (lf 3293455))) (node (node (lf 117657945956498) (lf 8264952076524132401176) (lf 117657945956498) (lf 117657945956498)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 1026940570264436826) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 999913478834339920) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 9150611964845915668504) (lf 2214846487) (lf 2214846487)) (node (lf 1613957) (lf 9150548930943806783542) (lf 1613957) (lf 1613957)) (node (lf 1974509) (lf 1130500273425743892) (lf 1974509) (lf 1974509)) (lf 1008889888743620632))) (node (node (node (lf 1122313) (lf 131948912001035) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 1008892086894460956) (lf 101166882275492) (lf 101166882275492)) (node (lf 132506252353737) (lf 1035937872303685696) (lf 132506252353737) (lf 132506252353737)) (node (lf 1117028512710705334) (lf 999900281473581064) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1543675923) (lf 1117018059967332363) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8855464070661142249516) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909840411) (lf 9150611991234194735176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7674728324857902694426) (lf 3277083) (lf 3277083))) (node (node (lf 10805780631) (lf 963853888912834584) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 8634103146174271488052) (lf 12416622745) (lf 12416622745)) (node (lf 129757741858980) (lf 8634112177562782056544) (lf 129757741858980) (lf 129757741858980)) (lf 3244383)) (node (node (lf 88521156264080) (lf 8264952078723155656732) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120437257) (lf 8855464076158700388406) (lf 44535120437257) (lf 44535120437257)) (node (lf 110620845065368920025317422) (lf 1130500274231050272) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026906486276390940))) (node (node (node (lf 1400971) (lf 963880277192015879) (lf 1400971) (lf 1400971)) (node (lf 1053937981860438154) (lf 8412526040109193527340) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698569923) (lf 1080983764853276736) (lf 14698569923) (lf 14698569923)) (node (lf 210015244697710) (lf 855771899526119436) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1220629) (lf 1117024657037197323) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034767) (lf 9150566962934502342742) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 909831589071503392) (lf 3244331) (lf 3244331))) (node (node (lf 120407060603027) (lf 1080947480969347096) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819284142) (lf 981884780365168694) (lf 12819284142) (lf 12819284142)) (node (lf 8121016421) (lf 1053967665586847844) (lf 8121016421) (lf 8121016421)) (lf 3309935)) (node (node (lf 15235113123) (lf 819740902544556060) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 125351036977210) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584210993) (lf 1130525563401519142) (lf 7584210993) (lf 7584210993)) (lf 1035922481624170540)))) (node (node (node (node (lf 1204363) (lf 1080962875944468532) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 85770363207708) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756332327052) (lf 1026940568519524410) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056439) (lf 138002266832970) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 1026940571136852058) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1026915279751872556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16577650839) (lf 128651317035072) (lf 16577650839) (lf 16577650839)) (node (lf 3383707) (lf 855777397621211156) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 774702703086764056) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 8265042163909842763828) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15101321425) (lf 9150666042126304673878) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 104465954111536) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 8634058094784834912280) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495683) (lf 8412616117599299239990) (lf 13490495683) (lf 13490495683)) (node (lf 131407411765419) (lf 138001461084168) (lf 131407411765419) (lf 131407411765419)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 117653516009483) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 963856090620674076) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1958095) (lf 1080990361923141690) (lf 1958095) (lf 1958095)) (node (lf 8523800679) (lf 6125039683181291503624) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 1117015860944044039) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8634040091381441675308) (lf 11745452199) (lf 11745452199)) (node (lf 16711950537) (lf 8855419050058031251528) (lf 16711950537) (lf 16711950537)) (node (lf 3227925) (lf 999903580947988502) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 8855247886883911794712) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8412697181293080428596) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772475619) (lf 1035947769519194202) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 999910180702109770) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 1035911485635477528) (lf 6375596055) (lf 6375596055)) (node (lf 15503843529) (lf 8486484158687564480566) (lf 15503843529) (lf 15503843529)) (node (lf 1941677) (lf 1130494776001740822) (lf 1941677) (lf 1941677)) (lf 774704900767711243))) (node (node (node (lf 10268778629) (lf 8456192011) (lf 10268778629) (lf 10268778629)) (node (lf 101166882259080) (lf 9150611967044938924060) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 109959619084352) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 7453367386077380771848) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570224147) (lf 1053968765970890854) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 8855473077860397006892) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 9150620998433449492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 6494001599448057430048) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 1035911484024504344) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 8634112153373526245428) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 8855491120846208843872) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 1335331) (lf 9150395794262824747036) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 9150620988537844842550) (lf 1646789) (lf 1646789)) (node (lf 132507192058063) (lf 1130494776941264932) (lf 132507192058063) (lf 132507192058063)) (lf 1080949679992307723))) (node (node (node (lf 9887580933094851559428) (lf 1008916274136809479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 14161584277) (lf 1035951066443415616) (lf 14161584277) (lf 14161584277)) (node (lf 17249018081) (lf 936849886958714892) (lf 17249018081) (lf 17249018081))) (node (node (lf 83417800140907063963435012) (lf 136348771008632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 819754100241744018) (lf 900818886352912436) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364451415) (lf 8634085150467459645526) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 104465954013220) (lf 3391789) (lf 3391789))) (node (node (lf 119857170497674) (lf 8412616101106624823320) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926222913568) (lf 1080963973643714614) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016393) (lf 8855491124144743727206) (lf 8121016393) (lf 8121016393)) (lf 3391859)) (node (node (lf 29140078338053) (lf 981870486714007580) (lf 29140078338053) (lf 29140078338053)) (node (lf 15772246211) (lf 136347495432250) (lf 15772246211) (lf 15772246211)) (node (lf 141303419363505) (lf 1130514568553513002) (lf 141303419363505) (lf 141303419363505)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 155653) (lf 900818890849321012) (lf 155653) (lf 155653)) (node (lf 10773348927599370608644) (lf 1116978477548388380) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027415749) (lf 1035937872303685690) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011731837104) (lf 138001461411888) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293049477) (lf 1035937874786959432) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 9150404810258172526636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1540295950055694418) (lf 1035953265466703936) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 12147925139) (lf 7895909108658213191704) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 98964502691892) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195735) (lf 8634103164865969160278) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 8781442906086034505770) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 900803496814116888) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 981884780365217846) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 9150666053121420951658) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 1597603) (lf 100059853537291) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 8486403079600620503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130517869235929162) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 1117012562409111563) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 1761433) (lf 8265105225299742343240) (lf 1761433) (lf 1761433)) (node (lf 3195149) (lf 8781650059574266019860) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 9150359763266782461976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 17248821409) (lf 8634085152666482901082) (lf 17248821409) (lf 17248821409)) (node (lf 3440955) (lf 111063426596938) (lf 3440955) (lf 3440955))) (node (node (lf 103914386137229) (lf 8486511163792654336024) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 900819989488533558) (lf 1646789) (lf 1646789)) (node (lf 9224435015574619766954) (lf 1130496974353940492) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 702645106632753163))) (node (node (node (lf 13221601413) (lf 125351036928007) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 9150566931048665137180) (lf 11879637129) (lf 11879637129)) (node (lf 16174948559) (lf 1117024657037197370) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 7453205256490795139080) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 1035953265466703883) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 981879285223211052) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 8634085142770878251080) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685140) (lf 7896026202248525037592) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651826838) (lf 8412724202890844700724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8634112179769926238370) (lf 1080983765792981082) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424599) (lf 8191291225207982391364) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293661) (lf 1080947481909264408) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570236610) (lf 8486511180285328752694) (lf 117661570236610) (lf 117661570236610)) (node (lf 69826572574799) (lf 1130494776270176282) (lf 69826572574799) (lf 69826572574799)) (lf 900805696709787676))) (node (node (node (lf 1138699) (lf 123151745286155) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9150638988642703196188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761491) (lf 1053959967663112256) (lf 1761491) (lf 1761491)) (node (lf 2056429) (lf 828743704692031500) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 126452293746699) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1053936879261270060) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1126020317460381850) (lf 9150666034429723279432) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 8781442900588476366880) (lf 3211559) (lf 3211559))) (node (node (lf 6789122479188201341064) (lf 900803493190172696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058221) (lf 9150639001836842729524) (lf 12685058221) (lf 12685058221)) (node (lf 15504007335) (lf 1117015861346893920) (lf 15504007335) (lf 15504007335)) (lf 3359083)) (node (node (lf 11476967587) (lf 7896026204447548293148) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 9150666024534118629430) (lf 14027399365) (lf 14027399365)) (node (lf 1080995317913796782) (lf 1130514568150859812) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 85770362912779)))) (node (node (node (node (lf 548883) (lf 1008905279020367883) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 981870486714056732) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906513093) (lf 109959619084346) (lf 15906513093) (lf 15906513093)) (node (lf 1153054011597390000) (lf 1130525564072607792) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1026915279751823404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761491) (lf 125352782102592) (lf 1761491) (lf 1761491)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 8486204919017992585240) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995749) (lf 1008905279020466228) (lf 103915996995749) (lf 103915996995749)) (node (lf 123160269373646) (lf 8634112172065223917654) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391797) (lf 1071957877793341482) (lf 3391797) (lf 3391797))) (node (node (lf 2214830101) (lf 8486466127796380549144) (lf 2214830101) (lf 2214830101)) (node (lf 1728707) (lf 1053942375476887606) (lf 1728707) (lf 1728707)) (node (lf 1630363545429098538) (lf 1130488177992351752) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 1008906378532012039) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8043744272225569259548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 123153758814266) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026943867054456839) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8633977040986658373676) (lf 3154468903) (lf 3154468903)) (node (lf 16711868569) (lf 8855401035659521736776) (lf 16711868569) (lf 16711868569)) (node (lf 3211535) (lf 7674566193072293806102) (lf 3211535) (lf 3211535))) (node (node (lf 118209782161559) (lf 810731500105793560) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289686) (lf 8412679166894570913844) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7181475939) (lf 8486529214475047567450) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 1008889887871205400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495621) (lf 8486466144289054965814) (lf 13490495621) (lf 13490495621)) (node (lf 1941739) (lf 1130517865075179532) (lf 1941739) (lf 1941739)) (lf 900803497686532120))) (node (node (node (lf 73735) (lf 126453166161978) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 8634085118581622439964) (lf 12416491657) (lf 12416491657)) (node (lf 14027399313) (lf 981894675969933376) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 104465953783816) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 1008900882987483180) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586635) (lf 8486529204579442917448) (lf 6107586635) (lf 6107586635)) (node (lf 3162395) (lf 909831588668850202) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462613) (lf 8855256894083166552088) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 9150593965840568942644) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 8855464099248444571744) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178845)) (node (node (lf 87046200935750735069642768) (lf 7379508363183486566428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126458200178882) (lf 1008906380545622070) (lf 126458200178882) (lf 126458200178882)) (node (lf 69826438324271) (lf 1130514567479771162) (lf 69826438324271) (lf 69826438324271)) (lf 1008892084880637963))) (node (node (node (lf 614411) (lf 136347495432203) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 7379508371979579588652) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698602707) (lf 1008926169741606976) (lf 14698602707) (lf 14698602707)) (node (lf 1941693) (lf 855768600991186956) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 1117021358502264843) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7379517383576880857140) (lf 3959873587) (lf 3959873587)) (node (lf 191321466421276) (lf 8412697199984778100822) (lf 191321466421276) (lf 191321466421276)) (node (lf 3326247) (lf 999900283084193824) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 1026904284635594776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819284142) (lf 1116991672091082804) (lf 12819284142) (lf 12819284142)) (node (lf 16577781927) (lf 1035953267077333092) (lf 16577781927) (lf 16577781927)) (lf 3539307)) (node (node (lf 12013854883) (lf 8486322014807327686684) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 117653516058682) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 138001058676774) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1008900880973791243)))) (node (node (node (node (lf 1204357) (lf 1035926877187244043) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1053928081825726492) (lf 12148056197) (lf 12148056197)) (node (lf 114362766885004) (lf 1035945568885194810) (lf 114362766885004) (lf 114362766885004)) (node (lf 811059) (lf 138003608961118) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 1117010363385823243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 900814488306450476) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967038103) (lf 126452293746752) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 855771900062990356) (lf 3449251) (lf 3449251))) (node (node (lf 12147990677) (lf 702645113209454616) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447573) (lf 1080962874132135988) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510338129) (lf 8855491115348650704982) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 999903582290165802) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 963853891597418520) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 131407546245347) (lf 1130496974085505032) (lf 131407546245347) (lf 131407546245347)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 4295442443) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 8634040082585348653084) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 1117018059967332410) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7674521149379438624776) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 1053965465221333003) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 2040009) (lf 8412697192288196706376) (lf 2040009) (lf 2040009)) (node (lf 3326223) (lf 882806692101259286) (lf 3326223) (lf 3326223))) (node (node (lf 963870386017198226) (lf 8412526029114077249560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015777091751) (lf 9150548929844295155764) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 8634112174264247173210) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 1071978769453793374) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 1026904286380720152) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 963870384271835190) (lf 15369543813) (lf 15369543813)) (node (lf 16175177901) (lf 138001461182484) (lf 16175177901) (lf 16175177901)) (lf 1116976278524854279))) (node (node (node (lf 9739988966106397196292) (lf 131950724382778) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8486529180390187106332) (lf 96768164659336) (lf 96768164659336)) (node (lf 132505178546321) (lf 1053952271081603136) (lf 132505178546321) (lf 132505178546321)) (node (lf 2039929) (lf 882809989696618504) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 9150611975841031946284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765570287405265141786) (lf 1026930674659786824) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 828752502127362080) (lf 3440925) (lf 3440925))) (node (node (lf 10268893321) (lf 981868287690752024) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 8855464075059188760628) (lf 16711622837) (lf 16711622837)) (node (lf 125909249589412) (lf 8855473106447699329120) (lf 125909249589412) (lf 125909249589412)) (lf 3277151)) (node (node (lf 123156108116120) (lf 8412526031313100505116) (lf 123156108116120) (lf 123156108116120)) (node (lf 4899512329) (lf 9150611981338590085174) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090855) (lf 138001461280800) (lf 132507192090855) (lf 132507192090855)) (lf 1035913683047514123))) (node (node (node (lf 1663115) (lf 963880277192015883) (lf 1663115) (lf 1663115)) (node (lf 1053936882281627786) (lf 9150395803058917769260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569875) (lf 1117012562409111616) (lf 14698569875) (lf 14698569875)) (node (lf 210015244697694) (lf 855777397084340236) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 29138736029715) (lf 1117024658312331376) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 8486322028001467220020) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 981902374967394390) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 999903581619077152) (lf 3260715) (lf 3260715))) (node (node (lf 85772310036618) (lf 1116976278525181976) (lf 85772310036618) (lf 85772310036618)) (node (lf 12819284142) (lf 1008906378532044854) (lf 12819284142) (lf 12819284142)) (node (lf 6913040457) (lf 9150666049822886068324) (lf 6913040457) (lf 6913040457)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 85766202408988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698537163) (lf 126450682822714) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 1130534359494672422) (lf 62129856716849) (lf 62129856716849)) (lf 1053936880133685292)))) (node (node (node (node (lf 1335435) (lf 1116991671687872523) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 7896107269240841109532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1035947767908483130) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 138002669486160) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 1035947767908483083) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 1053936877918748716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038103) (lf 1117024657037197376) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 104465953882132) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 7379472332187444281368) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163571348) (lf 8412616116499787612212) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101321377) (lf 1080981566769725526) (lf 15101321377) (lf 15101321377)) (node (lf 3506487) (lf 936849889374634032) (lf 3506487) (lf 3506487))) (node (node (lf 103914386186389) (lf 8855419023669752184856) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 129207851638955) (lf 1130511267736879112) (lf 129207851638955) (lf 129207851638955)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 119852807700491) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 8265123215508996046876) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 1117019159478976570) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 6272613635771236352008) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 1117015860944044043) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 9150548925446248644652) (lf 12819226795) (lf 12819226795)) (node (lf 15101141145) (lf 9150566955237920948296) (lf 15101141145) (lf 15101141145)) (node (lf 3277077) (lf 6272613645666841002010) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 9150395792063801491480) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 8486484157588052852788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 8855491117547673960538) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 1071967774740168778) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 8855491081263790243864) (lf 1318945) (lf 1318945)) (node (lf 15503909065) (lf 8855419040162426601526) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 1130496975025029142) (lf 1957999) (lf 1957999)) (lf 810733698323546123))) (node (node (node (lf 13490004101) (lf 109960491499584) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 1026906485403975708) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 981902372551442496) (lf 6107619411) (lf 6107619411)) (node (lf 140754200477880) (lf 8191237149027105013768) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570256915) (lf 1080990361923141643) (lf 5570256915) (lf 5570256915)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 1035937873914544200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 7231871362397781671968) (lf 3277089) (lf 3277089))) (node (node (lf 10268876937) (lf 1053925882802421784) (lf 10268876937) (lf 10268876937)) (node (lf 172627285393450) (lf 8855473082258443518004) (lf 172627285393450) (lf 172627285393450)) (node (lf 7449927719) (lf 9150639026026098540640) (lf 7449927719) (lf 7449927719)) (lf 3391845)) (node (node (lf 2617548835) (lf 810733703289798684) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1035927978309894198) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 1130496975964553252) (lf 132507192058031) (lf 132507192058031)) (lf 1080949681804935196))) (node (node (node (lf 9887652990688889487364) (lf 1008916274136809483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 8043600165833586163756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1613973) (lf 1053965465221333056) (lf 1613973) (lf 1613973)) (node (lf 17248952545) (lf 882809989965053964) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182728842672787832836) (lf 6346382606463792283672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1008905279020417076) (lf 1482805) (lf 1482805)) (node (lf 69825364451407) (lf 8855446079352376918102) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 1071957877390688292) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 8486403077401597247512) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1116992771199549494) (lf 1597507) (lf 1597507)) (node (lf 8121098341) (lf 9150639029324633423974) (lf 8121098341) (lf 8121098341)) (lf 3424627)) (node (node (lf 55528894341157) (lf 1008892084880883740) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772377291) (lf 8456241210) (lf 15772377291) (lf 15772377291)) (node (lf 132507191877809) (lf 1130517867088445482) (lf 132507191877809) (lf 132507191877809)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286725) (lf 963869282075574283) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 85770363158556) (lf 11611185315) (lf 11611185315)) (node (lf 15906513099) (lf 1053952271081603130) (lf 15906513099) (lf 15906513099)) (node (lf 1085498367919390896) (lf 1130511270421233712) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537246853) (lf 1080973869248479239) (lf 10537246853) (lf 10537246853)) (node (lf 1351104630041640972) (lf 819749698637578284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104422856248672278) (lf 1053967664244621376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 855766402504769556) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657349) (lf 8043483061248158040088) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447603) (lf 900818886352961588) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610245099727) (lf 8855464093750886432854) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 104465954062378) (lf 3244337) (lf 3244337))) (node (node (lf 1946378261) (lf 8043744270026546003992) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 1008906378532094006) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 1117021358905032810) (lf 61030076801067) (lf 61030076801067)) (lf 3408249))) (node (node (node (lf 873787397950750852) (lf 900819990360948790) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10846928735012479320070) (lf 8855337961075482624028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1035951066443415610) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8265042159511796252716) (lf 3288719403) (lf 3288719403)) (node (lf 16711950551) (lf 8412679177889687191624) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 5903651740395191353366) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 774702707247513624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 900818889976905780) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564843680) (lf 8855446081551400173658) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473723) (lf 114361961480272) (lf 3473723) (lf 3473723))) (node (node (lf 720662262378037388) (lf 8634085116382599184408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369576645) (lf 8043744286519220420662) (lf 15369576645) (lf 15369576645)) (node (lf 9224444022773874507946) (lf 1130500272888872972) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 83572212318232))) (node (node (node (lf 11074183301) (lf 125351036928011) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 981870489130188828) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353743) (lf 131949851967546) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130791) (lf 7674566185375712411656) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 1035953267949748324) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 8412724198492798189612) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376087635) (lf 8855446071655795523656) (lf 6376087635) (lf 6376087635)) (node (lf 3293463) (lf 855777398023864346) (lf 3293463) (lf 3293463))) (node (node (lf 1261025489527668744) (lf 8043600154838469885976) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 8486511179185817124916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1117012562812010586) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 8781650092559614853200) (lf 3490135) (lf 3490135))) (node (node (lf 35736342700049) (lf 1116976278928293912) (lf 35736342700049) (lf 35736342700049)) (node (lf 126457663258818) (lf 8634085132875273601078) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826572574767) (lf 1130496975293464602) (lf 69826572574767) (lf 69826572574767)) (lf 963856087935844363))) (node (node (node (lf 106507) (lf 125353654517824) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 9150666010240467468316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794259) (lf 1080981565829988416) (lf 1794259) (lf 1794259)) (node (lf 2056381) (lf 855765302456254476) (lf 2056381) (lf 2056381))) (node (node (lf 10403111059) (lf 1080992560946429959) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 794715) (lf 1080973870188331080) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 104465953980448) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 963853888912883736) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1053941277307781172) (lf 12685058205) (lf 12685058205)) (node (lf 16577847527) (lf 8634112179761805312100) (lf 16577847527) (lf 16577847527)) (lf 3391851)) (node (node (lf 12013838499) (lf 8043600157037493141532) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1080963974583681078) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855513644349823500462) (lf 1130534359360454692) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 819749693805658123)))) (node (node (node (node (lf 548899) (lf 1008905281906409524) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 1008892084880932892) (lf 12148121765) (lf 12148121765)) (node (lf 14027366541) (lf 981902372551442490) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 109960491941960) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 1053936877918699564) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134423) (lf 1053968763756265536) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 855768601528057876) (lf 3293443) (lf 3293443))) (node (node (lf 10268876933) (lf 8633778871607937433624) (lf 10268876933) (lf 10268876933)) (node (lf 103915996995733) (lf 1026919677798383668) (lf 103915996995733) (lf 103915996995733)) (node (lf 123160269340878) (lf 8855473100950141190230) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424565) (lf 882809991978319914) (lf 3424565) (lf 3424565))) (node (node (lf 2214830093) (lf 8634040080386325397528) (lf 2214830093) (lf 2214830093)) (node (lf 1859779) (lf 1080963973643763766) (lf 1859779) (lf 1859779)) (node (lf 1630363545428901930) (lf 1130491476527284232) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 1008906378532012043) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 8265105201110486532124) (lf 12282290339) (lf 12282290339)) (node (lf 14966989007) (lf 1035953265466703930) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 7674512142180183867400) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 1843401) (lf 9150548940839411433544) (lf 1843401) (lf 1843401)) (node (lf 3244303) (lf 8191075027137100775446) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 8486466143189543338036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 8855464095949909688410) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 936859785516154954) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413179532) (lf 8486529178191163850776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907571875973) (lf 8634040096878999814198) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726061) (lf 1130534357749841932) (lf 15906726061) (lf 15906726061)) (lf 981868290979348504))) (node (node (node (lf 188423) (lf 128649974464519) (lf 188423) (lf 188423)) (node (lf 12416589961) (lf 8855446047466539712540) (lf 12416589961) (lf 12416589961)) (node (lf 16175079633) (lf 1008916274136809536) (lf 16175079633) (lf 16175079633)) (node (lf 16577781943) (lf 882806691161735176) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674638256168252833928) (lf 1080989264223535204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 8486529189186280128556) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107521051) (lf 8634103157169387765832) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 999903581216423962) (lf 3195163) (lf 3195163))) (node (node (lf 10268893333) (lf 9150404799263056248856) (lf 10268893333) (lf 10268893333)) (node (lf 12416639129) (lf 1008905281033994292) (lf 12416639129) (lf 12416639129)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469)) (lf 3293533)) (node (node (lf 88521223381137) (lf 7896017197248293535772) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646665) (lf 8486529194683838267446) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1130534358689366042) (lf 69826438291535) (lf 69826438291535)) (lf 1008892087766876188))) (node (node (node (lf 1155211) (lf 136348770959424) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 8043591158634331406380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 1026940568519524416) (lf 14430134467) (lf 14430134467)) (node (lf 140754267504828) (lf 6272613637970259607564) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 14161240211) (lf 1117021359777448042) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 8043600170231632674868) (lf 3959840787) (lf 3959840787)) (node (lf 1826911) (lf 8486484176279750525014) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 1071957877122252832) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 1035911484024553496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564854) (lf 900819985864540214) (lf 1564854) (lf 1564854)) (node (lf 1108016365720846502) (lf 8855491123045232099428) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244399)) (node (node (lf 15235080355) (lf 8855256896282189807644) (lf 15235080355) (lf 15235080355)) (node (lf 58829174300739) (lf 119852807749690) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974385) (lf 138001461329958) (lf 1974385) (lf 1974385)) (lf 1026915282369413164)))) (node (node (node (node (lf 1335429) (lf 1035926879670681652) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1080949679992602652) (lf 15369412773) (lf 15369412773)) (node (lf 129756332376204) (lf 1117010363385823290) (lf 129756332376204) (lf 129756332376204)) (node (lf 679987) (lf 138004682702958) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 1008926169741606923) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 963864884029161516) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023639) (lf 1080992560946430016) (lf 2023639) (lf 2023639)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))) (node (node (lf 12147925125) (lf 6641602569237720039448) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 1116991671687970868) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338081) (lf 9150639020528540401750) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 1071961176328224810) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 8265123213309972791320) (lf 88521223397517) (lf 88521223397517)) (node (lf 1459205866317692932) (lf 8043681236124437119030) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407411962059) (lf 1130500272620437512) (lf 131407411962059) (lf 131407411962059)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 109955995090955) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 8855401011470265925660) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 125352782102586) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7231817306008113594376) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 1080987063388209163) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 8412679162496524402732) (lf 12819243183) (lf 12819243183)) (node (lf 1646745) (lf 8486484168583169130568) (lf 1646745) (lf 1646745)) (node (lf 3178773) (lf 936849887629803542) (lf 3178773) (lf 3178773))) (node (node (lf 117659959230615) (lf 8486313005409049673752) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015777091735) (lf 963869284760207412) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 8855473103149164445786) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 936856487383924804) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 8855473066865280729112) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 8265123229802647207990) (lf 15369543813) (lf 15369543813)) (node (lf 1941733) (lf 1130514567077117972) (lf 1941733) (lf 1941733)) (lf 1116976278524854283))) (node (node (node (lf 9740205138888510980100) (lf 136347495383051) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 8634103132980131954716) (lf 101166211170440) (lf 101166211170440)) (node (lf 132506252353681) (lf 1080973869248479296) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 936853185225162760) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570207763) (lf 125352782102539) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 1026915281496997932) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066955) (lf 8634112164368642523208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 855774099891585056) (lf 3522845) (lf 3522845))) (node (node (lf 88520954912905) (lf 1008889885857628184) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 9150611980239078457396) (lf 16711622809) (lf 16711622809)) (node (lf 1062975421309026468) (lf 9150621011627589025888) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3318163)) (node (node (lf 123156108116112) (lf 8486313007608072929308) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436416009) (lf 1026920779055136822) (lf 5436416009) (lf 5436416009)) (node (lf 132507192090831) (lf 1130514567882424352) (lf 132507192090831) (lf 132507192090831)) (lf 1035913685531148316))) (node (node (node (lf 1155085) (lf 963880280748900424) (lf 1155085) (lf 1155085)) (node (lf 1053937981793255562) (lf 810742499382820908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728709) (lf 119855223881792) (lf 1728709) (lf 1728709)) (node (lf 210015244632158) (lf 828759097855049740) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 29139004497941) (lf 131949851967499) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 8855256909476329340980) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 8412724221582542372950) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 1071961175657136160) (lf 3309867) (lf 3309867))) (node (node (lf 119857237680266) (lf 83571339952152) (lf 119857237680266) (lf 119857237680266)) (node (lf 21475369008) (lf 1026920777309962294) (lf 21475369008) (lf 21475369008)) (node (lf 8121098343) (lf 1080989263351119972) (lf 8121098343) (lf 8121098343)) (lf 3482023)) (node (node (lf 1351717) (lf 900805692213379100) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 128649974513722) (lf 15772278987) (lf 15772278987)) (node (lf 7583965233) (lf 1130500274902138922) (lf 7583965233) (lf 7583965233)) (lf 1080958477897957420)))) (node (node (node (node (lf 1597579) (lf 1116991672963498036) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 8043681221830785957916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465227) (lf 1080983764853276730) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 138003609010270) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 1080958476085624876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843415) (lf 131949851967552) (lf 1843415) (lf 1843415)) (node (lf 3211529) (lf 936849887495585812) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 7895981166252251250712) (lf 30238650343447) (lf 30238650343447)) (node (lf 828761849185206420) (lf 8486403092794760036404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025113761) (lf 1117010363788755030) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 909831590145245232) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186381) (lf 9150566928849641881624) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 8633977046484216512566) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234498250) (lf 1130514566271811592) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3473791))) (node (node (node (lf 13221568645) (lf 123151745236999) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 8412697168098940895260) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 126452293746746) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 6493974564656153624584) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8265123224305089069100) (lf 16040452267) (lf 16040452267)) (node (lf 16711950489) (lf 981894678385999944) (lf 16711950489) (lf 16711950489)) (node (lf 3162391) (lf 828750302701420570) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 810731504266543128) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 8855419039062914973748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 9150639022727563657306) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 999913479236993104) (lf 3244363) (lf 3244363))) (node (node (lf 35736342749209) (lf 9150638986443679940632) (lf 35736342749209) (lf 35736342749209)) (node (lf 15503843523) (lf 9150566945342316298294) (lf 15503843523) (lf 15503843523)) (node (lf 62129856929895) (lf 1130500273559961622) (lf 62129856929895) (lf 62129856929895)) (lf 810733704162213916))) (node (node (node (lf 10268844169) (lf 117653516058635) (lf 10268844169) (lf 10268844169)) (node (lf 32438747504683) (lf 8855473069064303984668) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151171) (lf 1008923970718318656) (lf 5839151171) (lf 5839151171)) (node (lf 2056427) (lf 7674755336560062316552) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 1080990363735162982) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1035922480751755308) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 8855491107652069310536) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 828755800662294560) (lf 3178789) (lf 3178789))) (node (node (lf 101715631349897) (lf 1080947480969297944) (lf 101715631349897) (lf 101715631349897)) (node (lf 172627285393434) (lf 9150620987438333214772) (lf 172627285393434) (lf 172627285393434)) (node (lf 61029808365607) (lf 1053965466563592288) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)) (node (node (lf 2885984291) (lf 819740897981153308) (lf 2885984291) (lf 2885984291)) (node (lf 1712329) (lf 8855491097756464660534) (lf 1712329) (lf 1712329)) (node (lf 131407411994831) (lf 1130500274499485732) (lf 131407411994831) (lf 131407411994831)) (lf 1116978477548142599))) (node (node (node (lf 9731940485) (lf 1008916277022687304) (lf 9731940485) (lf 9731940485)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 14094467220) (lf 1080987063388209216) (lf 14094467220) (lf 14094467220)) (node (lf 141303889133792) (lf 909831587729326092) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10268876947) (lf 6641530511643681980440) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 1026919677798334516) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418639) (lf 9150593984532266614870) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 882809991575666724) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 8633977029991542095896) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 100064014319670) (lf 5033730115) (lf 5033730115)) (node (lf 7584129097) (lf 9150666050922397696102) (lf 7584129097) (lf 7584129097)) (lf 3506547)) (node (node (lf 55528894275589) (lf 1026906483658801180) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509461699) (lf 963880277192015930) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507057660081) (lf 1130525563669954602) (lf 132507057660081) (lf 132507057660081)) (lf 94566456066059))))))
set_option maxRecDepth 524288 in
private def p32801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25405280a91ba6402c1a1834f200d4036330865f084e3e14704500b9b4e019c3308f6d1c1a10a404a80a71b2e0544804c0cb200f148c0ec4ae98cc22ba48018dc9037206c47068f6d1ba540166f58fd71ff237dc0f082b100a20c9411386e70d121abc6d38067015a108c04a8ae9200637240dc81b11c1a3fec6e9500380e23faa7fdc4391fdb198428ec51d0a192ba6313861b068636fc1a781b303760dc46e98e0d013214740ec4ae18cbe2b6c57085c915d13f9e04a86ab0d021c0c2f982d49fcb034406c8fb71b8d3f3e7c28dcc9c2f1e4c3824e0f8f061b0a700c65f193e325c2e48c908e131b0c3c186ae8d231a443844df580d201ac6e34dd9874215426e7cdc9036e36fa6e1cdc7036e36f26dcc06f03423f9253bc04f14ed00b6027802d015e05046d1c055012a3f9c34e46c78ee21b4a002c0051bce383a002c0050d8e199c33282c905360cee15e837085830aa402880950d5e1a241b786e7064a089a0acc32506dd05261608370800b385c09d8fed000a37647f78dcf06de0c947fd8da3009a1b1c1498e0f051e380415381490d021afc3718ff11bea0cec6e18fcf036e04920a4ce1702760dbc7f686c70526383c7fd8da3016201340028dd90c4e186c34e8055029200ac6dc837102b20b041a14e1786de0c947f686c70526383c7fd8da3016201340028dd9051e38041538fd906e2074c16081a11bea36e47f8802b0dc61a0434e80551c2e04fc19b8dc29fdf065c6d74149809a04ec0a48055005636e2002c0051ff6368a002c371058237d41b78fed0d8e0a4c707828f1c0207841538325000a3fba7fdc24d1c2d3fd63c986ce9fdb1b1c6f38fd78cce199432f829f054601cc15e8f5e9fa30a8c7afc1e504ed38a63c986ac9bcf0adc1b846c78d8e385a36cc6d9039936be3308ac580e205da363c6c706e129de06c80950d561ab435786810d0a1a2436c86cf0d8607340b784f1024d1b1e1b78099013a3fe470086c7056e383c13d8de704fa36bc021808d058237d40f082a5064a0cdc6e1824d1b4600146ec8197034229da002c051044e1b8c340869d01623fd45628141000a0152562c051028204941138ab78d8a1dc43744a779b9e03640db80511b7209346d1813f005602c409280550d7e1e4434e46c786de3f443308a77158a0dc4160836f1fda3fe470086270c36370c1a186c706a218f456186731eb63d5a53bc36f1fa23fe47008e2906e20b041b7865f15ca2a4c7f68fd7156e189c30d8dc306861b1c1a8834908ba2bac53b86371eae0bac7af87850f321de27fcc65f1fef01cc7fc4e299fee3fb43308dc31c5238ac1b880a1057a144470084810d8f1b1c7e7c0d101b23f3a7bdc0751ef538a66e18fed0cc213ec71484d31b9e01c40bd8ffb01a23804363c04f06de0dc419282a5058204a46fa86c703c2089c34886ea9c53198432f8e2900ea132c6e7817b0046100c800c0a106e13ffe3cd87678f2a1d9a7fec6eb012a1a443594feb8cc23faa7fdc65f1ff30af41394ff79c2e0cdc1b74fed9fda0dc27fac661036206cc6e78dc31fe701c47f54ff183c2089a7f6c661013a02847f68e2b0a1a0dbc7f88dcf02f6039c6e181b30a3a37627f8c1b71fdf3f446e14fed8cc206ec0dc8dc31b9e3fae073817a9fd302543818fe78f221aaa7f2c04101193f8e7c28e289fc302641ba4fdf8cc6186c7eec3510cb93f6e27785269fb302641b84fd78cca188c7eac3b10aa13f4e311861b046e15ba7e7cdcf1f6f1984568c07102f52ade5688ab71f6e2b547e783351c2d3f4619b8e169f9f199433186230c3615bc567857b0aee2aa45698fcd8892180a7dbc4b115a12ade55b8ad18cc22b0456b8ac709ea3edc7154ab786ea0b04311861b156e15bc5674ab7950219845608ad70c7e19cc3cd86930ef62a34176865f15a214bc30c845d093e2ada38fc2c506e11a6634c871e9f373e6c39041ef83da07bc3174fcb9f723e9a7e3c6331f8a3ee67dc87969f6f3edc56a8fc71f5a2b5a7e4c12d06850206040841a9f8f13bc3c2869b0f2e2b5c7e2c6330ce93e5e7cb87209f870bac7e0c65706023efe3c38fbd8f2a1c327ddc73306ed3ee634d87850cad3ede251870e9f6b19042424fb385e20c72387c70f06e13ec607983009f5f19e432e4fad8c66195a7d5c1e7004d3ea634d872e9f4f18fc33a4fa583920de27d1c69b0e5e0de27d0c379065a3e7e39787178f321c5a387c0a10a1d1a5638783790d2a1cca7cec7971f371e643854f9985d20c023bec12106591b2e3be86188d2f1a5c3654f978f321e127cac6950e360cb23a0c7990e813e4e7c7862e9f231e2c3874f8f8042008c2a24f8d8242121a7c5c5b70762104a7c4c5ad07fa104a7c3c63f06553e1603a84330716100a7c1c2d50dc61e443814f81878e19341e241578186055c0314f7f8ee21b120f4c09f004d079e0f381e90c5d3df621983c49ef710d42014f7987d6018a7bbc43d01453dd606181611ee70fa40314f7181920b927b7c42d07b20e0c1e34f6d8a3e10bc2864f6b885a0f841e343e7818e0f9c0314f69885a0f841e24f6786d219ba7b2c2bf04e53d8e0f5826e8ebb1e543ae4f618b7619ba7afc52d0c313d763398f5b8f0a3d663cc87969eaf18dc32b4f558c72195a7a9c46908d6009a7a8c6571e9f184417f4f4d85da0d727a5c1eb057608ea7a4c2d10505) (ReplayFast.packedGroup 6 0x1e4c34f4dbf8c1a17a26dec71f012536c605d8db29b5703847db4da58e3e2b86164809295b3030c0e9469b85d62b62349c265012a38a437846818f061b9a160c7830d410546330865f1f0a367a0a4c0510d25024e0a486610cbe0b0434081510292024c7f5468581720252049c0510582001404982ab0292199433186230c361a1412686050ade1a6c2f9855d06e20af46fd8dc91b7d2b6617f8f9b06bd1c363cc87208d0b0b040498149000a199c33286630c46186c302856f0d0a0cec2f9855d053637746e48ad88d0b188c332855304aa1a14330865f1f0a1c342f9855d15c235a47eb854b017600e47b98e228e1b09e413d8ff91bf51a2632f8f848d033e146f842c1800a1a042c482c1012605246d54685869e0dba340cdbd0e1a0b040288005084e01b404982ab1ba63fe46ed86851ba206cc04a86af0d121b9c3408d95049a37742ae81dd04511a0602881b3012a1abc34486e70d561a0434e814100aa001c8024685800a024c0a8806d084e0b043868dbd1ba6376c6eb8ff91fca014415581490cca198c311861b06e20264050836f064a0d3c0e9817d0d0a3fbc0ca8da51b620a046ee824d0c0a15bc6ca85f30aba04fc4db468580da19846e18dc7012a1ab435786850d121b3c361816f0252134c24085111bfd376e7fc80a5016a02e405880ab1ba237f46ca8da502be00e4031844903b1375e7fc8ddb0366370c6eb8dd09bb701441558fe69baf3fe47db80e11b6236bc0be80510556197c7f7836f1b4a0c9401880790d461a9434086850dc61c1411582d50b7e170c5724dd39b7a1c341608051000a109c036815101260aac333866504f23f5c19d829b049a36542f980b10f2e06cc6e18fef1ba136f6160800502a2024c0a48dd3067636f26e9c5891b5537363788dc59c2e0b526d5c6650cc6197c311861b0c0a15bc2f9855d1af51c360a481511fd5055e01d8156858305241608dec8d2700ac02a42c1800a0524049833b1bd21624160836f06a20d2433286630cbe188c30d86050ade17cc6bd8c411b0a2d8c700857305d60de46b787310aa61a4c0fb870d05fd0b0600281490126054419d8de90b1236ec027842700da0aac33286630cbe02d40d986050be61e5c13d8ddb06de09341a78d93028226f2113c0b51fcd05460a482c102920544113869b1be11e5e7f482d48d37197c3308f8482db10243044151a00605b40a4800502a215746e24151800a05440b68149044e162434d8db71be51a6e33286630cc2197c2698d410b86181469e4227800a15740b641598d361e5c33a4151a00637d4002809305560524330865f1bd2371c0288f851b6e05446fd8dff084e06e426980950d5a1abc34286890e7a1b9c6d58159044d36ae32f86611f0a37ec213833691cf010c046416da006001404982ab0292198432f8f851b6e05b41608de91bfe371c6fd842900da05440288db71bfe06e404a86af0d120dbc37383250455054605280b5017202c40558dd11bfa36540a88da4866f003c1f842c18cbe01cc15e827304ee0dd4103833704a505b66db9003000a024c155814902da0b042c48d351b8a239c6f94d3580d601440f080b704ca1b943c986f091cf00140a4809305821624330865f0c46186c269876f8ade34d2160c06b1b6e197c3308f85200637346f88e270372078421482c1014a02d405c80b10156375c7128d9f1b5605460a880391ef105b62f98db720060aac0b684270b12174c3b786890dce239c6f98dcf80a202da473c6650cc61814330865f11ce34f405b84d31b8905b613e827b04f201ac6db865f0cc23e1480182ab1b5637346f88de51c4e014405b8043085206e437286e70d0a1a2436786af0ede02542e980b904c205b47124db788723fb20b6c06f0cbe19847c290031b9a0aac060842d011a3fb40be8e27085206e404a816d016a03546eb8db91b6d372632f900b1af536fe6f88d9f016e02c47c14ad98cbe2b6456f85c115c136ce037803901192ba63338039007606b2346c6af012902de0f08228812705240028deb15d2373c047809320060cec6e48df70d1a382c05b8dd31ff638346f5855d0cc2197c311861b1f0a38242b7858909a634d2346c1e1200637246d986e50d0a1a34706842f1fd936ce158805120091a36806873d081238242c484d307e5024e6e780a501262ba400281491bd60ac40288dbf067637dc0f08ddf1b2e02bc6e98fef02b2372411380d90dd21a343628125027604fc6d981a103a5377e0a4800515d20cec7018deb1bee078480682b100a2199c33286630c46186c12686050ade377c2a9829b0aba08a437386890ede381c70585f115b6174c805c2611875381e32f840f0812381c704854b0b12359a7f5c6270c360d0c1b74dcf95d201bc0a48deb000a404419d8df706e202847f58dcf20153fae0f082b100a23fac8024fed8cc212727f5d0031b92403415880510dce1a2435780951fd606e46e98fed1c19404632f806900d637246fb8fb7057a403e0108276a01740341588051012a1abc34486e720160c941ba82bd1bee0784802500b80a2197c1138ff103b637dc15e82769b9f01bc7f58dcf200f3fbc6e94ae995d20dba7f5c1b1036637247f58dbe893b127428850058aba08a2574c149000a40147058deb1fae3fe46fb81e10562014419282270dce1a243578da700ce4034313861b15d2)) (q (ReplayFast.packedGroup 6 0x25435687930e7a3e1470d842101460acc14644218cc2197c0398c4111410b8632f82b90dc501f6004842d1c39002600486611c1a10e4004ce0300d20134330865f0012108470f8def03723e1470d807d1b86025435586ad0f221e4c34e873d07e20df40078e27079e37d203ec65f057217a42f6807d0ab637e41eb82ad05c11086330865f0842107c6d14dfb893204ca6facdfb078d1a8e06481d285c3013404a86ab0f221a7402b8007191d01f632f807304e60b8405140099c0601a402686610cbe027c050841d1c3e06e47c2843b1c36370c00280950d561ab43c887930d461cf41f8800900fa0a366fa8df880fb197c14682731b5209e403e4fd79b520a346fc4fbf813607626f4c0d91bd11c2604a8709024d36fe33186650cbe0b146df4fa98cc238747b68dd49f47198432f840380ea100a7b9c2c31b7d382603a86610cbe100c1c28665056a381c70480a29ebf113c3064e29809a37ea713c04d0012015a701ce030cc210e47064e2385862a3a710c6630cca197c15f85e91bfe183270bc661087a38362488510851b0acc1464e0780ea381a704c0bf0835381e21580cd014500160028e209c07198432f8f850996133c7134da78162029c6d34dff8cce199432f807304e609dc05181e51bfd380622880a29bff03041514dfd80e6197c15f8277004a198421b84029bf7156c6474df79f0a386c6fac58907e51ad635a80949be737c41578a8f1c4137c63778df89bdb198432f8fe29bd737e41578e209bd301340a08126951f197c5474de584f637e26efc6ab01292a7654e8df89bbb1e5c6fc827b1bc5376e330865f084a37167c28e1a9b8738841588dee9b473e147134c8f9ffa08a2620c5891bf130e608a847e8ef71e543bd861885830b043834bf7809a368a54ec2a71c092a3e2b585ec9507383c36848e7802202547148682909f01cc7af47f5892a04ca39dc7830e751e860f2829e851b01bc32f828d04e51e2615c86028ddf01cc37747498de20dea377c65f0ddd1c8e3cd87218f2a1c8a37bc7710de91aa637b87570d510a4e03780bf0526239a378c6a10e651bbe0f582bb04ed1a3e3ab868e8dc717f42f446b98f2a1d22359cfa30e411a863c58788854b1acc04a42279b96400c6e041778e8e1d643d04125827a0c0207dc2eb060100b601680fb1ba21b8c8018dc1054a37540d9804f1c0a049433386610cbe05ec0bb802301c206bc3508df90d721bbc7108227083a109c2018e1a844f0a9c03582268ddf10ec33186650cbe028c2f480c10c191ae67028df9054e01ac05a81250cc2197c05084031c361ae41618def1a6a07842ad82650bc61bc42f78dc48d7338146fc82a700d602d471084271fcd1a8604586b8854b04948018dc1009e3814330865f02f605dc7f78021004603840be8da91b6a019c055803100f21a9435187930f221ab438286ef0d4209dc05082a5057e100c16a8e211c3617d42138e1d012a3db40dd8e1e8d4336a40338e051bf20a9c13281e103be37bc6f1823f1c21049633386650cbe01cc037829f0fe903ee0168dd11b96188c70882490cca154c80186270c36090c1a3865f01f604945418bd105be2f7c2bf857d173e12d45f04125824a0b24176832706bd03ee32f8623049219942a982430c362a7464382df05ae325c2b880fb191d0c9e1bb8fa90e41049632f8a8f05be0b5c1b88e110cbe3104311861b0cca090c1248553186215c461c80fb8ade10ec2f4402d805a379c07d402d81f604946e58e1120060b24313861b0cbe090c1a38b7917ee09e435c900306ee37046fc8def0e620ab41938fbd005903ee0928dd10dc6381432f80fb17ed099e7df82fe81f7384416782cb04f21ae4801865f10a2213c6e08df901f609ec13e8def1bc636a40f0824d1ba6099c6cd8db50de6375c09f87830d420152371cdd11b951ade227860885df18f427b8674824b374437182ef0e421e6439781251c0a38441248de306ee1ada092c6e31b96400c6e082790d7237e412f82ef0e421e64385827b04fa36a46e98db501a604946d9c2eb05fd1b8e17787210f321c2c13c832505da1b8c36286b91bf2097c0168def1c2203ee11f82431bc609ec702402d864a1b1413c86b91bf201ac70880fb04f609fc7028da9049e366c05f90031b8201c4330865f02f63fbc0118dd5036600b420e80a308060ae45c6ce1b084e388235cc0710cbe1ae207dce1100e209e432f8de305fe09341248d9b1c0a03ec6d4827d1bf2079413a40fb8162375c8018dc11ba636d4069813f0292370c07d46e3864a372c362cdc906e91ae613a80211f6d076e0ed82748d6f188c332865f0aa62e341a48b1303fa321a177c35f06c20bbc17682eb04be049635c8dd104f2372c6cd90031b821b8c6d480bb1b66374c0cb8db51baa04f48018dc1017636cc0cb8dd50366374c6da804f024a1afc36287910ee21adc37480fb1fe200d46f782411bc51b8e13f827d1bc6092c70246b98cc237446e58071200637043718dd502f63fbc0708da91b6a029c09f86b88dc7400c6e080af02821ae66eb804d00aa1a7434f87910f261b8c35c8ff11bde03ec6d4827f04fa378c11e8e0481f701c43308dd31b6a03ec0be81769ba701c43308dd29baf01c43308029005636a46da8dd381c2066c0bc4dd186e2372616282b70125371e176835e9b7302f46dc4dc38d72) (ReplayFast.packedGroup 6 0x1a160048d928bef00246c844258012363a210c0091b15107e0048d8c87df150401343378eee1bfa146c67d0c1908a62dd8412844f1434287846d09c9076e37b86d282f7379c002415f8896104a03ec7910d990016708828d00fa386c80180710cce1984313861b014e091c1268347000a030c0af8daf02f6065400a832100c6076425d8358805b15c416a4005a0060cdc0538167044e37bc6ea8e051bc606cc05a8fb703ba0aa40368167005a008c06880e11b6a00d40028c8f04520fbc20f400580da156c2ae800508763dac0ed8e1c883f004434786ea87e701c41f9441d8012366219bc04f00a236ea03ec07d0012366c1238e1080fb01f46e5409580e63d9203ec28d00d2386c6f78e05012a06f403e8005171a10747d480b9066e107c7084337836e0cda20fc0091b3609346f181dd055201442ae8c8e883b1a1403ec661084201f20edc1dd0172107c15480510cbe107464786ab0ab61e442f185ed0e0617bc15f8de505a901f66f7806900fa387c21284d31c2200246cd80c30c46199432f815f049a076c1f38e190aae17dc03982bf04ee0f8434ec01700c517de6f18e050cce19843328df9053609ec2a58ac087cf00fc1f341db9c0a00246cd824d1bc6077415480510cc6199432f8e1d0172323c2ad81db057e1b0a0edce050172378c6fc827b0bee1e5a04ac28d1c36025426781da8d0b387c26981db800a3814311861b0cc61994302856f0be61b8a04ace111bde385c04a40b7857e17b204acdd5036201a470f84250d0a10c40ed80091b3610c470280b500a20aa404a86af0f061b9c6fc80b7049a377205bc2a900a2197c2f785e30ab602da342cdd5036201a470280b500a20aa470f8425012a1aac3c8874d09a6387428c818309d914766bb85731b0112760288228887f01cc33386650cbe3f4413944238d620252210c43d0a39107620f868487e7033421780a2866f36dc6e0428d8012366c1278e1082930b6c05140a78012366a052c7710d7900260048dc906e20026330865f1b8a00241138dcb0cc201c40bd80e11b6a04fc05280a71bae00b403681491bde1bbc6fc8a9d0b1200141468bf7037606cc70f8dd5087a3db4547428d883a388a0a4c06d0012089c6e5866100e205ec0708db5027e36bc0be80a5014e375c0a4869f0f261a9414681b31baa3fbc03d8da8851b02947028009044e372c330807102f603846da813f014e052434e87910d7e1aac154806d01a2013404a8127083a109424085111c3d029e05780b1200e369a052c009005a198432f80a7000a02942c48dc4814b02941598df882e30b7405140b38cc234ec27b8cee814f0ae400486670cc2372c0388daf02f6038421d80a3017e03240d740a58012198432f8dcb1bf201c4807817a801300246de8de7001300240588e051c06002405981711c3a029415a842d084102961468e030012029c05981711c3a029433086230c36197c6d4800500de102470d85891a8210b405182db1a7a170c3b742e18e721cdc1bd428d801202c47028009014e3f5a0b8c17108620b8400480b11c0905c600480b3014e02c40528e0b1b5a0ae403780938876028a004c00902e2024c38f817182e210743308ddb1c1a387a13ec34f067d076e15f8dfe82e300240b880930e3e05c60ed80091c0601a402686610cbe09f40b886ef153a025435687930e7a0cdc1468df102e10cde0ed81711c3a10c4711417183b609f4034804d02e2370c04a86ad0f261cf470186610cbe38746f78f851c360cdc7b78e1906fe0fc219bc0950d5a1e4c39e855b066e323a13ec1b11f5201f20edc009087e076c20e8423083e37b46df841f0cc2197c6e241db80120fcc049843f0012198c33283f30c12380c6f488a1093a198413e83f31b8637a421f80090cc619943048e0300d2013432f80051bde1b3c2fa8c4100e6156c3cb8c8f04f2076a24ecde9087e0024331866507e61824701849d11431bbc367c6610cbe00146fc85f51f0a228224ec43900fa197c3308e0307e610fc00486630cca18246f48f851b86028404f8069009a001470d85f51a7a1e5c2c4827904e637e21f9c43f07e6002421d8dbe87e710fc004817108762a3a0b8c661087605c413ec1b7093905c66f4843b0012380c034804d0cc2197c6f78f851c420aa470d8df9012a07843568e290f2617b42f186cf0e7a027404c85ef0f2e09e413e827b1b52378c021808d02fa0fcc13081709bd300247024c418bea1b8a547c6630cca197c7b948a19c36162469e46e38cc2197c6a28d3d0b9234da361c60d0bc9002670186610cbe002415a86c3083a1b8c5478005084e310406680a31156172c4504c419c123892371c41d0846107c7118dec8843387400280cd1c0e108405146c38cc21b8c36181b71bce127603e849d1b811b0e62086c28843108470d46c380d201343718009056a37cc04a86ad0f261cf43778e030cc2197c36186e31c4600226d1c06f00ea105a371c6e31883002415a83708dc71b8c21c807c8dc70024377843b1bd6380c034804d0cc2197c04a86ad0f261cf4361cdf9051b37dc002407d8372387a004cde70cc2197c0048e1d00fa10741708f85171901f60048e1d00d20134330807d1c3e3ea421781b105c214446e18481012a1abc6db87831b821b0c6f4407d801238740668e0300d20134330865f037201f41708dc3000a))) (q (q (ReplayFast.packedGroup 6 0x105a7fdc6690a42106a7fcc2f5020a0c821d7c3690b76022c14f439d873a0ebc013478b80ea01cc3c54ddb9bb61d8a7f8c06f00e616e410d82a09fdf083c1914fed917e2fdc7f5c4e7114d3fa603a807109c53f9e323865c9fcb228c2be889a9d8b098476284cf1e113f8e2d8866e9faf07f46d94fd18b4a169c2d485ea9d1b17543024e65842e154a0c0ce931d1a06047324e6f8b6639ba7d4c6e70e213e5610982989efb0ba407b83009ef301bc03881ac9eef3e446d94f75899e3c42748c7871f7a36ca737c07500de113c20b4e6984c2398e0398e691cc606040c28e909cc739a403780731cc605fc7374f6d8c8a1df25fbc07500e22fda75ec5b5053d3a5613083630b1a3a2e37587269cd301bc03980711cd23af40c58e8a9ccf01bc0388e299c52399a739c6391ed938a67148e95030a39ca7b9c7210e313b067ca879c9ccf399c7604f6b9ed60cb27b6c32d0cae3dae34c878e9ecb116420b4f6380ea01c47a8c46d09c93c5e0378071035504e600d8131094a04e2747c6cb0f39399e747818b1cd938a60bf81811ccd184e30786130909389e0f881f30c5d389631d86729c4710ec1e5428b85660a2c710c1e504dd0d6e1ad877a9c3b0de470dc7310e663ef43508f509c3300f40314e178b0215f466c4cd18aee15ec2b98cd08d7714b42a643319b6e3d52194c3290c220cc2353c6bb0d4d382e2db85509c0f16b42d04df981da2b42384c04f0e11373602580269b7f030c0b080629b4f14f46cfc64f0c5d239604d80990bd1238624888dd88720f2a46cc4331c0d22ce1788367063922767c88732912709842e08f1690d3022c0d7484b82120c7240ac20f06351fc623684e08fab170433947018e021f546e688e109d612c445947018e0222747058dbe8e03373447088150cc21c04337867b1166212c6e688e111ca01a403583610e561e8c17784a311251c062dd87f11b3e236446e876d0e0237e443448d9902a19846e688e1118b19e43c8481580d201b4033806b0cda0da41b387f1102a212c17583630e4e0cdc375828703ee07f44628da70aa62364706c5290b21382e6e684b111c138262d4866e9c0f0e2c1e34e058cf219ba701c5b10c19376e38a82fe9a7b0ff469e44d589f613526e6cdcd0f0e1c846ed4dff88ce11fa6edcddb109537e6033806b050937de1d8847e9beb19441a04df38cfa19ba6f8c2e9065937be178831e9bdb0ff42724deb8762155a6f4c4e51bcb03840ba4de38e4a3e4407d4ddf89de13822c7c5c10b1d377629a859e9bb701a403583609baf0ff426f4dd58cda19ac3014dcd9f5a23926e5c7870cad370e6e183009b93044c23f4dc58a7214dc0134dc38c22195a6dfc4e7116536f623384de9b7736d42934db78de20de26dac1d1014536b608a8320850b0b441424da98e020a1a6d3c5350aa5368617583629b3f16b42db88d9118a3676036806b1b31366e35086569b3314b42c84d97857a0dd26cac06f017a028a6c9c66d082501361c183db078900be01780b107aa01326c8c53b0b3d141e2838d8f88da137a6c6c0e702e9362e2dd84189a8303b40ba4d3d88da141426f477f8b561dfa69ac27b03be1d62647c08b03550fbe2a183ee988315842b3862e97ef119c2724b8d8a8a18ba54ec38f071a18ba547c36706352a0e21683c694ef0f7c1e548a185e20c6a2fdc5b30bf619ba3ccc5ad0b491e567cf83768c0314d42a845ff8c0217fc33747938a5615323c8c5b30cdd1d360ef82650e9a080a3c5c53b0b491e0e2eb80a28f030b147bb477f8a6a16923bcc5a90b491dde21c83c4806709fc019477585d60d723b9c42d07891dc617f87379f7a1cc41bb46d98e6e1b623b7c1010412009a3b5c1cd0d761b6a07ec127150605ba052c495026d004607e80a500211d962d285350a86087a3b0c1e7043d1d7e2d6828d88920a3214ec5af0535024e162809285330a7433682988eb30a9c6e68264852f010c05e8297034602323abc5ad0cdd1b0e16280a28d531bdc36140798d321862019c03303be01e435482648d771aec07e43898e5a0de21c3c389070e18ba3aac1b90e6d1d3e38b870a8e9b1b8437943458266194419f433d867a18841a2474b837229da3a3c051191d1d1601d8f7880af0ab469a404d809a015a02ac04d00a90996035826482df01a40b7407980ce01e2116c051045908ae028822a8253013c0944127809e049a1f8c06d07e101ee033807a8d971e2c365473d8f161d1238dc78b0e351ce63c5875e8df71e5437d46878f061a1a370c7830dc11aee3c186ba8e6f1e446ef472d8e721cda395c7390e551c5639c87148e031ce438046d78e721b5a37fc7590e951bde3ac87468dd71ddc3b546e78eee1d82345c7990d151b8e3cc87648dbb1cb43ba46d38eae1dca367c7710ea91b363b886dc8d071e4c34146198f021862361c77f0c311a2e3bc861889db1d3c27640118d160042343c68700211a0e34180108b43197c2d0427780e609da137c07304dd09c6039827084e701cc13946bf80e63d8a13ac07304e9138633084e08b4b197c2d244e38cc2138a272c66109c9137e33084de811b01bc04645a38cbe168a2d3c65f0b4d167e32f859e82eb01c40ba417980e205e20bdc3ed02f5054600481508d7b0e2c7be46b1807e3dd2357c0091b411ab60048d9e8d5700246ce46a58012365a347c0091b29) (ReplayFast.packedGroup 6 0x11fa8bcc5b722ef0ec48015175a2ea15f42c18ccea2eb35bc2c08cde97c718cc31c8be2a25b0b448965173808202328b8c4e71ab945be2de8604a2db13ac53250d589ea43528b5c4eb13b942b607b81c1215945a608584c2a2cf193c29f862ea2cb34c42738d4ea2c701048b0c0bf0119457e27d84f519fd45768ae8d2909d229428aec4e709d629128adc0870766106a8acd15913a613a459c515989ce274627589d0a2af2f0c2738bb8a2ab139c5235153894a329a8a8c0f31dd1283650684e7141d450e27d8cf686073e4439c8303228615328a7cc81229b13ac50c514b8a72082c2a951498392244a8a3c64d0c5d3ea67d486baa28b193c11b8346a2870e54079847ea2832d3489fc4eb13b544f64d984a51a1144ee21b8606a27302d481151379eaa0cc43c285171eb23e9a89ac1c506f144ce2339131809644be023847e9fff172487c8fff1c4944062d89100a25b07f43b8511185924442895d0f91ffe44a62e4863b0ce1372e174877b1b953d3e7c88f4ea24f1e242f6512589ee19c2891c2e30c1944862de91069f533ea418247898f12183288fd025217544763278342a23707f4133c2671ea9446617180a2a22f02fc30351158cf23f72889c44f0a4d44460de837aa21f113c301414985c60522886c1c5038224ca885c44b0c053f763258fdca21307f453d51078592181a882c1fd22070ba417f460b8722182a880c6790c0543fe11e8606a1fb07dc81c50fb83fa0c1287cc52f0b92162a87bc65d04861812878c2e921e143d67d48302a1e70b2414d50eb85be43aa1c9c3930a8943c60fb82fea1df0b7c30645ed886e17b2876c3890f4543ae109829aa1d318cc31d8d6a84cf0ba413350e7858a1822872c42b08b1438e07d830105d22dda870c1c50382268a86fc4e713313ba67748656a1bb040c01350db8afa160459150d98afa160451350d7880610ac20d5087a10e2842487c1c5121d435627b8ceca1a7070419850d18afa15fc67050cf87663722866c725219718cc6cd50c9874a11fc25b8118a18f339c6c085751aed4316010802304ee02842014da182ce3682861c7230ce9430622680a2a17f19ec33750bd8e92195a85dc63f0ce542e60798167035942de1c98402a153113c33e90a8a16b42043ba4f9b9f361dd2859cf9d0ce542c61d39002a15f032c22c50ad8d2a3e6280cd019080542460fb909099b317042e48cd8a15717042e48d54a1530b7c3044ee99dd21e1a853c4710c5d429627d8cf8a14342846ae50a3913a0dea850c4f51a7d427e33e8526a13b36847cd8db28b2714bc2e4859299af335c66f509b8096106a84cc44d07530ea420d503ba0763d5284bc58f0b821e7e375879f0ce542560e28330a1270ed410e8556a1230b24151508f8af63522846c7211e99422e1098558909f213c15150898426154a843c1c312d90aee0e488fe83d707ac15d8276a10b071464e50839b8e42063918672a0ff0afc2f44fcb8c7e3f2a3b7c2150edd1d160638744819303240ec504f80a2413a70bc5731c2d135622e84d490970d9c4254fcf80d2197c330806d1f9d37762d58ddc9fe30d947f8500f8212403a35fc2bb0d7d36a6033806b0fb21eec6d487d0a0fb010c10f507b908e41e6034806b1b4141de21e9075857e028a839c43909220132838c1fd050d36a66ce81fd1b521db2837c5350b56154a836c57d0aee30ba320c6410c6e18f46c1506b8ca2193c1e450698afe15e42c18d6aa0cf335c66e85bf19c5335e2e185c119ad41964c1857712f9336e2b8857f0afa336a668ccd319a2333226cc0ef09b1418e23384e0a0c318bc1c3905f8a7e009a82ec3830ee5137607784dd15a1416e2d6854107f6167a356c3690bcb19f435641e383c608ea2f1c5e30142179282cc0450119415e27084029f733ee43384509898a142282ac1b3016a1c2279ac36902e93cc625981d29e173cd479885891e15414e168837aa0a309242a941a3834619ba290c5210cdd413e03581e10d05413612480a98a6601ee2d98552806300c4054807aa0970ec42a890498c5211fa823c4c3208b119423f50438b62400a820c2611e9940fe2e18e248e8f07843a34dcf855a373a81ec25d1e991ab62da866e82f705ec356503b8f0e3ef47cc50398a66154a774cfbd06093ad675a81411dd101ee0c5807aa06f185c3088484a06b11946fb50338c6619c2818c3fd0b3d40be2dd808b0835408e0ee90228d4f16cc301407b8d4e01ea816c75d0e853a4e34a80fa9d0b16c42a8477185d21dc2160c2c105a938c609e8e309c6b38d40a081431d0938d6749813f1d5538be71a813d1c5d3bb60a08eeca057116479950298946143a813cfa7204b0ddc744c72d0f4521a61b488688e3b05040a18e888def1bdc38e46a98c821aa47da502385521d1a7d0c1b71f411cfe7cf83788e770774158849c87e300e405d8062872f0fc41cb873b0e7d40860f483c6a03f10ec1e3501d813602642f644d989b22b4280dc1b701b204a2152c04f03760a9280cc46f0c170e4c31746078c0e19a430546ed83363792283c3f50a0d03f60db80d902fe04f407e42d380da16240f08747093a015c37682d30dba174a80bc47d08351b8e371870aa02b252c2b98948a0271194808c6510c5d403e1a588b2a01b11b446c84dea00f162c7ff8670a00b0ff420c50038a6615427fec66907ee)) (q (ReplayFast.packedGroup 6 0x11e419052f78b7241242ab52f58b6242c2979ce2704ed4bb609e92eca56b16a495a52f18116362a084c3670211424e2dd9092a5df16e48454deb8b6e37aa802c5ad20094af62dc92bc9f4306c47d0474b80d21d2a976c1b32515428e85180faa5d70b7c107825aa5d300ec031481586ca2052973c55122960e72972c3651ec14b8e1b2866ea5c30da47b052df85d64b7607b8fc09ccb14cc732519385f20bdc29983b9073a464c93352db89ea3e9a2f6c3b10b6219f422787890c06410c2a884130a6a17b296cd2c30b62452c1d88dd90aa218a423f8103004e4b5e037807508314b56038807509c92a0e46c8a8308254b4e335860ca5a304bc1a1526da4ce49b2967c4e719914906038806f012e4902113c07100ea089c7f452cd82560d0a965c2eb25094b2616d85dd0c0d4b1e16d85d90c0d4b16327823722fd376629b8dd8a58716c41db91b2a58318ac30e83408d3f3fd434f522f8c6648ba2b4c5690c5d4afe7bc810b23314af629c820d0aa54ac62ea85dd04ed497e04c81d8a47b0be4568515fa2be497c6944ffd888a3ff28e6c65123991906320923c82030d9c0d781ab02024ac2859c2f11b4d38d68598db29c6309841b0428384c20a0a282c5050fe138b671a8e411c6238b2371c6e30b1936966d286a4a5770ec420d52b984ba059c1b052b784f60dda95ac5d50b414ace13d8774a14f193485352b180e2009a957c6bf25454ab633581aea5574074303528d80ea4a32954c66b0c0944ee222913aa54f10bc28752a584c216428dec61f23794a8e91b86bca47f05cc91f52a1856609ca808c46d20214a7e91b83c4a53b0acc15c85a0a5370acc137529984c20d7294bcf1b1cf20a0477d529580961542949c1e504e94a460738130a51f06ac6d581aea51b0e14013528b81a6049a15ec2bd04ed4a269388a749f473e8c002528782660d0a942c69505fd4a0e390877b09a20d7a917c641245d46b68d684e4a4df49bc57552818c7e37c293fc5350b6237742d281e524d50d161a2833ca4fb2a0c80f86068e9f440c3a78df09ed718cc7b58faca4f7098492252798c9e499c3175277985613dc60b5275870649a2939c34301d703ac3175271960609845b2526f9b0e0984624526d8ca2429a935c5a50bb209ba934c2f305ea009a933c2f705f2009a932c60524c71c7c0024f5d8c663d72169c2b105a53ee63198fb8a4c30b0c11d525f89ee33ca92ec17309c9496e33a872306c1496662185c91879495e328847105f218ba7dac45d09f63ed27e4c6511f9149560458416a4a704b419e410982120c8a840d08106c1261e4c3899709f62622928c9a1249f13c44ca524d86ba1c8c33b524b8e361e72924c64b2491038e07180e50c5d484e3199212a4930be419f5247839e028a922cf9b1b65490e17582e916e949060ec81a6a47f11d4270523d8c6a344a91dc213054148e6203866ea46f19342b7523598962e040908964a46718cc31b8d1ca46315cc2be8b5ca45f18ec688522d95ba07f45af522b80c60942914c3830791489e5b4857f16494896296858aa447096470c8252a44315d46bf52018c7a48027c6c4fb1f193f6e0de8fdaa43f47dc18d4f8d88ba3e3290ecae703fa2da290bc63f242d486e0fe863f220a47741748715098e186290cc63d090e19c290bc5c1242b0b4481252138c7a18fc5d952119d1219ca907d0ed2175483604d851082b313bc0ac50f583fa43d435d520b8b022c1a904c46922fd481e326862f20bf14f482f415f8b660e940af520588d247e2901d167004d48067ac84fb0ce944861bb844b224147fe31e81211f4e121e0bb8486a3fb0bbc865d0cb0f39376e6ed86ba8c2b1ce47c8830505fe03cc30a91e308fd47ee7a991f9873e11fa8fbc209042a009a8fac2c9050546ee32891baa3e7112c8f8c5b3083547be237853d228d47b62378da69b9718e46e5445585c6115430351e78c7e1914680434d869a479a8f5c5c1223d470621186cf0a0542ae85591c11ac547a60b381a8a3cf045418e51e585a20dea8f1c3950a99478627a84f719e1477e2738d44a3bb3e9c7ce9102930f13d427b8986a30b13d48c2479f8f3e476e296858ca3b3139c69751d79f621dea8eac4e7161522767d2889d06011b267de86c8a3a710dc3058402a183110c86051d18136143a7aecf5d0cad473e0e4892090970d4c42551cd88de18ba8e5c045035947261ab865ca38f170485d51c58c7632a28e1c2cf0596108a170c2e10f4547062df8d58a37f170431f8670a37b11b48bf51bb869e3f228dcc5330aa946de2d8855886f707241bd51b5807e09526cfc5331b3d46ce10c8558a36316dc00c8087076a435a8d7c2e90c720caa1fac42f07ea104a8d6c4350a1d3d960378075012e027c7b251ab8806105a065c0cb010146a6273899ea34f18cc31c863517b94696099833ca34714e41058556a343040c23f519f8a5e16fc2c65169a2d211fa59bd19f168613c459b519f89ee13d4594519d8b062c7a8cdcb630b062c828ccc09703b23c5a05ec1a9035a02f40ec50d7a1ae10628cbc0c108b146561688376a32708642aa51918c6e18e45d4518f87f2009a8c6c6331f81462e2e09032a31308fc32e51878c9e08dc299856e9f63116c30b8fb0a30b13dc62e51838b623812812d0250ce5460611c917f8ade45f621d83c4a2f716dc8584fb19f62) (q (ReplayFast.packedGroup 6 0x16dc73247bf80de01c40d387d711b639a43f941018f961f4c442806f003e004c00e84e90f7e206c08087dc8f7f13a444c87d3110a06242c185770f7d1f1610b88988f7f01bc03887c50f7e205c402936321611f1608a87c50fae085c45cc3ab237122c62db88b891331f2c78c47f780de01c40d387dd0fee398a3e5c8850fa61f2a3e7cf551f2e3d323e5c06f003e004c00e8bf7113222c408087cb09ce1f3a458c80909ce39bc40747d391624e643e947cf9cde1f3a3e9c8b10fa6237c5fb887891bf139c737887e8fa722c417e8885031201bc00d801300e216043e98bf702324d8c73788b9273d1f4e0378071034e237c3e985b11171237e5fb889989d613a47378898916322140c488b10b0615dc78c8fe500de01c446f4fe59fca13a42758bf7113212bc43c4fe58f8a45ec3eb4f19831222c42c1857d110a22045fb8f3d00de01c427487d326c60e9496b48dfa6c622e61d892d6916322145fb88a300de01c427487dd26c6069c23e92d6910b062478c888511623f94445857b22f2237a458cbf71e3222144518189119e1604445807500de0e9420a84491171221678c8bf7031201d4037857d0b0615dc4428f3d11020e9420a844909ce22c2442cfe522f222127f2c5b727453e560c4881b0afa160c2bb8813100a45ec40b4f3d9fca062278cc09727353a0e009801d1d053c161b381151ef122e627388b89da306242c0857311093a5627487d28bcf43b47d341898312179c7f64e8385be087a113c661013e089a471c66b2331179e04f801f096a128c1e24189813e007c0c484a709760f120c4ce6f0311147e16f860486e716bc3c54189813a0dc41b985e710b223bc47a809f013a01d4037807300e223ec2f485c11e7a3a0c4498ed10ffa133c0c488a70fc6138c1b481ab0b76147c20b45e78b5a1e2a1b9c09f013a007c03883cd11c614144538e951cde23d42b888d5270623bc2f385bf013a01d403883731e7a133c7684e959cde3c14038809f003e0f3428288a711c6027447a857111aa4e0c47785e70b7e3a547ca87fc9d2b14bc40f885900ea01cc17582611d2a133c78c4f0591c6027c04e809700e60bc442c886f069220543fe8e6f11ea0b94168857111aa4e0c47785e704c216fc7824f958b72084c7ca903924754ea60c192849d8f01bc03980711cda3b1c13f869a9d7b01bc0398ebca74f3b9c0a08eb2a74b04fc74e48eb813e2fdc47553a3874e4b5a9d0c3b10ab148ee91d88e3013a025c17288f50b72084c2bc8559074e223291dc09d012e01bc0398fdd222a19a4335923b05c93e5603780731f294e7e45884e711353f4604f809d00ea01cc7e848eb8a1a129c28847f78fee23ac1308854a73b02741b8539b9cde07629ccc07500de112c2d98416a72f19ac33690eea563009401182faa31f119c261847f021e042c6f480ff231d1a7611b82df0b6a094c12a834f07e20a8c14c866b0c1a1814063869d25614e561078108a72716d47025391876241246f5538f804611cc0bac17509c94e2e9c58c19271b13ac4fd538b89d2139c4fe5389948e13ac6955387941a13ac2748c6ca70b0e7c1fc8d8aa70701cc03a877ea7030d94107829aa42348441bc537f8c7a04841bb93510e654c7698e8378a6fb0fdc209537b818638629bcc4ef1bad4dde9188b510aee2d529bac23b04a14dce3908dc6a6e324f40fe89b2a4a302fc0d74987930e49444d6536f8c9e0d1a9b6c4a1203d0d8e175826106c543ce2d7853b0b414236846873089af3d341bb825d21e50e461c884d708054dae0718026a6d30d0c939901302653f562db8fd4843716e410d9038a6cf16e42a9526da4da009a9b2c25304aa01841ac4eaf8822068a0dbc1b7036206e47574f03855e0ab41538f02a6c719b40d553618afa29529afc6610cdd4ad627a9032890f18f424386748ed7034c0d9876a9cd73e8c1c28004831714ec95a418583160614735535d8b6e1562072c0e101ca1382450c34911414d6e2278412a6b317546c8418b831639aa9abc2bf04ed4d5621683caa6a70c9c7a653518e361cf41968ebf8c2e1222735ce7102fe39aa0c2c1851d7d4d3e16285e8a69b038c08c534b8bc209b42d053499c4e09ba1ecc3d920b94d1e1f684dea68b009401182fb070d4d0e525890d0392284a9a0c933126213dc49f533f9456288427a8a1e81cf039c099533d818607624bbc43307160f324b3c4f712ce07240e2890492cf259c0e18a0a922b245464189770386286a48ac91514a607044d649158392071448a531f8b564c7a99dc04f00a20cba99cce0f0d0e117c9455337936a12cc6a8414d829a4cd606f8134a667044419153318782499c7e4532f8096087a996c11511653a3e74786749feb198470247518a0605bc7fa8750869b0bc41a6532b846e193c994c53b0add4c9e20084dea64b1c341af532380964a323a7c63f0e9d3b0631f8ec11f4d4c8606a81b102dd07ce139826f03e6167a83fc59b20fd42262d7853521114c7e29a85a0a63b4c4c398531b874a3ec298cc6371f854c5e0798dfea62b119c9864eed8c7a3b041774e539d723bb472953138e424c3e175835e9f830bac9878fc0a62303ec987c0f3261b0e9423f530b82ce371a984c3ab1d094c1e09e8378a60b18ac981c61d06854c06175868aa5ff3ef41758fb10d154bf6176832aa5f7097414d52f98c5e) (ReplayFast.packedGroup 6 0x16a4935507588e646f282ec667251d3e3631e8f8ca023198480846418c6619027d5c5b921d53dee17b91669d1319e4885407f80fe4262651cca3197e13dc6594b678d7a417420b4b658b3e169421d907483c7078c12c448d8866236435e848d11924a7a5a4c0471f552cc61f08b1382b61e2250ac6690825136e26d8f7a92e318743158623277124e6089810320bd243e48781c303922852487c90f12e11a8e58993d316ca2d9c35186f186f21bc47d646a38d462d2458981c91272129459893d31d1150162da8f66a7a72c4c3518b49097224e40e48b6709464f4a742c5b70762376474286290a7211fc86790dca8070ec497754018e360caa9fec12127f94ffe0f29356a7a72c4c3518b4921da4f4a9fec2ed1dd94e4e1b493929d131a8c5a48b651eae1e147ac82ef16cd2d8e1768f6c964318f41bb8e890ce91a8e35184b116c91a8e3518b2116c54fee07991e884531af4114519b8a6637aa8c4c3a721152d6e0e0837896a7191c2999039231245fa590d19b16b615f48bd8b528d4712bc59084b116ca1a8c96c858116a54fd616182588d474fd4889867d089e16cc25986a30c194fe60e08db71ead4fde234936323f1444e33e9112a7eb113c33e85b30c0612c45b284ef0b7a3ee45b350438762410a9f9d3f31afe17246c253f38b82170c6be45bf9b0636242df8d86a74f4e9c72642d388620b4a9f8d35705314fbe2d2859f057e17aa349c06b0d254fb69588a9ca7d708841648252a7d308847c3434d86ce0d327cfcf9f0655233e2d588cea7cf0bb43bd4a7b94f63f7455e53e59e3218a46f653e38c663ba29f0cfad1f8e1e3c28b8388a7bf4f747e353d99d821e6c3d18fbd0e421cb49ec80faa7bb13bc28b87f127b7059c98e53d986f203f41af53d79d223eb29eac3ed1b794f4e1778b30a7a315fc2be8ce8a79f06cc0e653cda6c615147c7801702314f2e33c851ea793119c1fe8de908fd030629a8f190b6e233c80281e500860a3c06053c7874e4d7221ac43527014f1654e83c4a78702640e953c18b82476a9dfcc0103922faa9dec047008606b29ddc09703ad467e130919ea4071634745835ca1670bc485992028d9303dc0a286c91f314ee654e83c8a76f359425c89aca76b19f47045221a4d23e8c3175069a2be3592668ccd120d248842c0857b1ad1488683492211ae940c62d69030a443151c8349220a0b700941378275057e416a9d9c15d0f1104261a98108a5cf16cc6f951b388ca11a49624e098cbe38221ced2e7229637141ce91b29f3b440c7ce90ba8f0717643c153b18aaa1564315866d06410d2e1d9847e821b0bc41a5810d063d4ebe0e080f721454eb61b481a8a7570bc41a58fc8a74718cc9cd8d2aa73f0b7c2da8f5ea73718cc31b849f19e94e661b2820f11414e061c28402a6c7008c00c8118a653299c07b8b689e433adc74f813f1ca117c62f885f31e4149562788d1ca47733bc27b8d22a3f7349c8f08d44a38b0e942615147874a106a88cc0e70986192c1a04b5b96b615dc5b14747855a1d1a883c16709ca40a61f68ffea02b0ba496e4ff18cc24b8a7f6c5b90aad3f960798fc29b5b0d9c6d64f95816a1e5a0edcf4d1b8e09940ed816e9f130bb40908f6a9eeb371c0b38ddf1f8d3da67d6878f1eba1cb42de910706ed3cf61308b749e330ff43cc40c1811a02640608f8904e13b468fd80269d8f19a4762c4131d6b1064060808c9d2b021c1d984189cc716ec92a4e178c56187419f4cdb8b72084c81c48db816a236a2fec2b90bfa0b92247c48f093607ba668ccd11c2e336c6724dcd8bc617ac21b85a4956f0fdc46348eb87060f1246fc383004d227e153889e91b70aac34648cf8a6a155a077c5af054503b607680ef119315942b6862e918f16b46c845698ac615a224ec01900c50b4e2fe8458845b14ec2cd856e81d708b455b901a81d3109c169400f81d203aa006c00d001e049c55b849c91730e2c7b448a3870e373244fc27b05a90e4621a83908e8f01ac3a3489984f6015a445cde3261d2216171860d018e096a43cca5d09d234ca0c2c5b505be4e020c0c1850301078e0f1825a90ab3d545eb484da02a253a424ceb51c9d206e74182a0902f191c409c5d526511fde09283788fe7143411380a28f13031c97444cf8f1210bc26747ef8382483a3e9cb1b01f630023e2c63d23891efe0e48e928f1316a433c86030bae1e2430688eb2231133e2589028820322c4080418988ca451a080c1890f7e1f140808581099d1f2e0fe927a899f01d40af88de82031f143df810105be3af41b48e9482031f14039810103164e643e9436d8e5a0dda080c7ef1192133c40987bf020201d4039807106da0d3c762884886db1fbc464809d00ea01cc424836d04c23dd476344cf82020d4c3df809d00ea01c43e5836d1e4a133c76447cba01e3a523e2c8b10f961f1425b81008fbb08dc12c47bf97ee1efa3ebc34b1bdd1f4e0c48ed1110215ec463477980ea01cc3bc47cb831216042c188ce8f8b0624445857d11011efe3df818900ea22c40af889b0b0221e23dfc1891e7a228c2c1857710f245ec44f41018fa604043df8bf710111efe08088990f9606245fb87c51146160c2bb88791172227a080c10111321f2c0c488550b0615dc41c917b1099040608087cb0fa63e52080c101113222147f881890f964e0c3fb85770f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x13ce24f836901e603dc232847f09e60ec452444f386d2127c07b8581144110de0c38369093e4e2a0bfc437270103f61768f55066239cc3c3878f027a06d406992ed0e421cb47078f4d1b8e0ddc36d806b054e05fc07e80b520aa13cc0e650e7881e4fc215bc371056e439a733ce670fc544fe4cf90ff89d2244a879c25d21e5436e13485a2a19718ac314900d825e03c26e1cc4d0b0231ba4efc5e11b211d761038211004d0bee0f788c9046e0bea2b0ca5b0afe299a148c3790e621ccc7de86a11b85061e24f836909460d9414886510ac2277c0c393e1030e277c1b2836909460a4432885610eba4e5427589e0830f277c1b2836909460a443288561201a061ca088bf0a01b277c1b2836909460a4432894150ac1061e0c389fd272a27a20c3d243030e2dd485684a512ad061e0c380fb1d261c2c0c19324830f06340c3931c93bf0d941b484a3052219442b0864d13be3564250857b1995277e1b28369098a128c14886310ca215848b589df09d6286a4efc48109d6281c4f982eb1f86277c19880fd1ce515862b0900d169a29446408bcb215a489a806d13f229a131424084eb201a4f74502429188da0a4424884e0a01b28144ed935913e13c2e07b940c9973499c078475d89d627d2148c36902ce0a442778de50eba32e4251836906ca403427590db06ca432c78550dba1b6128481a8c010b02504a806d00d13a627f486dcfc50e464c3a806d00d094a128481a90ff0b022842806d00d2696129447f500da7be1294250903521fe16044ff4cb98eba0da46f28cb9094240d479aca2b0b02297265cc4eb094240d4526cccb0b0235423aec36902ce128c1b284a52836453c8a0930f263a1c947c880fb031a4524528429189420a422b0ca6b09d63592148c29106d20d9486d829106d2059c79a81f70d3630b42758a0685230da46c6900d19b611b452686671ef6137c1c5816709464b5424083650cd619b46eb8f3503ee0a441089279004e499c294856101ca4cdc302834f208e0e5465c8fad0f0e1d742a693b728264f5c27589fe997332e42a6875b0ec63d64386871527a61844339941705d6506e615941989d62812a0bc6a30b822da29e9c35f282d3cd62368a4d06d2363480684df0946129479a80e505f2411c9e9840b1bce0cec14c5329a652270aa0bc2ff16054cde3339336a82b2bc49ca8afca8273094a038d509f2f3e5c7aa5411a72a2e1a913c4a51355277e27589df0c72195c3c38721244e4c3c503522789d6371c89b89f493bf277ca0389f28a3f19ac336851ea1b745ac5a74f1ba1b6489a526c369094a0754251836506b211b426f8de506de363473c8a4c8beb3c9c78d85f51e554ea69d4869aa81f2d1c27589d6a81b0704749540b87fa105a87fca2b141228a487f86f0a81307149085407a19a4c3a9eccb4513aa071458753d38cce23241a353b796ae2d144ea8b0f16b2071437853958c7e3f1c32b84ef0f0e1fc4390930aa6b30bb49ec8fa6a66f23241a1517d991245c69a58d76949b11b423f849f1bbe102c0ea8a4c9cf33a74773813d1d6529361b78e9d1dce3acc73c80d30061269e2ce862e921f243c63e8a4d0382269a4b9c9a912e6071448850859ac2421453350ff920628240e48a20a1b307dc34d4f4782fe0de27a0c213236d3c2e7e28b4e9bbf12546c687f09a33059c6ef4cb994b644f465c80f716ad32e661a8c8b1a9e26cc3df8b5699471884313862d25e52f8e86c8a5884e318ac31086270c5a389c0f593570add07b63158621096e12941e4827103da45fa5dac45d09f61212138c4a5096e1af41e4917d118e09c22c4c6390c662ed2138c271096612dc25284b9078a027c07f813b0d7a0f1421c8dbd013e1dcc173862d1f160d2c933858922e22f8c2738cfe97c711745f184e720d24edc6a7852d1d1d2f8e909864517d116262c48be30cae1e147ac87411946117424284f109f6357a651ccfb1a3213d433a45898b12139c67b85811949162631b845d09ce3d5c3c387850ef61d04296861309f64cda138cca3094a12dc1e286bd087236f405083c922fa1dcc25c8589197a3d048b38cb90c0e18ac310856f22ce0b7c12182711e153d066de8cbb0afa3e2c65a4589894a12dc1e286bd087236f41e4917d0ee612e425985891a5236f47a085831a4d3d0631586210b0215bc9ca86068b13129425b86bd078a10e46de84b90ee645f404f80ff19460f2487f8f4722ce16247c5858123fa33b22c4cdbd0c5a3d041a58d3f01424d6413b8f3b0b123c527a0c62d06964d647a04f478d7a0f1421c8dbd079245f43b988c727a634fc6a184410b823d1a9e9c6bd078a10e46de87731f16160c2c08d2ea1ff351c87f85831a8943fe31586210b0234cc05490ff0add328e25284b7078a1af421c877319454e56690823d01514e3e8af8d46a6b3028404f926706e903fe07f810f004d328e6de84b9094a12dc2598f8b19464d649c78cf30b0233b29c7c4f71a664d6e2c08d46a6b334842c09068a697072437851258c7a4492990c3f9271d41d6314907485a7033416951898b7646227f8c5bb1fe117f606685fca53f0d4c9ca528f8b664d6a939c53f269541fe21b907ea4d705fc99046418caa1902744c5b31d1146f61f593b28c0316ac30051678b524d62885c65f087619847c2934f00091a263308689000943ae17c9272a133) (ReplayFast.packedGroup 6 0x15248ee50f3a1e61dd23a5c0b50e95526e24f8cb0a93309849e0474785da18cc9e98f5506621e1c3c2878f1f9606d439087170e5a10a47a6832b06ee02d43a345c78b7a171a1b6c2d106d95106a208b9aa7a333549e88ce6a92f177c2f080a28867177c2198d90a92b2e945d18b97172a13ec7e354939c4e09d2364c1c10d9128262758a08a92313ac58d548f86d61e42a46c4eb12f1522e07993189d232bb453c8b6f291607f4748548b97463d5c5ca548988ca481aa43c79516c552162758a22a90707048295481801e0cf2a3fc4eb199151f651184eb198151ee4f184eb173151e64fb84eb180103c607894778696009aa3ad44f199151ce16b8170a8e30264161806304a951be316862b23f20d2c91051d38c5e474c23b8412a8db026c0e94f319e62075aa35cad1035951a6627946789ce3132a32d1031f3207dc0799110a8c7414ca30c6150e651cfe0e4873f16c5517e8678ed0a22321a48889420a8a7514c592544386d2510aa2dc25728b6094aa2ec25704a600fca2dc0c500c502f694880bca88b51146055459822a489aa2bd2b12789515615c93f4a36718a48d9545383fa2abaa28c6b107e206baa27c4eb145151361309202a8970ddc12e82c9075d512688a8a78a88f44545b75445980615f460454438b76022c1505441974215f45d1543f811606b2a1ec5bd279716d49e540bf817e0b92a1dc64d09854c9e2399327004d50e61f7862ea4d708248fb854124d550de2d7866ea86b3d5c6504fcd8cfa3f32a19c0df0265003e0078132a86307dca10542f8222130aa16d427064150a608a9428a85717243cf4407880e137aa14cdad284f18b423f52b7a56e3d32a12c3690535508e164942186d2022c2dd82a2a83f19f4a0a541d822a0d9ca0bc47f0c5a0c72a0ac5b525c5504e1d58600a7bb40c43148dd6a39701248e55349999215fc6b052978e7a184a8bac59f0b4a0afc9a450d185da0bac578504b8b6e412a835c6bd1bb93c761d38e0a9cf716f47ce4e7782421d3a651c023244e1dbc4504b37835e19b420d48fd9a96098461246c5947a28bc27d8a5287bb07ac14d4375988a15fc60541eda2ea35c48688d84817301c405140ad966e4f7459c40ab815639ec05c8e76815702ac0568f1c81db091c0f6823701da0dd40aa813686eb126407641ed87ba00fc1c19229078e026c252806281db0f74076941301da0f74835803f07060dd404f843304623d4c0f688c90acb1b140024375870612941e240ed87ba41ac122803f070609041f3806307e2025c04c809b01860f1c118907307060f1c1e2802708e215942b580ed06ea16b470386bf030e0a8a076c66101da13821bac383078a009c238847d282a059c0788ca305320dd40d38e791c524a5c47e541587060f1c2018027082e1994076836f1d9141ae1ee803f20d6018c1ee823728271294914506b87060f74835803f012e499c7ec8340a81b28240b48c4ca65329ac52284fb1471162631b8588851b16d4146526d9ea611fa8e6d1cd24d949ae330862f08e711d423980269d87046c0d981b703763b0a65cc9c32652311464e940d16d11a7e7e28d7684cb07841568264805749ac34f802a8673095412d823b067232e2a08c5af0a8609ac2d053f39e9616829d2d3a51c993fbe1b28feea7e342ac6ad53df8d7e3fdc19f507788ea03c23aac07320ed0b060348754805f02c4160802ea7bb2d3c27d8b2aa287450c6a853d39eaa3d6c85d536b80764daa057cd831b1201562b88d78805700ac057814300a94ede06684588b7f4fcc2df53958cfa113c3068417017e3802913c3491165463e316846908d647dc6d650598c4218ac2b74e01882e416420945c583ee36ca1c4ce010cd619b41c482df1ebd0e261b4918f14b638043ef8a0514320d944ed8187147209e453393b703f229ac31e85c507120e949ca45c787fa231a2e2c70b1f7a3d6438687310ce619d43ea877506f20ddc2e385c5036a489a1c4c63d01f63ec4079847f0966119c4898a4509f619d424387a3027a0e229dbc36906ca276c5028187147229ac6d9870b1eb218f434d867502ce132c27790631489463e1d8866d211538061b481871472294470087a305de29aa700c3691c020e2450c46a988ba13c43544e0186d229448c78cdb1c020da452d8a190392244c53384b7272b15fc5144e0186d21f8c335866d05be181430685db0bba38028c7c36914c245741b48a1914a2072448984b714520da43f18187079e15d452d83b1257a463a99bc3a519a1287e335866d143d3e7e7cf8378a1972b148654a1f85be084c8378a1f0c094c962748b3ea29307140b484f2a1cf13ac5a34e0389d624ca50fc66b0cda084c8458e03257a439a0c3c437093e061c1b484a322b913ce3598dc6886f061c2799325086e287c2758fc309d24e8a50fca1f093e0da48a4932509e610dc07d87150f1e127c0c383691f5a139c9c44a1f830e0da499b84eb0942139c50f5381949213a46905337893e061c1b484a1144213a46595325893e061c1b4836522b113ce24f818706ca0da42799158a5ab499c0138543202513ce1b4849f09e6061c9c344f3894213ca913c0b50d25455627a8fc6a29316042bd8a4919b6292a279c4a5030e0da42799149244e4d2c8aa522786d245242798187229b139c483514989d613ce24f818706d213cc4cb84e91211)) (q (ReplayFast.packedGroup 6 0x13ec34f476f9aee30cc34f8d19280d17f62c1865506724f4496e8c50867312bc049c09318f2024c6a692dd1aa1024e049945911f9073e0b99076820f193c807836705e204049138ca30692228411b876f06860f0409940938bfa2d5404985fd0caa334425b89b111fa32246b486350cae1e1c7de8c331b6607dc7e180f30caa334408081c9217a139c1648d2f08ce11fc1d6839b07d20954119822f004e05cc19c40938bfa23f4644809322e226c2049c23702020d3c5638d07020e494c7e481cf01264162563d1fd1aed17f647e94590bf904b633091330ec1041e11b8101025a4cc4083805b02c917f62bb88fd0bfa41b45a88c85281226bc0e48ac71a0619542508cd0958f15dc31b8f57217a1e1c16482d11f7a2b1c56754098caa12dc66850c3969211fa70dd31909ce03cc98a8c6e966f040c93647499c360dda2fec58311fa17f41a78b37218618cc273874917e62c3c6378fc301e64c52861cc3716b232344da81c9281218dc7ab90bd0f0e0b241688fbd15ae2b1ea188db28bfb160c2fe8b37158e430c3a49422966f19549e88c51269625ea2fec2370c9e521413e9059087608dc82c85bd0b0623f432a85fd1eba4f422fec23720b204041dc806124ce1f7412b81070422010c02582b90bfa491c59b54858b061954a4293d1294a3142a42c0611bce1f72a11c1c906f21ccc3508f572813128468547498e92072486153dfa3fa129468152dd9f5a1e3c3968f5d23d317cc1bb47499eba3eb42f98748a18726d48fe83bd13152b1e1de8c8d23fa31824ffc4eb14b127262de8f5c91fb430c47e8a5913fe292452b85830aee288c52a83b90c9e08dc5088ac705e20d249cc834313924f7ca11826103aa242c0e48ede958f29244ea84e7074a28fc25084671462522c23f48fd91fa13ac6a685771a9123f6a4290c30caa160c47e91e9199e4f4462886330b82502247ec2370c9e430c1dc84eb184a31e496e8b4505e20d249cc8343158e4f7ca1188fd03aa268c0e08edea5bb0bac2508cf7096e18dc96e89a2a90b13ac6a65423820201840869422a8a708dc32782f1067e379c1f187dca883374454e92c4a8474eb40958026a81b43ac94353ad845e082412b410d842a0432861c655218633448f493ad0b0652129d6c64f0a7608dc2b785bd1aee3ee427784f51a5e41d46eb51e99982160c6a650c3a18647a299fc4f71f7147a652484e9074a4f2469050c389d6139c1d293c9147d11be23792069f970fec7634f7589d6330a7afc1f728851dae09e876a9cef07dc7ce4cb3a31e11fa4fbc1f72845209e0d488271992513c0d48827199233a462c8c0b1746334c4fb8cb29c674b6c27a879b0bce409c8ee8721039634d47a64cb3964a139c65e94510a2e409c8ee82c903ee5084a2949f78352430a413c1a919d2209c51489f71815209e7ba81a919d2334c5d1836f104e2c9433e84b313060d647089405093e514c73b8cae904f06a46748c0b104e28a44fbc4e9294e32f2413c1a918b2302c1b784b31c6651023a5c5b31ebd06a60d48f7513ee3f2c3a58fad1f8e209c3c387850f1e1c84985872d1b8e4cfc0b48c4d226a32ca3a5c9f71f5a1e1c3c287210e964c2c6e38e9128191d2e259874a9f97303462d8a2b1eaa0cc43c387210306371a4fbcba513c62e0437881c1038a250c2598b98904f2fac4fb909518011d2e5f589f721a625420d4c82703524eb4a4d874b189e3eb47e5878509ea4c2c62647d39e0a463a3a5c2ed02fa3d54378874b1ce61e1c0de813d26963ef439087d306be0d9c08a91e8a94b33049a591fd22a7454c4bd549b904e4eb47ba81a909663a444b28f89093e312a9d6cf75104e06a45f593ad180247f45ff84a512a24efc19853ad9d222faa0d4cc0d19aa316ca4d8ccb1eaa0cc43c381bd03921c844c28dc70216059c0d493ad06ce2ac488d8b26a9373034259898505da39cc090949aa92b0ff47a8474b85da3d547e593d30de239cc3c3878f08521c843968f4d06be0ddc153874a9d230cc47e381bd26e5209e7ba8ba517362e044138b99269647f44a184a51729209e1b784b3104e0d6470886ad093e3a42413cb81104e2e9408a849f231e11fc7e386f1292a13bc0de8dbd080a427a9b9c4ef22253dd67ba8ce91746302c9b98a2909d2529465e54a984c21e7aa51c12105da528c7b654a79746529662c84eb199251440e0949f8966260a9b9cf7518b2302c5d182ed19a63394674863f293e2c94a528cbd28a24c2c0de870b0e5e36cc180837728a603cc2f993ad26e619caa52cb2518162e8c17684e71992529424f8caea94b18fca4ec4fb08ba52729b9c16726e61e6a985cf590e1a4c2c7d34eed82423bb2a51c7191d821c84985c4ef2615528609084fb1d81527e7ba90c398b204541b38c0b174633a431f944108ce11fca2881bd035e06a420581671b7a371c27790c2a8a3179c2798e8789de059c8314e3393060454233847f06ce2e8c24f9451195e04dc5b181210e363a1c719873302860de2a20cc0b19d232f4a2084e709663322a20cc591746260c37b8caf093e33240e484f50bcd1bde7c686f716c53dd6a2293d128823dd42be949f198e3eb47e584e70f0e13bc65d872126174c2c831549f896626047c4849f19593dd6a4f8cc123fa329c2328fad0f0e139c3908f751969527e259897b1f12127c653549d9d1e) (ReplayFast.packedGroup 6 0x17ee02d83c10126176c6e485fb08ca310234ec4650cc231022fdc05b0126119411b83c10c9e0404313862b05f20bdc93381010bf617f423f8b4926d609522fec04b236917ee17e82df0bf6433c1b5411b8202499c11b82f70c56189c32791330d3a433c1a5836b26d617ec12a41078942016a02fc237069e46ec92990590bba0dc202dc10700be046c22b805b088f482c587405b8126017c083811b08ae0f84353863300b619f44e485fd088e181c1648527037a42f2443cafb0b022bfa22bc2370c9e236a08dc09300b6041c08d834f046e193c82c85fd0686111c21c8153213d046e02f8107110e27241f0405f8126041c02f8f1b00b608dc08d86a708ae3d742de8db50bf91a9e2778fb90b7a10e42fe44579f5a1e1463e864f08ae15bc90086290d7a137c6e14457812619f408085db0bba36ec22b80a28237024c083805f18fa3c6c11b834f0236370c83a86a70bfa1af421c84de8d4f17741b8888880bf041c049805b00be1a9c68e8f5d0b7a17f421c8db5888e51b484f4d1d9f823cd407b878183820a42353c09300b619f43c085db088e1a9a3c0c09300b6041c08085fd0b7a17746da878126e63ee23c0c1070f023f12288c5110a4d1e067ab87870ece3ef404981070bfa16f4327823710261e042c08ce3181a476c6d9826103ee1a745584781a36630dc98c80f3009a11fa2fec2370c9e3f4c82c93c480bf024c02d82370c9e04041a788890bfa05840aa805f068641643c09112932b070485e82c90e950a3616f828c820f12bc02dc655020e016c26148db85e20d2446d405b820e016c44383e1132a47f464dcb1b0b022d124cacb190b022cb21f0cb270b022d62083c05b0126041c4ca83e119362c321f0c2370c9e0bc41a483e1067d326e8fe8b08820f016c049864f046e204c25b8d1d19362cac4c48cfb05e2041c1a4939903aa28bc19f8ff7156a30440e082611dbd326e02d8995096e34747e48c9b12664fe44e94d1d80b6265468e8fc9193613ac4e74d1da3fa265602d899519362d3a4cac05b132a45ac64dc34928a526561dc864f0202041c24284e7168619842339315127218ba02dc99500b63c6c50791fd18fb31842c08c4a941f31e42c08c4e80b72654049864f046e204c64d805b18c2317c6328fad09d61e1c50587671a3a16f47dc922509de4f548c2405b993618cc4ca805b0126193c11b881323fa31e44b58c7d1f5a1e1c3c287671fca283c96f8bf09fcb34742de92011f72489463684ef27a9326e4ca86550126193c11b8813193631ac6418c8d286a1e1c27587671fca286a4cac05b0caa26542614fc59a1616046584fc1936a16044c249958126265451dcfad0f1e1cb48908f5c93834d2c4c5499580b6270448a829106f21ccc3508f57132a03dc51d49c18126193c11b88131f8227046808d5f1eae34743c385bd0ece3f1491249c1938226540e4829101e6139c98a8cf49383193c11b88131eae1e1c3c787670e5a3e944e08fe59a3a14b42de858b1f8b0fb40af4fc19aa2508c4da405b8c9e08dc080834f0e6e016c25b8f1b1f8a16046278c4b023646cc62686611ef63f045044fc5869e08dc32787370202318408d91b318de19847bd8d371f83042ca2f4f1b98b61604646412d88ce04b26aac4eb141534de63c8c4789d628425f1c4eb1439016e1a7864f046e04042fe815d02aa016c1a1920524cd236e19f8fd91bce488a1f0cde706e21f741f092c891130d3c11b864f020209f482c843b0bba028c0a4805f0fb9221e1a782370c9e1cdc0808be28e931c1c16a45fd846e1f7412b82c903ee1d22049c5fd093e024c2be8581110e331c62b80930b0219549e885fd0afa12949a58980910f12842fec8870bfa311a443c0930afa311c2c088891aaa221c049857d0b02236c62b93f913012f8e178810d04fa417ca20417789d2307a08dc45d0c9e046c27d862b02ed236e2578c46910f311c04988870afa1604444c4af1959221e62380930afa355444384af17c5221e62380930caa041c44384af1e35221e62380930afa160432a84af27a222244438c571302511407ac0f50de103e67de82eb1b6615243bd40f5837e3d5c3c7872d0f0a3d643c38fbd0c6e3f0c6d98fc506ee34dc07c80f503f213fc33988db08be1a1a6aac4b3188d34de6d985492601311e049857d0ae6311c6aa84eb012615cc2be8c4714be024c2b9857d188e343c69b8d549f4711fc7f28c3a9a6f024c69b9459246134de04985730afa139c69b86370caa33442338fc11875311e049857d0b02311c6638655195a47f49e84c47812615f425b8c471f4633f42be89a927f231fa6dbc1c11b6d3e8e2758c469b9337447d144858c5a499c1d68dc882ef18cc327856f0b7a12140bb9032988f311c049857d096e3f2452789112696285a7e4c9c91a3b08dc32781010ade18a449c930c988f024c2be8a69012615f40838d631a3a2dac623931901e64c548ef4ca38f0e1e141d292fe8673197c96a40938126127c19c45fd8caa12bc66843998732104a19cc5fd194626c4644833914b24fe46834d19820a009a651c4b301252b1e3278237069e1cdc08690b2823713ec22e83430236121a47eca1109d231ba39bc2f925991a7e39b8db286731a7c32a833919a11dbe0b393128d3f17f40838b55046e341c7ab87851eb21a7c697833920ea1dba34fcf591aee))) (q (q (ReplayFast.packedGroup 6 0x45fc11c80f4997714dc65d454f8a9e352270dd0651301367e04d82e499bf287c7d54cbb8742382a65bc043008e06ba13ed247035d082e299838322fd03d61d18e1a80b7016c07a820b196e0eac3008641094209f465d8577095e2d1c2758f1b13ad32ee02d8cb70756190407a820b19763c6c4ec4cbb895e13ac5a54cb7841603d402d8cb716ba461c2de8cbb0b062c9c96e8b0699773d745b54cb78692085c6f7847d0c812d765ae857723392d76591857b16b9190610b8fc4841703d402d8cbb04160eac300827d0c8210ea105c05b076232ec10585830aee016c3008cdf1952190466e90671f7213ec65b8dff01e63f0c6024cdf80b632ec105858301ea461c8d98e1d2216367c23f81f705ce03cc8c68ee90c6e32c265dc20b0b0615dc07a805b1fb6128466e83b100b641149ae80f303ee4f8a105c05b041630261d886008417016c10580f5181248cc21dd3c7209607dc8a8420b84160ec402d420b981203d4105857b19be32b467385c91f5a3ee43c384ef09f61d9c65d8dbd07da43e2105c0f5181248cc105843b00b640cc52f8fa38b6e412c9ae810311593026250805b1f4615ec31a83b101ea119423f80f31f8630227d1c05b076203d421d8d810c6611947d1503381ee3fde77481f726b9082e21d80f51fee082c25b89c5137a26dc4c885c9267e12bc4d44f1b820216dc10cd04b02060e72105c43b1fee03d478d805b076203d4919805b020240cc0fb821904163ba4079926ca0db12cc8b450338202155431485370a7203fc23f4ff7894203d42528f1b936e15ec4c0443b81ea016c2998fdb04fa46cc91992c51c3a0e8c0fb915108fd09f68c3864f046e10ec9a7910b0202464c13e8f1a9fcb026c0464fdb820214cc11b9187077a0f0488583c324ae3f6c7f2900f0b563fdc2f4500f8432082c0134ff7857246e42fe94709fcb040481c914b0432009a7edc2370786461c080834f24a64cc49a7821920dd3f2627793469e3714cc327856f07763c6a7e2c1010aaa4ec479ac5370a72111a78dc64f269e003c9b74e1d8a66193c0808553237219941db83a323021a9a70dc533076e1a9a6f4d46d0a4d37261b38df2915b376408085510c52188c30e90c2874f22b400240f581ea0e9c02d4dc38cbe14d492b43a7874e16c4225917b278e1804961908b1b864b646da4dc38b62106a6dac08d05264aaa6d2d343038207144d24d4988ee18ba541c40f0c0d03d607a805b0b6237641d88a829a6b3ba405643f587ea143a64dc1011bb20ec482585510a7203fa441c8d91ede49f417182df1c0103e62288445014503d6821805b81f212bc02d40938cfa4e7a02dc09300b603e407a88831935311e7d6878f0e5a1e1c39093d725660dda441cd19162103d607c805b188e51642598d35095e15cc380858119ba220c6298ca912fa2c7c07a8c049a6b127c07c4c4781f2016c04985810ae619f43a584af093e12cc1648c53144a1904623897c9a333eb43c28f590c6619f4148874b089e16f416486711fb642f2623c1c121792c46642857b18a1270633e82910b66113c89393948de3160484741c79f1e495a07cc0930bde03e4588857b1382354463c8cc11a3251645a28c471346128467b8f570f0e1e3c390872d184a4f5c37883771eba1dd40e385c91a69346607c89c1162215ec6608c791492311c4d184a127f233da623c0f913822c442bd84b71981270658886350af603e44e08cd50cae1e1c7de84eb14ba51645ac84e71a66119c9888c369383346407c8c471a9247f44e04d49988e2c442bd80f9090212849a59152988f2c442bd80f918a22fcc2508c61188e3524a2c8b0e9a9315ec70d8c50946313ac5184d19a7c22c442bd80f9096e3142651d1d11c012c4607c805b1ada016c6428d4926964f7c4d740f99a3215cc02d809301f231ec51d8d5881f334642b9805b162230fc25086410cae1e1c07c8b6106924cb42758a6281f33ef498d80f896234f842b9805b17ea328c5888349265a13ac5094ca38c664f5c7d685491945347689a8a329a33016c2b9858118a6330c66e8d19269625f268cc05b0b0215cc66185810ae6016c8fe84a51951326e66a8c7d8af635b25a4d1431a41283e9e6934c83e707cc2d149f988ce37a24e4c5a90baa180a46dc66108ce18ba456c17b1b49222633692d290fb0e9493646a79ea649e20a9c16302a60d0a34ec66d2551115e0c382a0888f045c68c411b93f213ec4fd41079d6e0504728405f8592181202dc09300b6041c22b811b0d4e326c02f869d088e4d2c1f0469d925e160449a445780be115a148c67d0b66443a08dc2fd05221a9c0838f1b0126016c02f864f046e19540808a0f023648dc82c88db09320d1c7e384f51b86418c6de83712592101482389391bc9046e0838a0f0126016c7d687851eb20f042de92b51b8611b408d869c85230a44353c49f00b517ee33e874a8523024c02d805f020e0bf411b85ef020217ec91b86290a7e0a447d6878f0e5a3f1c7ae837906ee10a40da82c9016a0aac4448fa5038222b42c08a2110fa21ec35348ad859214fc31485ef020222bc4568a490d4f1e5c49c827908fe4cbc3534889a7c222244bc48db89de3f1a444c58113450a460838a4d0126016c02f8fc1039208dc2fd92370c5241643278499068e387414881f701e611fc35382db06e11a9e30383e704a9) (ReplayFast.packedGroup 6 0x48940798ee90d450e6e25b8119004e0e6c9364af98896398c16f83af016f181c89d80b695cb43545a44ad785be16d466d8213159f4d947a5829a80573b247928e4d1e523b9c74e84d300550f761ee936495470f7412a48ad8ae6262a31ac63511592a4e31491a11b892a1e91d84f5214929fe985870a94ab016c4dbcbd70ae62f720d4c10903521456250897702bd010e0218db4877735046f2831c8353042425781a884e704541b3941d063a072e1d6839b24d106a60d4810902020e940e58239822a32ca0e5c10902be0fb402d84a10b124bd42ad85ef0cae1e1c7de8767047209cc56b83bb15462b9456681cb15250eee1dd911b1b320984582427380b6042411c92f5089612842c484b70caa195c3c28f590f0e1c841ac836f074a3da48618f271e4619d42a5851504ce2c3211cc4a10b12195c3c38fbd25ea08e422584a10b1212dc32a86570f0a3d641ac92c904e60dbc7938f070cea14545e38f3d14fd0eee35181fd04ce36cc5bc43a9810e0ea211ccaf916fe08e46d941a9821206a408085b308960e940af841b07da36c41dc8f8502a2119c6ff811724d20234620911684732a1c0fe8bd68353042422585b3074a12840af841b095e0eec7c28dff08ce0104864850f01c904260d481090caa334411c874b842e0a4e1d8935c8353016c3a581a90525232e176944c852708e414982390e96042446589c116a11d2e11c810911961d2c2bd858100b64b6456748cb80b60d942da8185041e0b7c7a582a304aa094c1a983f0915b18dc31c8bac8e9715ec2c0823902120a4c52a8bc502122702149c5b30762412c8db8105115908e63a5805b0caa209c68c874b021208e45988b5d15a618e402d8655104e16dc64d90151c3508e608482390e962c7c2b98b1d25b208e43a58109163e15cc58e89cd09d60a4c58d423984720404742874b119508e64db8239136e1d2c084809316a351f42b98f75144926de5a889b70c6a34d25a8c9b70ae61d2c08489c128f926de02d81090e9626dc69b8b9c936f2aac5ce911b19991d2e08485810af61d2c5ae8b5125b215ec4eb858116a20a4c873474b8af6160c2c081090e9635a44db8d1987623e8a4dbc74b0212160c2bd8a5f00b62f6431c85811ad216dc64d9015136d1d2e084874b1a3215ec2c0805b25b22f3c31c86570f0e3ef42bd858100b62f3c16f90f1284134663a581011d0a15ec2c0810900b62b3e5678bce8e971d2c04981091a3208e62da82389a3315ec2c08a55178b13ac378474b9a322f14149c67d0b62113c1d8874b08360a4c8db4bc59a3204245e28d378c7234d61d8904b01e63fda5e2c57b00b627b42758bc49a3304242c0857b14aa13ac4e086f08353195496c81a8966328942bb8a2695a7016c5ce857717412b3e2bd858102122b3c6b39065185d2936a4484c2821345e408488cb80b60f8632a81a882130f8466d83e10212160c2c0805b1ade32245e988cb119a09e48198d76910f483429343e1a2f20f82131c3a305e6111a0e5cf550f1e1cb43c287170c721f3c19892fd06ee098c6e781cb1f050f8608485810b06016c5e986390cae1e1c3908ad28213042404983e08a3f50540c28dfd00090f860848cdb02120f84107810907c20d942da82df030a3f1415181eb086f0fc412a43e182120b7c02d85810caa040421b85890cae1e1c7de851f03ee081c1088f53110e45a452685bd1eba2f5c88183e0949b0f6430348878a3e084408082071ea607dc02d858905be221c7ae8fc70b7a181c3b991f9264203cc69a451f80b6162432b878f0e5a1e1c39085b50a3e16f47ae8c8d17ae30dc443836909ad147e16f85b50a3e1814303829b0cc609c40f5825304aa10b49e283c51662187c8fc488780b632345268a5d212a2f5a21bc58102120b7c2da865500b610dc232864d06de12941ac873b1c223f0c31c92f30cae0a7c3c283f10e2e096411091af06560bb4443499586de19540ea83590e763b9c13393d8909734cc2788d0a821345e42c0810900b6212c83a8ad690972e2468c8bd6821326542c0855b00b6042439d863915ae195c3c38721218642f469b473b97122f0c5eb934b1291042639d8655020212948c78109109641b410a92748e77016c1b785810caa156c7d5863915ae195c3c28f591a6e0bbc39d83591c22130c326846529263c1c7e090bd86621d1c0e489589f832a6c643826117e534de63c87471849265669b84b30b0226547e0907514b93f0631c86570f0e443c31c867d0e960a4416485bd217a07047e0510f8e42430e54d8c8720822fca4cac5810cfa016c5c489eb17ae252431989949a6f016c2c0909f1a6e2844524913714b934de02d8581213e156c56b8d3706621d1c0e28c249f834f4c7e050b389d631e284fc9eb09d62f0a847c6330ce5422e1ec8602a0674f4c8198fc6a0eb4f4c6b9c5bd05212b5e6b98ad7186e419613087ce9f573eac5eb50338b9a3f6e7aa878f0e5a4f4c214833106ee06d47ca4fc5841e0d4c0c2827106353f0e04c82352445387605a91c08e77160409d855b00b63eb43c387851f7a1c5c7ae8fc71f561cec70e88868e77099c8d782e921c61cec73986e903763dfc9454fab96ee2e245798c4715012b4e2c1858100b619540f68bd315a641046194e1d8e8e2c3a6a4d05f0add1546120824d068508e610993a081eb14cc0808dd90aa2)) (q (ReplayFast.packedGroup 6 0x4a3a683cc331aee26c45e98f891a0d1e363c68075070a3e2a83ac9f109d62f2a79ecf3d14c9419e8328fa31ca541964e1857f136540ce35e841499b31af47e04cd799b2335a7c5d2691f1540561fd9174a0170f844c143ffa92e08d46c883ff014537366e685a0857f0afc1374ff78b42168c03a83ee9fdb055c1914fc9a91a240a7e2c42d276d33668338cd89f8710e44754fc1a2c210527d8c31708fe481430f862907923cb611f917e9c9f3cb41eb83d11c9d3e8e7d1857f1f57342469884fb1af13e8e68d8d4309f636227c7ce1900c6045c1914f7588fa36561cf8d949e8f3d1c7ba4f8b888e0c727c1d00b15b5336666c8ce69eeb33f46b184fb23f53d1e8f0925523f53cf62748d3e9e6b45b46ae4f2d9ca20f547964cd799ae338a78dc64706aa1972783cdc524ce404a549c8b107622a4a778ca1102d231ba774d32124cd369e6d3905f24f110de2da8436884f5084a21839785664bca1bfcd9923b60dfc21383969daf43e47e491289d9347146ff443785be08dc21b82a29d7f4c3c7a380fa850f07dc1434e9d93d213a45db4e1ba7220ec495e821d24d937f627589d8854301cc03782a0903716d4039806f10360a7a6f9d32513b1048e091832c9b6b52444e64d9587360c726b7c1f7278d35a6330941e9acf070450b4d5b8226040c6e24d4ba05e4a347314d37824a4a0269ac4eb1aa1333633f92e499674f0c6ca4c9b856a08ea61cc7d3187114de2dc82131fda4bdc8d18537022643725e3cdd90791293e0c690528a3f37ac4588f35272105b62da820f05be0d94151867d1be60dbc002851f02d9285e50b81c9149d242e48590e1210e31e21cdc62d07352f161a493ac976b19843ab4b7f8c7a2ed2574c44f23e100e657480151b5e199c3308039007651aa5bcc0db267112361c5848c96bb19149a8475183721d425a8c6392029292609a846b08fd242e508890b0392292215dd10d0576274a598c23505ae094200cc0190112012486b4b1f8a42106a13bc2a305420b5c13b428d8c5a0a3257cc61f24112b5e5518ac987e20a8a563c62d08d611a48fb831e84e73c1413984c28faf50a40e58dac829708dc19f8343158e1f5c6f3814b04a12b1e1a4864f046e0bc419f939d06920bc43278237067e374439b8ac7071a47da52fc6611ec611b49034a5785e2193c1a48237068604bc8f691f6946349d490349ffa712139c2748a5293ab116420a478d842a0124191464189ce13ac51f4549863e122e31691f90735122622391f706450e6e1798447069649a2146c2f305ea0c2c1a591f9004d08e60908ebf1ed906a678289fe8213492c3ea40538352016c08480530afa0a3411c8af3095e12845d58f570f0e455c7de8467074a11fc07990e284730424257810900a60a3408083a5047215f402d909e851b122c1cd81a900a615f40848641074a0a344d1893509ce40ec98b8998851b0424029857d03520e6c32089d5074a18e432b878d0d2e1e143a08f590a92139c1468121091203cc81d81450d46145c8c58b588913048431c847f08b61222146cb2d051a33b22a4c6390cae1e145a28cf705d21522320c1090942042408089ff0736014c2be81a90b1218e47aa87851eb219045248a5714ba24462e091248c8313ac6a587d51aa116265188cf68a931c5c7b641a982120e6c3208f1b0351122e25b8108853719a4335829a80a7042425b80530212016c488848b17be2f4c29684a101c6162457b86570f0e1e141d292ff16f5122e08484a102120e9431c80530736195c3c686970f0a1d043c38fbd0b122444245903b04ce3ec40798dcb1bfe15248ec8d4c8917014c31c893b16962ccc2738121167e37fc07981450a2e122a2c4c101021216244ffc115231e4c32488cd190b11190608483ab0c81162602981090b12285c257805300b627bc4888a4f03920cc22c4c109095e16224eac4a1021118de644857319211626029805b0b1218e40298109094218dc32b878d0d2e13ac63f8cfd038204840a284e9074a03cc6ff8d268c6f014c27589a88b132f2427589ee8877297c2bb9360873712bc08441a982120e6c0d484a122f625dc7c5439b93aa18dc029810900b60e6c2bb857d0b1210ec8bd940e8877128402d917b0c6a10ea1cdc3a5073627fc5a58ac903ee07f49e38d4c94bf297c2b98a58959f016c5e9857317b127fe4ff839b04ce2d2a4ffc39b179118de31b89d58892042231bc109231206a6084805b035215f42c4c3a5094216245a28bc31492464480a84b71345162627384eb147e275414689ea8353014c08483a50942016c07181a887bb293c2748d268353014c02d86570f0e3ef40d4839b1792356c5a582e90a5a475a1cdc4e709d6290c4f789d9051b37fc079903a835327fc6a640e38c6e18e45d840b785d22dea029c1090352014c07182df030a112c05b815e81c704240d480530202195402d85b505be0a349cb860d15ae2b3c108820715f2198c1cd8f8f09420e9432980e324d90a36225810880a706a42da81092162016c16f828d089612841d293970c0e12dc2c4902f0b7a07541ee820f285a03cc1b78aa300a6195c3c686971eba24540a38ef11dae152c4da499589d626b21eec109089606a416f815f020216d41d2841b0112181c2de83ed205e016c2508589096e4e5c14690b10caa195c3c3876707ba07dc103899524da) (q (ReplayFast.packedGroup 6 0x326c12b43bb9fd622fa15fc5ad0f320afc2cf431d86de04c40889333063a082417a83bb0972144490284888a234eec73343bb8262044418e862b2666082402983bb121a1e34a0b43bb8caa463c02940af8a3a02ba191c9bf12c2270c4928893138d072e0e181c1190104c609884af03950c463148fd11ea507ae4858ee6839704c40f5821504120c4418e81cb07d2505a0e5c2d7039649b2188c1eb041e04c4188847d064636c41f591f0864704c40f5831104120b5c22383b90a290c460988311063a041425a867f03d6085410491810eae438a188c1310622072c1f482d6862307ac1889416863726ac0e2897485af0dbc16b41eb86360bcc1918131095e12d428883bb05be061475e8253088e07ac1fd815e8a230c6c31381310ace0fac84a825b019a14423d7cd831aae13dc68845f59aae13ac530456782620f8c191813106360bcc2b380970132111c12b83b90475159e191847d022e02348f8851184ae096c15a82e485bb335c795417185ba4192098c1711f1e04c406383f1012e3fb42b3831b063a082428884468acf05c47c7809b1fc2188404b946f02e23e3c06383f1012e016493481311fda144604d849f08fa4c847fd851082e305c400f809f0262127c1e2446f8cf64b921ffc5e300a616fc79542dd8b0616044d8417185ba3fbc08b881505e6083c84f820f16623fbc40a82f3088e096c1df817085bb0b747ba941685bb04c424f847d05ba148c6dc903285bb11f4098849f05ba421c09842dd8e9604c424f933508fa0414258882705ba47dc1ff8e4f0a364c84029906687ff041416e91f7062204c4258849f08f2045c32f83ef0c5e194c32f862f0716159c46485a70516096216ec1310962209c24f847d022e0c6c93482dd2642014c99a83ff0a36419a1ffc38b1f82096a16ec1171f9504c60988097273a3e3c16bcbf7027207549d387b309ce1eba098c1311fde205417984470c4e083c316862105ba4bac1b782f508fa0ffc25181351f9211bc1c589f90a160b5c4c38f3f1e720f4c72c42d787fe128c40a81d505ea04d416b446f902a189c107862d0c420b749758fc504b50ffe40a83bb8c4e33320bcc91309d626aa098c3ff041208547c5920507fe082410a8f8b00460eec0bc847d026202348c085b308a23e14209413187fe0c4410482151f16085c1dd817903aa2a743c48fe5026211bc46284c288df008c1b78053094611bc9d3892512c2271c4d989bf137209842fa4fe586de029a54ec3bb08fa47c21ffc3bb064611f41ff8f8f07e2031c8f845f58c7650aa1ffc31b064611f4313909523e2458c12d43bb87fe3e3c1dd85f5041208547c58179018e0fc47a98217240a026c0298311153a42f484c91d122860dbc7f250998946124c89d4a9d86de43e454e4fe5a2ea3ca21ffc5f5041208547c592050bea085c10a847d213242f466884a326aa0ffc7f283caa17b191ca1d50998bea0c4410482151f160dbc0538a9c8263008c0984ac980a6419441345f5863605e41798ff909120c8c08b8ac91f1e239417985f5013208eca2d45f59a820dbc06280c70c5a0f048e891430bea3d1c7944ac986360bcc7fc8ac909113f261b781d5274e3f22564c32304b6045c7e28ac8a03f02846cf4ac988fa0e2c7e042d786de4e9a0bcc65f02f22054107862d0c420b7497582d687ff236420a42dd9f1e0fc4062809922410b5e0bc881505e63fbc08b8f8b0b5e083c32f92e30cfe516c16b8ac904b50b5e17982d705ba0ffc11d4fcba4d2416c8c24e53878e407c46c80a103e5098e0c5853b22ce1754957417984c608541048f8b02f216a47294ecf92da26cc7b489b49ca7197c1cf8fcb0cdd24362d490990b3d05e61318209042a3e2c7a990bd042e08240bc8f8f013215048af417982f24812200c02322d505e61b78023026a150432f81d50622100431781790a16130c3238e53130e3b3c77a8973121615c40c1890c9ca7191c28591751ca542f61318209042a085c7c592051f1615047a9865f062242f4317864919a140566d2896e90970b949ba426386360c8c4258263119d212e18d832305e6111c31586210c5a197c42585a92029212e18d832305e6045c425809904de4612425c31b06460bcc223840106de212c8c5850b130e3ca28c7c67f0eaf197c3ab484ba3163e3c18d832305e6111c20081d5266a142c72984c31e8e212c1ffd4971e36416433483fea317197c251867f0ead427e84f945a880310044fc51858c5645349345181a642089c013451d8a3a15dc2be8d6ca2eb212c7a351718a8245328b6c26f1b9945ae2008174a2c318b40e5847ea2bf09bc8a651579fa247328a9c5411fee07a42f5515180b645728a6c3fb0f31450e8d684e0a277418c8ae513389ce358286acd4f169313ac52d484b96922a1c2b890d510952a1e5438d3b09e2344a5a4d1290ae22d22894ca871ab141a62748d429a3f457c834938f09e2347a890c299054616bc9795117a74a3aca887cad50afe2b9a886c375186943e63328e6b083543c63c590bc93ab01bc03a8097013e2752873c5ad1eca0fba871c05322b9438623e828d06414376205829f0b3a4312361c60d0c0a114422286c2a187296c2748d30a17b197c29d90a7a14e11bc0134909a29a2422852c65f0a7606227f6d37b1fd9365678281151b29427e64d825aa12b17fc12d50878d7a) (ReplayFast.packedGroup 6 0x2214a2d8063091211e40f743ff80560a5c28a83ff00a604c4335802b0cda0c64442836703aa045c9ae82970cce516c0318489004a10d425183c8886b0dbc41384c3091e12049d389b90aea44f21ffc13106ce045c1b2866b005619b418c8885011a041414b851528b6018c7a5825b1fee0b4c8f842d79bbe126c80c4297852e12bc1d281310cd63c6c015829707fe014c1b7836705ae04c4335836500560a5c1b3866d0632045c442808d23e50ffe1ef89c8861b00fc0314297826200ac14b830d093e19ac336908b0bb6127c026430d852e04c4015830d02020b72186c66b06ca0d9c3368319022e22140468ae8852f00ac098866b0cda0a5c186830f807e0f9c8918062861b04c414b830f06ce0dbc1b2802b04c6014c3358f1b0a22130c333866d07fe082410a830d214e10d4302856304b110d61e1814887ff04c43358f1b052e0c3c1b3836f06ca00ac13180530a221522187c13106320124082945d0462040446f4297826219ac78d83650056098c029836f06ce0a5c16bc51105b90a5e098866b1e3600ac1b386670cda0c3c18c8105022e221403182d7149900ae14b83a500550a5e01584b506de0a5c1ff8297086a136e2ca847f04120854188443582620a5c015830f0cce19b42508117020a11e4329862f070b150c29e429782620d9414b8385013a0b721f5c05315d6014c6c38c4920822fa21c2c1310cda1e2c14b83850412085493643858b2a0a5e0988365005619b418c8367052e36c415ac3eb08350a5e12d8257056a212a100d29d05c907ae30580268057080410b802b03d612c4668420183d612c410042518bd6009a100c02b06de08041ff802b04a211f418f425182620d94336862b05e645b404c929d1b724fcc1294201805604c41b2866d0b2a045c0828201013a33446e28556840304c42ca8111020a045c01583650cda516c7a58ff70b32018c54e402b83d604c43368ae50056399441341359d6a364a015c135042a0824098831906ca07ac5728201013a19ac259926d00564dec1f380f1a0e6149a015c1310cd60d9c0f58ae504020d9404e81350632082410b8215061a12cc56380f106de0a5c28d852302e20944948802a852f04c4335836703d62b941008365013a04d418c8209042e085418684b3158e03c4949805306de19b414b80a5222e38044728322852f04c4335836703d62b941008365013a04d418c8209042e085418684b3158e03c424f866d082e380414b888681e349b41b78405070a10d405280f109b605c42938ad9222d029694880a520c510d61c28405086a37a4201409d80a6027404f8892826b04c410081eb15ca0d9c335851d0b1204d401f847d093e0c7c31682f5096605d46df83e7110e018a09ac05306de11f424f831f09660bd409a91170f72122a2c4c47d00ea152228ec1310cda40e40f58ae506ce19ac24f851d0b2a045c08889f90b12018c0ab8e4e8b2b509c18f4589893e0dbc08893351b2609440b8451d83d6127c35e42dd958e11fa128c523274d08060f581310cda0d9424f82010d7a0942161c5810afe41a2128c53b13be38842d2420182620804336878b0a910806098866d0cce0d9c1b281eb061e0c642598117040249cc11884b308fa212c6e68250840314ec3c58f530402168435f826f2536026491542018ad2516a0f5c13106ca0d9c333866b0cda0b0c0fb83190412085c10a830d1eca165428e8f1b04ea0dbc902926d1ea615141ca862f097218c40ea82dd040207aa16ec5e305b908060ea85890eb63d64100890f122a1f5433a86730a2e4fc2100c2011dc1162635d85750afe35ea28ec13106ca0b0c10b85950412014c3368f65061a085418c81f706ce48149368f53072a438c73c8e7d01e2059c75e87250e561ce43d1851d0b1235e41778d4e9d7b014c75e84eb159630ac5e590411ab93af65328a051c62272a73ecd8d228539e61b784a51bbe075473c8ac891f730d41308ad48b2b04c43368365058608242ca8215042e0dbc1b3831119a2128c651850b042e27fc47d8f2899470ff46eb92a719451656186821504120d9433690f10a761af415f42c382620b0c18f866d1eca122a28fd0e508310b0e28f8e7d02620d941b3866d0222045c08282c30b2a36c43c480631b9a105c04d91d1073e11ec6f2905685870b0ca2d4dcd9b621e2420d42c39e960b0a28fce7d0a3e128c66842c38cda439c7fb82c31b9939f6098866b1e3650bc098866b1e3607a2425d16305ca033420d41e9861e42940f4459587960f24050809b004a212a29ec3ef0b2a01cc7fb41e980a60c3c1b286670312045c082853f20be14f40f4809d1125399e0d986d89c9f1e24443427f9e1e3bfc13f8e7c9b730ae493082529b3f26fc4b089b3138e52a44924d9591ca0ae2666c3d11e252b9633d8f1a912717a444948fb9e8e20542b88ae4912701cc1b788ef0ffa216447d889311e9081692c8c48840315d42bf8f831af5001e10080070409326e2a085eba0b64532098c1311b2a507409845998132026c2f545958bc60fbc2cc8595013a454a598c54112190ae615c82e4953b51542f58d9f03c52a1e31f867328021e7245fccdd19d215cc66a4815950e44a218ec57b0b0235b49e98bce826304c418e820f26651ece2d482630f1b17547e6431d826212cc18e45679aea35e481f8d6a8a3b1aec0f6448984b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41240e841ed80fe014c0158355008a379425784790942450c8ae405da0b223941dc82b924d2017412a40f189d6358203fc0f1008a01fc107836506e64584190407f81e201fc02241d18ade187c986407f8a760e942d6920508fe1e2c1cd861f08d647dc0f685e1292e430403f841324da15ac0e841ed8a76381c0f1c6bf0add074683f81f483134d4c9c540f180560c540228355018712bc8c7404580560d540228cd0817b028411d4045817a00ac1a98355008a0fc4127824d048e030c1b380f100a604540d781ad06420dbc41381d10c5a189c17a827115a2018c14c803f03c607b4886910f04c2333413f40f186ce0fc408a81af06423de40e8949720b1030e015835506a602f4022824f049a091c0c4805304520dbc18e83f101860c8482c88e51a82074c7148560818700ac1a980bd008a19ac121803f07ce018c06180f0848700ac0228353017a127c33683f1083222e420d422980560d541a980bd008a093c12682470312014c18e83f100760c2c589806301363f8487c8053093e4f141e286bd0c3e008c183418987e20624077c36501dd06260c482290c4214ec24f85eb22fd08a61f883210cda19ac114803f07ce018c24f80c30a4e502c90642298a76127c57c847e83130fc418a847d0cbe0622022c22906ce011410782e3064218b43138621084e0114107822906ce0b8c7bc85af086651cca104045858e02f4114836700560d4c1aa82e31ef2127c022805306de209c1918209042a0c249498f791da204dc0e79073048607b2022c02b045202f424f87d3008a0c2416d404584520d9c17182c7008a0c82171c1150451011617a82f30c560d9c7bc82bf07fa0112163cc3904510b0e7c292f0845308a418d82c7080a00ac1aa835305c60c7405e851b1b7a0b0a18dc229017a127c18f847f063600ac18583170ee610b400f836f014e2324a398254863f11a43b9431b80560d5417180bd093e08a41a982c7063a0dbc3b986bd004a27e428d82751e7a090e886910f1f46098478a422980560d4c16380bd0636083c1b2822908fa127c19086210c560e0c18f917f0cd2090c5514229863602f424f8228863702f401583530636127c35e804d063e026c3348e008647122c190431fa0e637a4026431b80560d4c05e849f1f620c6ca1692050cd60f1421c8de8863702f424f802b0d7a0dbc0028fb10616045c23c831a863b402c6728a2918b233a45d18ce10b821fba18dc8c919b20952183c17505850b1e163847d060e04042454307858e02f423b849f05b50b0e2b082c321850b1e29d865f017a00ac24f8307062e0c2c18a82c70ee61af401284690a42310446485af0b4e4a6c12a42e380560d5405e849f06a60b8c41343078a7611fc30f846922fe08fca16866d08660f12171c5830b02341a16dc65f0d7a310446342c7a14a14ec32f92f908f21af4620856d13f2167c2d382550cd216bc15982e51ee2221a14bc5bb04ed07a66f2906283c7148428d8406831316b458f4161937e270c2e089c6817b00ac1aa80bd19a1033e18d8912817b00ac05e824d019e36b461c8f05007e49d2067c02b06aa0d4c05e882707e2033c3368667060e0d9418a84c3217a1194852818908fe014c04e8529007e0f9c830915d082e029483b83ed02ce3af439386eb03da443c952910c819f00ac1aa8353017a0934413836f1ff2033c190862d05e6130c1e081610a22009c01f847e819f3fe41b783f100760c2c5898063012e026c82f90f90312130a05ec02b06aa0d4c1b78827019e0d9c08a80bd03c6014c1aa867f06ce029c33783531e0a30e408a90e125ca104494981af03b2239419181ed221a443c1308e9b1d6204fc72541e386ce463a0b0c1710b0616048be8d4c808b0d9c7e5804528d5033e0158355104e0dbc1a981d5019e199c1838365062a130c85e8465214a014c564949302c202948ae416183da443488782611d363b8409e8eb0819f00ac1a983550986119485e81d5104e0dbc33f875700a6029c33792e5013a524c0b09075051a411c0c48321081a10442948249047e438c067850701460b1c2de81ed221a232c887416188ca0dbc0f4830b020a045c3ab809d014e481a015c02b096e0a5a09cce2326aa180a098d2a10d3900c646c8e53004a2cc2015c297097212cc0808297022204c425282db0ca619b4335802b02720d9c0f1831f0496183430284310b7a082416e83651b62136c41383b3240a04ec1b78ac723ee4884068854502c2328c285831d00610b6e098866d052e0444335802b02720d9c0f1831f04961834302836506de098c2ee80530a2203e2018cd1f1d463bd40188e8083c70dbc315848b0ef2014c2884139826200ac14b811109b619b416e9205094a0d941b386670cd60ffc3298139158e122c18f862f0412151421a81e305b60b8c07c8e00886b10142cb8602827304e49dd816487ff04c4336829702220b74252802b06de0d941b386670cd6098c0298511158e122c84585db0ad2052412c42dda5ae0b7214bc435074a00ac1ff8435052e04c41b3866d240a220a28ec58122b9136e10b807b0c560c7a24dcdbd130d123e451831e83c718149fa81e2886b00ac1ff84351f5e187c23f443587fe0a5c098836f06ce136c16e805300e201bc04b87e31e6238a21ffc47d02620c6401582970cce19ac336811707fe12bc258849f0ca6) (ReplayFast.packedGroup 6 0x47c0c28573142506160158353000e015402987b3013a030c8668dc702ce3d3412e8f8902d24f9424f8c5c823f059c63085051de104762de80ef9f9a209a061c96d0ae625ba04ecbf30ae62fd202ac02b06aa0154029800706a603bc04e8d65039609740c2926e813b03bc015835500aa014c0038353013a35746158bcb1176353c4d588bd0c7e0bb40528acb030a09747a693530f3e1c94393872b0e4217342e5871b0dd61e8c3988f6d065a36647d38379023e132470e40a585da18fc82082610e4a1c9c39593530f3e1c6c37587a3059e0b2c2e58f6d065a36647d3811f0992470204ec0ef00560d5402a800706a606a404e820f06ca0b7c2da8185054609740458053018607241bc87310e423d3427589f0813b06a4077802b06aa0154029835303da02740e483790e621cbc39087671eb20bbc0528be117aa2a145d9852d04c238c42c8816709ce0fb47a88bbe814b07241bc872f1eb20bbc399871b0e621c840be863f05da13cc2f38f4d25fa4b6c85d832d02ce3e84277811d02de1b443408dcf0b9242843f88d16813b00ac1aa835300aa014c07781a903da26fc3dc89251366253c296826105da480c8d485c9022a1f4c1468ec9014a433c04e89b883db014c2758a65122627c44e581c90d6641020d4c0ef00560d5402a805306a621644b08b7d0392179c27584e709de13dc502920f184248fc60b82050cc211b461c90cf146103be015835500aa014c0038353193203bc550820f05be50848a740ef97223284640897517f60bb47768c691916139c63a846d0a5a21bc1309203229e172408a828d014a324c867809d839e297a02ac00700aa061412e827900560d542f78353013a03bc6b28c2b179622ec64089ab117a18fc7a682ed26a61c9439587210e361e8c39892fd065a3e9c85d83790562047c2148f9481df02740038055030a09740778c2d0f9e2f32077c00700aa061412e809d01de09e42f78fc71eba3eb421487870f1e1c84396837906ee02d415582d50e0606a43e78361105a0b020d4cb75107e21047ed40ef99062fc45c386331e9a02be6cd8724813b00ac1aa809d000e01540c2825d05be083c0778353015e06a40e5cc49138e2fa40e486b31e9906a60459419018607241bc87310e5e1c847ac8f4d06c20bbc2738bbf1766059ca4a40c39226253c8469134815f2e446508bfb0c7e3d3439587a325b619d4339807f18e9027602a8007030a0b7c10780ef00560d4c12e808b013a02bc48a833109d627ca057cfc71eba3eb427785bd0f1e4f74396837903920714484409d815e02745fe8b931f2e0d72057cfc71eba3eb427784f50b7a1e1c9ee872117de3d345c240a381b21d4202ac055035200ac003805506aa02bc0518353104e030c2ba89b919262f6c6c18d57039218fc27385e7242201fc69c40c39ad626cc5ea8d791916353c61a864303920bb4908855d1f3d02be057802b000e015405183530186112c8d386570f1e1cb42b981cb06ee0de416486070b7a3d744dd81c91ab1072e8d386570f0e1c8463d8b8b17ea139c7a68dc718e206fe12e816727c9030e057802b06aa160441340af8056001c02a80a3234e0d4c1aa873b015e112c32b8ecf0f0a3d6406183311ed207246a840c398f232347e38f5d25b613bc2de93dd18dd02be015800700aa028c1a98355104e1bc42bd8b111ada4d2c4d740a38316175413186bf089641649638e211b59015600380a30a2a028c015835306aa209c06181bf00aa15d42fa407d839601f40e48a5080ab0154057846d26f106fe015835522ba030e06180a3234e00ac1aa882706a6195c3c2878f0e5a1604485873b06f203765f9930b1919030e0158355104e0d4c061802b06aa1472061c90b0e760cc447e40a3800e16a48b385d50f16098c1fb844b08aa4b1c05140af92162f546bc85e7191501f64ba81cb143101762d9844b228d01564858d4f17aa35e46458d0909ee179a022c37924221cc42de8721207a4c7a003c74b00560d5402e80c300a616fc0038d851afe2f946c48c450a5e3ffc31d8e250f361c849f38dc708b613348838d42800f00ac1aa805d015e0174061805300560d542df836f0bc60d4c0228055041e3c0413c82fd0452001c2b880530b7e26e45ed81ed0c7e484412e81c128862982003c0530b7e159c6b88d6b21d230d44d98bd5000e1e6c2978fff24221b7c39093e7038206fc6e3807d099a03740b7422986aa090a02ac05300a907b65ed8d7d0c7e1e7a061c05d008a00ac1aa835303da01541b280c280ab01544e18c9d17ca31142578d6109421cfc68d4055845201546c14229848608a4138857117b62b7417682d106ee409c398872f0e424c2c1af84cb1a7109c62b88c3c8453159c1148ad48487324c2b88c8a84530db43d141ed80560d5402e8353008a07b42bb85730942341a0f6c0af03da30ec5ec8747192107b62be89af179e30bc7c484a11a0507462e78796813b2ff41768b9280ff13bc2de93dc80bb0114257802b06aa01fc029836f013a017433f83651fe23d842858d1f1c3d0276250804480bb00ac1aa807f013a017410a8209062e21f4022405d80560d5403f8045013a1f5c015835500fe014c04e804506a6017411884af09420744764915c83a30ee4223405d80560d5403f809d008a01740f683210cda07446d883e90569074612a8d9507b6)) (q (ReplayFast.packedGroup 6 0x4ae2f98282822302740158111000e0bc4327814a8223041404e82730582041625980070056193c178809d046e0cfc88e9287286600546f784af1bce092c3ee407980f22d8a015c02b094600ac082834d000d0416003812b0056192c178939906aa041408b8111250e08bc7ee866308fa07aa095c02b000e192c1aa8fb30cd6197208fc3dd09d6139c521408d939613ac565404388e60fe427284df03364a9c20b402b80565164003402b826a04ac0ba802b0202001c08f8117011a08cc3a58349273203e4021408d800e19443a585b305e20d249cc833f06863f649ce808d00863dd46e8844505ae106208fc117020a129400386510e964e6428a85b305e20d243338165023e00740b6402b82ea045c082812b094a001c328813505e20d240f681d7005639bc1dd41758256001c32882f1069207b47d98def02ea127c82286670412072c247939d0a2104ae0c28135000e0d249cc81a9096604ac5fb82c08353001c0c28135273214544e084c2830b001c9cc81350a2a0d240c28105022e044413f820904d9061609a800705e20d249cc8def04120854188821703520ff47648ded121a06146c69302842f07b410b84b322b9085e00383491bde082410a8fb30cd64e6409a85b30a2a09fc261801b089e180c2eb81490bf5061611e85fa826b085c0038349022e04d41048319030a4c845fb8f8a830b07b41148184841f38ac33741858e96334209ac217026a001c1788349273206149908bf7088e08bc1078252830b085c0f68185045312bc8ae4185800e2284336811702220d249cc8184842f001c1a48def042e4cdc1654135800e16b409a82290cbe0bc48098105022e0e12114c0070b5a197c17883491bde09c4104821522ae432c29e413585b616b4003834927320444082811704520e1413f820902690b6e003834905960e9491441eb8cd23b1c96b81ea85973ecc33682dc84a30c3c12a424b8482092c03141c7812e018a015c02b08ce2fdc0888401020a47dc128417580560bc4808846d0cc237bc104821704e2071c1c9817484e300ac7b18def042a1944178827124d608cc09783711be9075e1f782ca82db00ac0eb878902d90b2e32f93690c5e08bc18842c791f635c2160c1ed22b903c60788a6685731c7471742b5875a37fa14cc64f046e204a0b6cbc5004d010e0b68105022e4cb432885b305e2075c012839f02ca47c402188a084973f6419f41d78ca20bc4013921f045e19ac15b833e82db48147d98def0cce071c8fb4165822e04140b6412b822237bc7d9866b240a4cb42d991f702560a6422881d702ca090412586c306790a662d98603203a449c700428d8bf2105a13fc229048509c610a82090cbe0bc4328915706860cfc2a0812f273a47da136c22f28b509466f78105022e0fbc1788a8f08ce1004223822f03ea09b41b8834484870fbc1284229a73a3f4409992c0841f4a846f38e1703e907b602d80068397432c92b41a997ee119c2008f8b0cda12942598ca2830b516c119847d1b9a212c12d416d8cce19b408f8545004e18bc23d92d6826b22843368def0222045c99682f10bd6111c11781f528b609b41d2884b04a5047e336839f0c1604d208ec43d27dd03be6e381bf1e99029631b857d0aee321204ec349000d015602985a90caa160407740078e960154003816d023a0274003805506de00ac1aa80a51af2047c015835506a6271c53581c1030a1acc1f5418580560d4c1aa89c714d62fa462480070f66360c321852b03820de4279873102ce05a49f38d4708b637b2052c02b00aa0dbc00380a5023f16cc33e8dc9014e113c127860c814b047c04e802b06aa04740038055014a27c40e0849f242635cc90840a5823e02740158355023a001c02a851306de06140d481cb14ca1f7c3f089cb014a296a0e5c1c106f213cc39981690e362d8c24f945119e506a650281c11ae6483a0c2c355030a06a44e593b506260c5417681cb037a444c2778fa71d821e6c3d1813d0e421cb495b8e98839718fc27985e72422132c27785bd27ba29120d4c2ed0c7e144c0e0837909e6179c9088f9f0e621ccc7d0816908521c8438d8f4d16c6140c3a986810aba373a0c2ca050382179c90784ef0b7a13a49ee8c20823f027408e80550a26001c015835306aa258449287b7129e1ed4176863f023e05f41b393b5137e367c82082610b9a172c392872126a61c6c39882cf065a399c1bc411f80560d4c1aa811d00aa001c08f894f0c7e35cc6cf411f922613a44cf87b31a7a4c8425783c8823b001c02a867d00a6197ca0a800700aa014c2d4865f1b92027401583530f6604744db811f030a434c2b98a62830b434c52e411f936a15cc4dd411d800e015402987b3234e16a432f8dc9013a00ac1a98355023e21340c2811d038215cc4f6411d80a616a490885810239061602985a9179e27ac0e092110af6047208fc00700aa3a4404e40c3859245ba04ec055000e05b402a8007013a197c2d48dc9018502760158355013a322c5508b9117f60bb402a8007193214b41308d732405030e04e802b06aa28645fd8ca117220d4c4ba805509d231d469e94a318d1027602a8007013a32340b680530f6615cc64a409d80a6197c00380550cfa4b94003805500a61ecc04e8b890ae62e2a04ec02b000e01541a980530cbe16a46e487b3013a030c8668f891b8e) (ReplayFast.packedGroup 6 0x452c8378dc324fe4c8c30040ff81fe14e47ea410f88ce16dc1d884c3234637fc10481d3021e0e1a07fccbb01fe412a1cdd2670a9d0e662998cbb25890e1e1fc8ec4870b14d48184373961e072449a436d8c96197433490032072198c299823721d60e0c80741858c96128c0108341043e4cbc897412d8c96128c0968021043e41f40c2430f8c9e0c3a1b2c7a305dd0d56327818b0d7e204a1a9c237067a49246fd434d85f24b421a4d22f0ce90d1608991cb08fd0d0e92491a4856b044c15a433f8cc208dc19f80e722860d0632586290c5a503219fc237223a0cf438f90588647119c18b8dd71bda18ac073870f06810c8632582370a7615bc2f0865f06e2520218fc3fb25e10c765b4857116bd0c6e55881fd164d054e327862b20be054c65b43198d7a2d9c20c43179bae40c478c91d10ea90c562339142862716f433b40e38b5a375c1fe80e28623011c10f41f387ee07ca187d11d01be4a1a185c25704b608cc184c2e51ee24942183c47120190b16039806f053d0a3e902875c84ff197ca1b4085810a0612139c66108ce4c847bd80ff28ed085e8b8839f07f60a3c20c402180420bdc1179286816f02dc2a3827f089609ca085c10b042d09fe13f80b700aa014c16f83af1cc6166c303427f816e09fc22582c485f716b41fd839884ff02dc02980550a8e0bec33e8e6f0ae60a4496389c90b7a175c6dd84ef1f72295456f911b04fd0bee00380b700a619542a385810ae64b1c1f084b7094202941ac82fb0316388435f83e304ad0bee285836f102a3ca2179cfbd0e42046a16ec087213509ae135944285b709a41d740b7816e0b162a382738b020f82100c6bd0825047610f81e50ec902de25780b681c704742cf40b7816e195402a82f300a502de2a380530b020f8416e80530a8e195402a85ad000e09cc29d82c506b216041f0857d09420e9407182db0cae08043c38fbd05f607dc00380b7167e2d2c8aa8b6a85f70f8c12d42f587f6009a179c5ad0cbe19fc7b342e3840e084459b875c816f02dc17f42db889a0202162c5810a8e12dc1f0418980c6031c04041778c3619ba0b4d00515a1046e07d93fb261d01560038054814b12bc16e4055831201540b486390b02151c1f0857d00a6046c052853b05b60b140bb82e309d23512171c5730e8d05de2be8176858b14ec1718f0b058a12dc4e242e3a15a12dc4af42db97f2327c2748c7320623c642de825d216902960c481690ae615f42a380a51b021d1c61d418982d216042a383e100a6112c16d85d50a76062c0a58607206209741648189270d0b6e2c0854707c2014c08d81690ae60b6c17a84af05c60bcc69d91491ab10bce2b984e9226e348a171cc1d09ce309a16dc57309d20bd463841698b02151c1f085730afa05a4179411b80aa05a417486390b02151c1f0857d00a6046c21d8a69140614ec1628a430942527451b42c581de0b14818411b8ae615f42c2844b05ea12bc16d85d503160ef4303825d059228349a98a070236409a16dca63148228045098e33149505a62c0854707c215cc2be816905b62e3c5f38b7b1e1625342558bb123fa12f45e442db8b02151c1f0805302be0ff425782da82d3014c4f989ef13da175429d814b206227a48aa89e680ab15f42c085730a8e0f8417982e300a605a46f980530b02151c1f081690ae6112c02a82fb060e17540c583bd0c0e097405682c926a6409c582430789d22cf217dd1d5161901562c0854707c215cc0298055029616f49e98b6082d315f41fe82f5246205a45b588c7058b1cac2de82c485eb0ff40af42f380a62bdc57a85d50a76052c818915885c7014c4ec89d7077a052c4ee89cf23fa274a0b4cb0101de05a46e342278cbe061c3c8808387fa089c2d6846d0a0e375c171841701061fcc3c190da85c716b42fc90db01f101fe85d807f1f4d0a56737844f0cfa16b41fe8bb5082e020c14a87830c110b6e74e84eb05b50b761fe85ad09420e941fa8dbc85b7139c4f3423d89ee28b20f6c67d04fa07b48b385d50a7608f495140b785d602da16bc76b0659027604e818a85971e1c3c78fbd0e421cb475f42c58f4642ea160c2370a8909fe0038b6084fb16a474642738ae615f49bb8acf22362b6a138c655117e160463e41a98cbe06a2104c4a5041109b646d91d284a7001c17d42398c8a08e207ad0b101e908a60278b78842f3de413e4215800e1d82104c4b920d907d67f49326814710a405141ed88a627220f5d2b10c15075e3308bf708ce49e20d4d383119e370c0d441d39bfe03fc26141cb8c52356c23f41a9876e0e8c7834185802a044ca3540c5818a0a8a0b4c169167d05d6156874c82db0ff481893ef0b3210c470041658cfa4d7a0a7d06f00a5052e2d4878c822f197ca1c41118c164bc2082c3870209043631781f51ea504160f38b8c813b09743e740978c02014a015c6412701001e04e84a3000e0d24178802b046e025c04e864d067e4e7401582f10c9a0d2411b833f223a374409781172911025e015809d0c9a001c1788349046e0cfc6e893ab273207b44598fb31bde19b4104821514ae43c404b87e30ffa216447781d31cd10276015809d06aa3c6c323866b000e0bc411b911d1f66037c0a79286813b00ac04e81050222001c178864f046e0cfc9ce8371058a052c08687371a91052e178911d026b04cc07384752285))) (q (q (ReplayFast.packedGroup 6 0x1844901443ba8424ffc1d744398c7e52a2077c63f0ce61e6c39080ee886b07dc0a743f383ee0e861688770863f102c272430f861e25ca188c311202909ae73183f309bd083621a843902060c7c29a9093270608341358026863f0e8418f4439886a4e0c70d443581160da42dc92bd042609da208c411187910ce21980f301f61c2c7de870d0e62512c3ba443381160da443481ad037a4f6a208cd830822324c17e8439059210ec6d992450e2a3ef412e8731086a355c21983af15ba0b442fd8d7e887710e417e8c93087610fc56e922d05a235ac96c8d7e887f27dc21c443b85fa10ca21cc2fd19260ddc34f87311f7a1c8407d877501e609740fb8433288648b49c88d6a886b324c3d182ef1a223e9425289b88867324c5af8a611e160d0c4dc87a3094a0d2425987ae8863022c21887311f7a1c8407d90b9261d10c61bc8377037a0b24647942102ce4362208c00716bd101e5a58571168910062da942487ff2c345a582d114e10fee18e8b5687eb014c2df43e1898a142a1e0c1f727d5034e1e08ce500b60f84029906f03ee2e8431c86570f0e3ef488180d2876b0ed446791b087d73e6c07d43c1878212e44c043e98c7e0cac9258fa687bb0ba444e43db8a66191c79643c18962331c6738c57073307241c6c30b06b3128c006430ba1da0bba069c00716450036069800d18950b3613086e301f500360068cb082a7377488084050c0100365ff800d0f8a054c65382eb059a38d433981f70f361e8c390872d06860d741bb8a1d04ba0b2413d8aa50b725092166c153194e003465485bd0b8617246568cab0a6a4c7c12e924503ee01ea0a9c00d195232c43e28bff189615cc6578571195a19e40a981fd24f638d434f8cab0b7a0556164830a82a700346548571195a2a940068ca919622ffc6258573195e44542da93cb172a16f47ce90bb03ee1e6c3d187210e5a0d0c26b836914390036625839906b205540a98877001a2e54003838c801b055465683591962329c0a985bd0ab621d4439800d01a7001c58c400da1761e8c396879d0e361e6c7de8f9d05d23e64940837706f207e40ff8f87024a06cc97680d3059a1b04006868287330d640aa8cad194e15f4657415582a617540aa839905be054c2ee83990bf632942758a1d06d2022c46283bb887e0eba1ccc3591962329c0a985bd154a001c58c81fd07323e745ca4399800e0d640a9887700b632bc88a838d86a2442c1c684b900650d661cc8cdb154a410c6568c4b172a14cc6f582d1000e2c640fb877082a7054c1ac83a319590d661ac8caf077615f465343bba30e001c58c8b9505d20eec3c38fbd05fe0efe0fb919a87770d646578fad19610e8e35e916686b3054c8358ca70c8e14ec0038b190ade312c35e82371b22459c5ca85af195a44b4552415382a605560298cae82a732ac0038b190ab621dc65883a3194e14b41ac8cad0b82054c0fb81ff02aa2e54174863f238e04243cf879b1b9e3ef43b3877b0dca3e64912838101ae413a0aac6471fba0d4411b8fd30cf600cc12b856f02aa4c120a9ccb10c8e001c58c88771f3a2e547ee8351046e3f4c335867b1dfa00cc2b78737194a054c5f143598746329c0038b1927962a940fe8358874732c43238cab000e2c642998cdb230e15bc5528b9504420ba47c381090e3232b47de910303ee07f40548ca686b32a94655927b17fd042631f810906550d4e57681fd14f1071e00981c686871cb438a872b1d7d08765928c590d3e302a106c21d041a009a1a0ccaf199233a462c833f89ee2c82191ca3914d62c8450c428b85161812190ccc103923142188c13b268636940e18c7a861f285c0e18d6718fd0b966448a59038a3532137c93908fd07961cf83c122d105a602d80b6802b0794949800704de0a2c2ec869d25b20b94997907d002a05a49de430b8b521812172c1e5000e087a147c1fd0f250916a2b83c4848307f41758dda8467001c1ac41858892451a0c0c92504c2258209fc187054617fc9db412d819206ba066cfbf215d02ae74b8e47027e3ab201fc3cb0792026c24e40338066130c3259115007e0c841a9833f01560c3c315905922fe0efc9a740ab9fba19a41a0847f28ba061414780231bce096491183f107ce026c8d5403f8066130c1e580a106e20d0a019c033222a130a019c033046e130c3258233045e19741ee85bb0986192c01f8113020611f40138d4b20120e8a01fc08b0cd606b4902803f247a0eea02cd3f7079100fe261864b0646119c1ed94768067130c325865d0cd203341f88033007e4cf49564033819a0fc4261864b0cba19a4019803f8f12405a019c0cd07e2130c325865d0cd208bc019926d0836016428f4033846e130c9fb80cd07e20904122864b0cba19a4119822f007e0f9c23b802724ce105c05583db0c5e16142ce81d507760604019890b268615c42ba8a26819b130c325865d0cd208cc11783dd025a0c4423e825b05ca0334040412d8c961974335812d06150f769fb8237079100ce7718ed51dbe39c4153803287b70be47c943bb86e244621d6d371124908f6362823d13fd0ab619d8de7053d07860f082ad0d250e8e1b4808b25e2010c0d5923d0c1508f627a823c869b19441a6430785f20c1a1c6c64b0cf619721c3c8dd12ee0f241c684de841319ec7ee416d8b6e14d40b6410f89ce043c65e41d38b62) (ReplayFast.packedGroup 6 0x2bc4586847305ce41bc29a8b4f0b521dfc2cf80150b7a0ffc1ab82bb241d0ffe2918b4d08e62d3c88a8af10b520b9c29a859f0b7a42ec3ce873d099e054c5a38faf0c922cac7da8dbd16710b9e0a98b4705ce2c6c2ba8b4485cf148c5a684a90a462d34260849d222a2bc45958b4f05ce2ce4a5090d104710b9e2918b4d169e44542608b2b15e21274a51823882a711cc2918b4d02a60b9c195c6470cf2205c2d490f685cf2c345a7815308e614ec2918b4d26562bc431f86470ade08841ff902706ee1ccc38d832b20620b9c85280ac82a7054c5a284730baa2d2c11fc1e30afe2c6a0f1c523096a2d320a9c4730a462d340f18b4b0baa054a0f1c4730a462d348378b0d169e14ec538880f05a208fc1b68af10c7e11d429d864703c64c7a11fc647047e0d442b78af10b7a447a105c64704161552239c47316961a8c2a48af1161a0ffc8f58b4e8a93148c5a684b50a462d342a484b91fba198c1a8880f09b515262918b4d101e15242ab8af10ac30d441b64557969e1a8c2398b4b07fe47ac5864549968e11cc5a58523169a15e425a8b1a88e71a8c2398b470472148c5a686470cf229c488a91c915e2127423884a3165511ce11c86a30a462d34538911515e211cc5a745238a462d1c28285731689148e8bc816916891146a4c86a28757016c5a6430988ce37fc80293c9033637b20c8c66b0611063e1d581fd05a20a240c781910609063e7de8731031e414a1d5c1fd0dfa0cdc7c88735149e0c12066c523019908e61df823908a2504c61283ab0a91114611c8053096a30aa1dfc05b18560eae25a8239847230ac1d58c0108a22dd41df857b184d0efe00383bf15f9114611c805b185508e61d59179047211446144239875619e42d884a31bb22d4c11c43ab984a0eac615858118010eae25c8c25000e2bf41d5884306a23f7433184db894600ca1d5c4b909b508e611c8c250756309a11cc4a3047212e44ab4549816e30aa26dc4a32486255c5ba8c110242136c5f88b75185a42b494089fd0d321c6c3d187330a9242ec1bb85f3185115265ba8c2d06de1d3c6e081fd27262a2a26dc135185a528460c4451896a30042bc8c26847344545ba800715fa08e43858f7d1a3227f211ccc1116ea1c5c3a08238875715d425a8c008433065c659418183ee07f49e38d3082c312dc25a83ab08a212dc1d584b5000e12740b08961086625d20b0c4b7075612d425789ab235212bc25b84b5075612840b080070f7208644d9849d075a119c30a879d132626ac17789c682c3136c1d584b7096a1ee41d281611366072c7054161896e12d425084af09b60e940038549075626ac4c991a91356153c4df852d1386271c0b0863d1222401c3cd83ed0ece4bc40c093c08aa7139c4d54549875612dc25a84a1132612bc4d584f7138d136e1d584b7096a11462578178875712dc1d58451012e05a44d8445180a6025c02d84b708a2062c0b4825d12921f3c4ac4451812e016c26d84a1096a12dc31a845102d2195c7ad8548843316c410c454985de26d226dc3ab095e12dc4d4805309b605a44d144db8a6a4c221d5c053096e12bc1d594130afa268a255c00709390eae25b80530afa025c05290de812f0eac04b449d893a24ec255892f09b624dc8bc857f1269136e255892f093a15e449d44ab893a24ec25a85491279127626d849d096a346449789350aa612aa24ec93d093a141449a44db91fe136c70144ab879e136c9a085b30ac2155c3518d19126a12ac4628ff50c4a142c86786af1b7e0fc482e4561927a4b6424e89348aaf197c1e7939304c6346449a892f0aea24da26dc5ed126a127426d4553893a128c49e43db99760f6a2a7d00508ce37fc25d8dec893b014c2be85731276127449b45498b0615dc2be892f126e45ec49a453d89d228a229cc0071649148694a85528a3f1a8c2e48b6c8a3b001c1b5451b8c764092191d32906450a2e2d4828b263d14466508d65038a29aa279c61d1fa9132626484f28a0b0ec404b44f39bfa2d2c24f84b312762ccc4ec93f91629132602d8d19016e2d5225dc04101c2066c08c44ab8b0a12ac2de84bb00a624f225dc93f05221a7449982c9125a0cfc251893089571614029893d095624cc264893e895712ac25d892e895715fc49d84ab222a24a226dc4b112791326333866b09d623fc97089171256098421f44ab927e129c49886450bf60b2414885bd204a24b224ec2991252062c12e87cf1255123e27d8c6e835b0da404581ad2885122e00e8073002601d410f85af0b490fee9bb83fa88f70b2423ac5bd204911ce29785c9119511c65b18f73208111ae8828fbd0e6218fc174870b0d161c5c90d8f9d0ee21d3c8ee8f8706f20ac416781bb090610a428b91c08807131420144558cf23f9a229c007023105760ae92e888a326344568992830b022c2dd8184826307dc83740ef87fa16b407785bd27ba168c277825d1f4e1c8c7a64095812a04c2061c77101863e72226c6430b8640921dfc3bf04cd0a0e13085c106ba480c395860f0f461f52135c2831eee1bf2134c08b200a111c1fe86610b7640c4a0885a30c5218ac30e82691bda09ac4519120835b06b412e8da0889711cc92e802688930bac31d85c90a5e38943cd87210ef64c3c22d9106888f05cc23a8dec888b1704a1083af03ee09749e0879f1e9e1da221fc52d0f3e)) (q (ReplayFast.packedGroup 6 0x3e4421a9102836344544a3412786a2001c25184b50065042604984a7123e249c31e85fb05220b242de9025123503d6084897f01ea302401c40f592ca001c093816913062614084897f01ea034c3d587a9093a06c448e832b12fa14ac23581d08363049c4c28279036225420e8d115128506c624e810912fe03d406987ab0f520bac34f8db3248a1a6c942870b04ba0a9c0d880b51eb2062c4be81d11c49049e0b48983130a03d406981090f52001c24e81fd03f224749e5911512a216f44a182eb0c7e48440939025016a1d6492640f581ea260c199857d00710cce07a8505130503d64b280f5000e12741998039068215c44be43418ab62594003849d01ea26141998039225a24741a0863f05d204243d489510be63e74093924d11320fa21a0c10912fe16bc31f844d204a0ddc4be85bd0e6214ec2d08721207a2542199c10912fe422448e83f320dd03d64b280f5123a0b44003849d12a224744b2869f03fa06a207ac943000e1274084897f0cbe1eb407a83510666061c258803286670d44084897f0b5e197c3d690bf09b504260848984841714cc1054109800e12744b283410a8e1eac3d481a905d20ccc06985c1238e47ac0848f9d0f360b440ee81f71f7a24749b38f990a5200d4008433386da0d042a38007093a06a44b283330cf216c41c085bd0b921814826897c870316c431f82e91f3a42ec81281f70f3a0b249ae871b27d209421b6c3410a8e001c24e81a912ca0ccc1b680d308aa3ebc4be861d0b9239dc03d436d85d217048f5810907823e721a0c98506660db41998341120613ac25889788683001c24e8985007225941c680d30b820d0481282c9088900462e091c705d218fc3cd87a31f7a1d9c3bd872d1f32162c1c080d706f20634008438d871a07dc4c28965000e12741a080390666445416f93cb128616f431f90bb0f3e1e6c3d1825d1f7a1cb42008f9906f20634481438d86822614003849d06660e340699115279639ec4a1438d930a001c24e83330b82254471a836d8c7a0d621a0c039000e127448e81fd24f62542199c58500a6260a195c5d506550c8631c8df0810b0da404242178b76085a07fc8b101fd0b9e2648b688497177c55b4043804a010a01ec03d04950b862dd90dc84eb32e453342538ada094a022c63f008900c62d4803082471914091423f9dda185c8ff421d8df64c7c12e8f4883a710d43b841a9807203d4053410f98b20b4455740f5821e3f743348fdf0c96376407a8535270641bc3008521073503d61a884b903523f74334914b1fbe08240e9940309460034069827501ea08e45f58a89180e254448882d1277e0b8207ac4a30c96034c10e80f5154e2a541cc891c843b33144bf839918a903d62e082611e1a03d42f141a986a2074c4478c0d06da0ec47ea904b25de180429480f31562338c66b82cc821f043c02d81d319d2302c0d48d19145106a606981a901f61c2c7ac9179207e10420d4c0f7293d043e10e8cc9289e06a410e8ce1181633a4664810f01e603ec388870b09ce1bac7ac8cbd22f2119c76b8410821f08744468cc9041a40d4087421d80a606a602d81d305fa034c62c9403155e0b4410e834103ee06a20e9c5ed222a4b6411f906f0426074c006805b04cb33246748a2918b20714185423f8bda445496c805328e9078e2d8914b04263d0466f8a1f05be09dc9ab8a82814f00e405380d31a3217b4a3d40a78072346405385ef174645e456940a7896251ea01cc2e719aa31440f1911517360dbc31f823f04ca19e42d98039089e029a132c1e3222a2e6c1328cc0814f375423d860c807316cc33c81771c0a3ebc8e480a7000a093c01c83ff03110b9e669805b104d0aee5b1800c83c7078c6284265800e2c741748cd50946003477682ba83c7078c6018b9b104e0994660832105ce0032190ccc119aa12944bd832107190b9e39f82bb897225ea132c4b1104d08fe51184eb096233020f1c1e3000e08fa0f1c05b03c508fe6608b1d19aa034c4408c0305d613ac51184e7196a119c21990cf15520b44141833f199e00342238c9b0671078e1048cd283c31c84879415380b60152030c1b9169601845a3815319b608fc5a241b980c22d1c0dc81e10756193c8b385d50a76197c40b86791d121974199848c83c301845a381b90baa054c66d8b45016e4f2c5a641b9837207840a981e3011616d4251831883c7054c5a78b0d094612e459582bb0c7a50f490840a98c8e19e432e83db0151078625a81b980a62d32030c06100b62d340a991151696101c2bc9189163501865a78af1161a054c11c81e321761e6c3908f4d04ba01845a685770ae62d2c66f8b4480c32bc485d879b0e423d3412e90d10ab6054c0f0835703724af466f8213169612242bc80611635078685d879d0e361e6c3908dc702ce190c0a9849d1eda484459581bd0576061c64741b9968a15d42608b1a824f42ec3cd87211b8e06e47a6879d0e36409497e9211065a02d413280d903c21bcc37a84ff09fa383c363816f0382049a0f1c23921a22c345788b4f0c86054c405880d0b86173c2e8855d07d209e497e8f9f0e3606d43998f9506ed054e0f180151696054c5a3857916350056586847305ce14d42918b4d169e16a433c911515e2005423a82c920a23ebc3248b2b26fe12e449944758c0216a41ffc4050c1900562918b4d222a) (q (ReplayFast.packedGroup 6 0x9fc33f92d9104e3c8c1ea8e4c80df08cc0298f231c9a01bc1e98f27085a125c24893ed20ae4bc2037c0f518b233245d183dd1649012e0ab8063017606aa023c47d0cc2197c161402f8946127c023802f0206061c7db867f1ec1011e16f802f022a16d40cd81870546044c0818071003a009c14f8017008e198c232804b07de4ac43178ad1092607d2025c4a50cf208cc33181f71b2e044c0818071004e04540b3805304ba4ac49ab91ef00de3caa023cfb71ecd00f63588063017606ba01bc2b9015500be01784a5093e061c2dd808b10d204b492f884f075d00be251849f030e09fc2d784a50942020c0458869201237e420b90a511b100763d082a28033007400d8434802f12840178019002e500c2518047009219442328037007a092402581050cca198c82e8cd108164992025c037002e01242519403003200bc124804b0cca198c668843b0c09012e0178651008e005c01e81871e2e0444171403d806e006400b94030946011c024865108ca00f408286650cc60924668860d0c0a1014931403d806e00bc2528017008e19440c38465093e11fc95f925f03420b8c12492f10776182a01bc02f0032129400b9403008e01243288465004a404c0f3810507264bc2017c019094a005ca0184a3008e01243288465005e404c0828007279a11fa017c651093e0754012824d084a016c03e4025807a107200cc017042208dc23280470032194400b81e7202600dc0978551009601cc23e83c30ca2011c0978347069a129424f81d5002e119412481871ec2079c2518049064a19fc01282bd01c203442dd855b04f200bc24880e4805f17bc24090190a1a104c2fc802f036e3b0c753402f805e392471d8e451c7a03a471f402f80ea3b6476e8edb1e0600ba03ac07504561ba43408f7f0e0e04a475480b105a901d615482b11dc901ce02380190ca211940c38f61006e08dc09783470946127c23f867f0b760ab41b8840f2591012e09785bb094a011c08181cf05c100de00c81870b76011ca448da3058a17fc24f8f64804b014c03e4019802e01243308f85008e194424c8551074d005e25284a10b76119400b847f030e012456b818700320fc4205802502f619ba012c49f0946033a00cc4650032127c0248457004a19441cb402588ae188c33086ef246e3e1416984168033005c232834b2806128c02481870095005e2dd8019002e01240c3804104ed0066a018047009219442328025202600dc00c81ef0581006600c8651008e0d1c0129013006e061c24f940309460124232866f0cfe01cc7138de7053501ce21b8544806f009402386510c1611f400392f126c5009600c8187018a11f40248325090217dc3558421006e013c039802506fa09dc6e98fcf083e406c06c86c10d0607740ef86850dde1a3a039c0730cc24db47c2800515c205ec35240738842107433083250902156c7c28005066a36ac342817b083e077435282a901d5006600c849500e601d2025c04b19a101d624f808b030e0a8c7f980c9035501ce089812f2806011c024865108ca198446d8a5f09be418c1c986ed1c4e115a00cc0491bbe00640978452809716d416f80c51545011e02482f105ee0be402585bb25ae011c2529045004e04641c592f080df1044102909d0a3d012e02582f705f201cc03788de80e7127c17b804b05e201240c384a108fa0a5c2dd9035240a499c7b28e830589012e17b8049008f061c23285bb01120d2c02382768093001c025862b05ee0be408b80490b5e01d42d28073004e12949b1839f25e101d603a82f48093045c2d7865f0092011c020849f0942106420d83f7027d045e232834b00960bdc17c81870b5e045c1508ed0818b0fc40628062822f012c3158007022e4e0c245411780960bdc17c8217004d012e08b84a309421294213849f0cbe404c2a085350a86001c2d7818708ca11fc13f804b01060b845628307004e206c87342e188ca11fc24f8187011649044348ed1201203241708416822f128c2528427093e16bc328818708ca0a842228117060e09fc0418ac510d20324a104083810619fa222c42708ca0d2a213c65f2026001c21384a5093e11f42a085430b5e061c21a80470082115c2ce8d8a886b009c8cc8118884f040c23e849f09460c248a840cf85be19fa03ec07d019d101e0c38f6082e305c407a4401824203d205ec3c90796009405e43ff800e2cba1f9d3f707890f6e2b8857501a50eae25881d4873703ec11c4399800e018218fc467063e37fa1c6c57d08210e0633c85b521dd0db66d98238868342ac6a942198432065ca3643338962052a153c36904fd0a2e4b1814b054e256425a80f50666256c2bc895f000e127488a89410516257417484a312a617b411c852f0d5225542d88dd922964b0c3d384f722560fb4275844b12010cce153917912b10a9e0a582a712be15fc25a80f4854f001c24e814b0946254c1a080f50aea0a9c4ad91150c8e12c44a082390c8a0ccc275890112820ba44ae852d12c647742738e8f03ee07f44aa845b123219842134341896a052a199c4f712c50a9e1e785750746256a145d06f03ee052c33c828b1cf6258a0a5c9610296257c029857d0b062564a0980f482970a9c4a9896312c2014c19989590ae616044ad80f5029647f411c42a7854e2564199c50512c10a9e4b085730b02256c1de80f483a3) (ReplayFast.packedGroup 6 0x59c12e93e5137d01ae4928007093a0bac14182d1137e1a7c0fb906f075901a60248925000e127448983430f4601a44e1818f207e26cc8bc841080d3244c0248007093a0bac03483ad275101a6003849d12260d0c3d187b90bda16c496189ab00fa452c6ec82ef1d264c74a288027132603cc0b38307129d0126003849d0866012416f891309d617ec4d54049800e12744e1804912260d0c3d1903f0822336c0bc8067895e05c2024c00708661272001c00300b6019c024878700063eb4419406780921e1c7aa800280930124390806900d6001c1b0880080931c8437d808300ce01ac17e907900921fa4838806f0a6a01ec6f5404985fa1c84041808903ee0124837806e80931c8483c800300920e942c088368093000c05b80830e4241e4024883b0d7201a40368309107a135442d40898e4241e40018fbd2206016c411408380a6000a03dc7e90df6019c035828680df41ec408406584d20ff414640038006020c03284eb011d000e001807b010602ac27587ec8007019425c80ab0106022400184eb0f61000e0558007000602a403780608153020c0e080ab00ca01a403380f703261b547c88f7d09d622dc88a882e811302ac041806700d60a1419b873509d6520c3d84083800602c400187c300f61eec032806700d6020c33c87db050a1be438680be8107000c17e807b01b2020c1b5866e80f701ec0018089115213a43f24089811201ec05480ab09d2225a054c00301121f3405d86ff015102ee032867b00f6000c3e480d900d201b426a84070f8d02a639480be811301ec00184eb09ce1f2203dc00300f61f9403d806509d612c4460407b8006022403d808909d602a2058c0070f7902a60018089017e1cac3d182ef0f8e019439087311f4a12b43d2408980ca0224047c4b110c902260328089096208e2044c08f00ca000c04480a901561f3478580b0815712c403240a980d201ac1b0872b0f4640fc380808f0b5e019400180d9073219ec25392e3100e18f42e39080811316bc032800301b2022405480ab052a001c0dc40aba5c62062054c065015212c445b40a9800602a414a87cc81533c2c03280b104f202ec032408f84f2019404780ab0152214443588e909d622d46b486a31e1602ee25c81088153023c05580a90176034427580ce81a301a4035836110a5033e034806b06c220046b48238817702a404780ab20f2214c2758093047102a604780ab00ca01b403587270dd636742c9870101a2033c05d88530152211a068c21b119a13ac6b488ae819f000c40c806f102217b403040bb80ca02ec27584b1115d02ee034806b0b7240e40fb909c8157000c034806d00d61f043ec87db017e16d439386eb1b3a164c3e887012072086c0fb909d0f79023e001806d00d6023c27587d9015602fa047c08f017502fe001806900d60d843e0408f80da01ac2c7876d0e56000c03480bf06c2023c3e040bf80ca000c06c883510ca41e42378802811f01b4035858f0eda1cac36b806500060364034806706c208e423784bf10020ccc0e0808e8177019425888b4811f03dc0c940898cf219ec45b407b89d61f0a032c00300da01ac3f0806511e613ac45e849f11f2225431e807b212e23b203dc07b00061f8427588bd11f2127c44a863d08ce01a40358dd710ae13bc92d407b800603443f0406580061f8404485ed11a601944768d9d0eda1cac067406580064ed4003836b00ca0a544524065800613a43f040038006215c001886d000e207403287fb00d201ac83c80bb213a1c8407981f70e624442032c00310da01a4036806700d6001c40e885720f2427439381f703fa0cdc37588d3050a23cc837807b1c1a23b2001c4b1000603a41a8806d00d63c2419d8f24800703a4032806900da019c035856506de041400187e91d9a3c4473f819f118a214c1688f1f056602fa001c06501d204141b7856500d201b4033806b00061ffc4198dc71d9a39fc393819f066e1bac14288f70cf23f8c70488d71b3a23c2001c06501d204141b7856500d201b4033806b06c21c9c3958ecd1e2239fc19b87a30336065c7508ef300063e9c79d867501ca1364318863b050a524c380832b1061000e034806b06c21cac3d184ef000620bc27382ef1056363c414400380d201ac1b087250e3605f431f82ed011e000c28b82d6820b01a441a887110ca20946e3872b0f46139c7d382ef10c213bc6c7885e81cb01a403580e50fd103a625184b50d790196032808b0b76105c97880a189460f62032c10500ca02841b88115022e0fdc074406582520194a3983ae822b04546f383ae822b022c08a41298252192432389768253041419d81171bf21374074865f134d045e045806900ce39b208ac06700d639d2088c4a306290416330939301160da4032820d0b76128c25a938508ce0c5425c90cf02e6009c00e82c9025a03cc08a81050222214c423857f106d044605d806110060cfc403410590b602ec41040eb8e560d92074d0c515a103963f3863f24b503666d78fce81a313a445240cf800e215c83c881c8177378c83c40b189721ec2055ce8b0b1d02a625a84a30151022627588bc810716dc2d68da880eb02840f940738b661ada037c4eb0f79012e1cd8060808f06a4592402f830e00bca1f801706de11f424f8187094212940178465068a012c023811501e6128c00b823300de))))) (q (q (q (ReplayFast.packedGroup 6 0x485458341f1896201820f7c047041234646da41cf802a011c003911515da073c1758b6e839f011c88a800704f205fc01c835315da0bfc3858f59094612c400682ef1731005600a81cf0072001c192863b008e12e4583910505d21c2c7ac87170946003491a84b1065e313c2ae9124802b073c01c800704f2011c2b880d3097203d40f790bb241e1e6c3ce81c91f7a1c6c8828015094e0aec57d41ef800e011c0e780390ae2034c33c863b000616f42ae860505920ddc39887331f7a1c6c88292fd15f5073e31d804702fe034c2e19215008e05fc06981cf0d321e8c81f41cf808e06b40df80f506b20ba47b641bf8972011a0d6c007160d000e2dd81ad0072000c0038b0715f629b459381bf01a60b441bb87310b5a1d9c22841ad8cda011c332918301a616ac0018669000e2c1c57d8a6d0d46098416893531fba2bb2001c1ad0b76000c5588c5b03de2e940df912d01a506fe3368665118a011a001c6690006073c0df8b80839f000c2d980d30b5a31542e0852d0b762a54174863f220a1c4438586eb1eb21a2c2c591bf08b613341f684ef09be3132001c665008e19b400188c501a5000e2dd81cf0fd616b4556852d0b8207bc53c82e9000507be33481be83bb40fc1a187a2839f19a40fe82d107421a7c5b781bf9fba011a0dbc3510065000e8e38f9d036e1e6c3d181ff03f23ef439687f7000506de8e3924b250106b62db8038834312c4665410f8d7a2d9429d8970808f043c01c8047016e016c023418785b20b6a087c505008f14e46058ce905d60684514804718b2034c2198aaf021e0a0c1bb869f19c21cbc0fb81fd0b5a3d6401c903f030d0686a3f8c0b18b23c2c2598048833f00bc00640479816001c5928047155e067c65e8c59086614f2023c007164a302c0cf8cbd18b2011c01c8ce903fa1a6c34f8db305921c2c27384cb1eb2332433b867d0b7a01ca023c1a1064a001c2a380468343067c65e88270bda4b3a0cfc539033e2abc0d0803903fa302c93d92450d3606fc67041a1a5b228a417e819f0cc213ac664867d291d067e0038b251816067c00681a1012609920d0c369086231620cfc19f002e209a0cfc1e318b20a54605819f001a001c13284331649067e69e8226832f0b7410f41758f9e4adc0ba92fc832730d40fe8b02831f13ac0304187a07210420bfc5b102fe061c12493a0830f19e4279865c82ff16c433c860d07be32ec8bc927c813f027c287412986da018203fc07f1a060a4c03f8d030426030a03fc07f0252016c208412980fe445425a8d0f0afe003203fcd13175a318c0038b2f018601fc67c80b7082230542198a33215a12fc4c640b3a1763e9c21482e90e5a1c5434c837706f2440c7c380b5036a04a203fcbad016e10440038b2f018605fc03f8fa725b6343405991c71a1e13ac9c98a3282ff318c061879b0f463ef439694651a3901fe03f92db19dd030e1ff817f1a062ae40fe8c630186343c168869f1829030e689817f1a06061c0038b2f157207f488a8bad018634342968c63220a3ef4398870b1eb2477490d83790a2e063a061c67918c616a40618d12830f05fc0c98d0282ff065c0cf898d157212c40bf8007165e318c2f6911519f2061c5d6419f8972065e2828410832705a4208418f9122344c7d38379217610a41bb80b5036a0aac0a5418785d2061c17f8301220a07dc07993911a05061e0e4869482ff343c67c84b5001a13ac2bf8a331a32340a0bdd2b7220505e60308d5d159605c61358238804b189c0128de0802316dc95d4003800600420b5c0030db1055e00191388297000c8e0413f800608a2097c00311cd04ae00191c28253000c81141178006415208ac003054904260018708820b000c34140ff80061ad2075c003084503a6001868c81cb000c34340e380061e5a06cc017098503462478c8c819f45e42f680ff0a2a130a05fc0eb0ee902ee7f38669207102c654c91cf157d02ae05581c3038231b2055c969038a265a054c5a91f99023e0548d47011e12d465f40a9811e32fc0b480971a65023e0548d470972023a054c0071686160c02d80530af616046a28bc10b5234ec69990fd04cd023e63b808f1a8e001c5a180ab13fe02a40fb826700b62f02054c0a90b0234ca055c08f1a8e26849cd86570f1e1cb40558b5b148d02ae0478d47000e4e6c32b87871f7a2d0c0558d33015207dc6d98c228157023c9ad40a9876a2a4c6f5408f98ee12c42518cf5134202a46a291151782023c69540a9894602a47ee84b11156198c09385610af234ea054c4b11a5631dc4d08cf51782023e39f8c228113185c24340838c7e420a024c04912e901ee09582cc80db16b432f83fd014a153c22384671d2a0e7c87380e3062e522422581f11e3101ae2da902f1cc605fc3014049809201b41b48007093a019e218828a8093019c4e18049133e01ac4d985ed0aa501ae4928007093a07f403589bf00df49ec145406780de17bc024899f09ce019c4d5406f8092267c2748d19122501ae145806f1386271c003849d00da10cc035406f9812271c024899f21fe000c1458007093a0bac024899f0f6a05f42198925075a1a6c6d99245250a1a7c265816b0e16097412f80b509ce3d640c586d90cee173c208406da27e012602489c680d303cc0d640498296001c24e8049124a01a403589c325b20eb434d924524f6) (ReplayFast.packedGroup 6 0x3fe05580d301ee16043c0804518de17b42c18c7281a7001c0558b0b008a144c02a8b41274636dc32b40ab8156015452280450b02160c0298a3f148607b483740ab80aa29142bd8a4080ab12c4022c00722b20154022911501fe015404780ab147a279c48382e91dda0452055c0d301fe02ac047938700aa42b42f384a3130d03fe25c805581fe34a402980ff1a52302402a40ffa71a001c4e880ff03ee45749eb808e81ff45740a7805580b6029402a8bb8808b047c9c3804509d627ec08d8a4501fe0dbc4f384a3145a08f4285873f1e520d5c48340ff808a13ac08d8a45011e048c516823d0a160c2c0e480ff120e1304794800320023f64220902a82470114275811b0946291208dc04527c2023a022c00718da018451e82390246001c0308239147a01146908c6d00aa34a4785811a808b001c030823918da28f46938045176e048e785805b132e12e46944045811e0d0c0ee87a31a46471c85d85331a4a16f4703804504ba06341f5411b8972265a08bc99920de266a08ac4a3145904462bf84b5000503fe1a88a4481eb12bc00140d389d62eda064c4b3133102a6676817f19e10296003832500aa029450890b3064a029402a8a11161e2d44259896c814b001c05287871ea90296054832500aa2d6452e80a50ab63ef47be816104e10296054832500aa014c0648a5d01a635dc2c18003014a21e2069c5d5052234d2064c32500aa35b2054c0a901a60dda054c0a900a616147aa93d31f8e0cc43c285f3055606d421480b50e2e03242e940d38e661a847aa40c98dba1b4c07f811500a20ca2054c3250192156c02986390caa001c069902506ee16f4399871b0af6157400191af01520fea069c0d30af6000a069c2c9000e15dc19280550caa1d7c52c82e7215a12f44d840c980aa15ec0018577066228ec17240af8e163ef47ac873123d219ca053c69f0be638d202bc5770c6616140538c850192015c0578774819346bc54387190b7a0782053c577014e015c8d78a870e3617cc7dd40a78eea4d4c39585f30f46423a023c51b06ee1574023406d816a06d407140478e661c6c8d740398af2160c20840158ae20e32006c63d0ef9000e02384b103e6003401c8003000e2c1c59381bf01ea07241854003802a000c629806d0cc2000ca34406d8006029c03680470972217409340a7814e01b2001c015019230140648003008e01b432583510972029c0128839024d000e0368003008e07dc81c8351022103260368325008e03240fb83510352151c069811189723f7411b866328b6004c09340d3819201b419281a903fa00e400a8aab09d610cc51240c99b663ef43988047019200e600a8cc30006034c8bb803881a721fc03680470a8e12e47ee8663024d029e2a38007064a011c2b081a9100901b60368c4f1412029c68c8038814f01b40038b071702313c62d8beb28ce011c98584b90e1603d488294a3033e2a52036c007014e2c9c5d28ccb008e01b48818fbd0e62032625c8fa501e901b60538ccb164e13ac515806d00720c6c2198c0c80db45e403640a7808e029c06480d31442001c03090ad0421034e02384a3014e0324003806105d2034c0be887b00da000c00681171f7a044488190fd0071045e38c87310f363e1c7b6812306ee3e9c85d82b1016a13fc0b54111814e0324003806101a606f47de8721220a2a9c1b4811b0471034e06480a700da011c1bc87310e663ef438d800700c20ba488192811f0e07dc11080d30946082c01c40d3808e4414553802f0972100400640c9814e06fc07a81c90bce13dc0f9800c814f06fc5cc80f50392029c5cc947b005e0c2c00640a78192034c53c82d1000e029c57683530d3e2dba064c0c9000e2bb2064c0c914f2011c036832b173e05fc01c81fd24f62dba064cb99008e000c27589e309ce0da47fa8b96810707242f3406d802a330c5ce8cdd008e07cc00684b901ea4ff4602401d8906045a00ac007002a011c041801d011e139c0d0401d808e12c4330888f18b6156c00180471996119c2758a2b01163d9c1b493930972433c9c2811101ea01b40b981c90bc6335c013865b003a03247774083810600540038b27064a011c88a8204810700540238ba518b62ac40418ccb0972303407a873f06b1020e00a8007164e316c0238083007205fc25f80d3094e03d4168800d290e3032041c047220a1c2c25c8717094e03d415d8c0c802b00540ed8047000e2bb488a81ef039d005600a81db000e2bea00ac1db002a000c02381f502fe034c2e1903f01061e6c3d180070e421cb453681ad06f2084c26b818306d227320fac2ed03b6005431d804700720f6c0f9800d000e12e453680f5279604842de832d249638920f9c4a3008d076e00a804703ea07cc10b817f007212e407a83590a560ba431d8b632942048438c86991d823ef439093e70f4614048818f7d0eea118471281f9055e17240ed421783ea07cc069903f0f3a1c6c02384a3001a2d8c10841f3802a2a240f981f4842312e407a41f3808e07cc258947883e707cc02384b9279603d45f585bd241e024c9df41f5808e07d40699447002a07d40698211008e18ec88a84b9279603d45c085bd2422389478581bd0f36278c1b482f284235124023420587b606a20f9c20d039f0f6c01c401583e6073c069801503eb15c40d441f3800e073c06985c30c76)) (q (ReplayFast.packedGroup 6 0x12941b94067810602940be800700ce12cc047808515fe12747c4849f165902162898f55188e2114042408f94e62a3449182e91f12463407e8fc6810b0ba43c387850f1e3ef47ac87170e5a02cc85d8fa706420ddc1bc85cf0ba204940dd82cf02d5020e003806717ae2a045798c4716ed019e0038067014a27ac5798bd716ee0b2c7d6406780a6197c001802f00aa1e147ac806717ae2eac1778bc30d5a160c5e94067800615ec003805300ce01543a387850f1e2bfc7ac80b280cf000c2c18c3704e202746bb4057a076099c01a82e90c724cec396833127a63f1c7b580b306ee3e1c21482ab036a157c11180b501d204fc6e540559f5a2152023c02f09850116273800c804b192c32e400d808e12e404780a3004a00345c2896918ba001c58582e9008e12c4012800d170a3bb46364025801a011c1a8864b1f5e31cc012808318e100960068863008e00942b08c6e804b00340238025041231b2012c0470a8e001c022851300ad00360038025008e00340f8800d01460154577849d0a26019a02ac055001a011c042800702fe2cea042c00700aa003459d8b3f1012011c2b08b3d0107045c0644055800e0152037c1ab25720a7a02bc4b901090156006805515de011c88a8057167d015602a8047001a001c0888b3e80cf023c0068b29015a08fa02ac06702760154047863f052211ec2fd4055808e003400381b909460152033c00d004a12aa02ac513011e0034003849d015a020a006c00d004b12e4023400d80de009402a8067001a0724047804705d218fc08a8f9f1dda07dc11084a319da12d4105406f804a01548bc806e804b019c00681c9004a011c0fe8115259602a40558111177902ae2a382fd008a011c0068513010b3f741a884b50cc6238c26d4055804a019c02a800d039207f49658085022a307c054c047222a2dca042c05500af0444023405580ce00340e4802504f2023c023805505d20de4776872f09463d64061903f0151015602b804701562eec25a80c8801b011c006805700aa12c45db4055811e0094006804700aa34840bf8d2705a247ac1d081311a49003602a802503fa003469383a105a22edc34f83be801b0094033808f03fa0bf4023804502fa08e409482eb0e163d6438b870d222a00345db406f80ae2ee2012c0b1008a00bc02a804501620da48cc806f008e03fc04280c500ce00940e492cb181d045e25a804681ff019c01281c9011e03fc0fb811506162e9a08ac2e9250903fe0228055004a02c41b48067018a2e9c1ee80f301fd0316012806703920c2c047402581620154033804519d600945db82e91eda1c6438d8fbd0e665192012c06f00aa011405883692332011c012808583ee0d441b484b5024e199420e808501890096023864b00aa01140588369233201bc25a8351004a049a07fc08b025a5082058c055011e2afc05880a306162aca051c4a3008d01be02a80670a8e015c0478047014629f455f82e91dda128c5594067811e019c49080ff022a07f4037411581fe019c490804700ae26644a3817f242e267207fc99b0cbe019c49080470b5a03fc85f828b022a07f434f82c905a226742278888822b019c490804700ae266408b894702fe07dc1d0899c81ff265c07f8c09133103fe0338921008e07f414582eb0d3e4a141688517133a47740d84067808a0da403340c98af2000a02bc05500ae011c7ee86630972226c093804680af346402240558962011e047805700aa0114064805301fe4b646378bb9023634b42bd8003000e2cec08a80471a420b243af411b80aa03fc0648053008a015c96c8bb918360bb40c5825d219a0d7208ac04500ae015406492d901fe31bc89b8bb881ff05a402a40c980b60152051c20d008901a63908fbd1b6603ec0fb806880af0154029805500b6015c0518d2f016e015202bc0550146016c2be8c6f177218e402b8ac1232a366c399405780aa016c051857d1772001c59d808f05d209e402b8c1a8147015405180c918e5028e02a80a301fe016c5de40ff80aa03262c194130005028e0478055000e028c59f81d10e4a1e7485d85bd263e09747a68c1e8147015431c8045041a001c2bb80a303a629bc59e9195204a466c39885bd03ee0872051c055008a083400382d114de07443ce85f32175003631f8fa7001a371c33980a30659015602280c91a86015496c8d3080ab30840228c750236023c02a8bbf0192350c0038b4103fa3e746b980fe80ab30840648d43011e31d408a867d00aa2b0c0038b4105d607f4942869f1b6606f4164870b222601cc7ac84ef062501566108055008904566108c75008a045408dcac300ab10cc02a41159a520154610808f18ea03246a182eb03fa4a146d9927b0a2e07243858d3f00923d6414c84a5069103fe5a08c751a522efc17491dd0a2e4a12064c0c91a620ec402280c91a62229c0e580c91c1634c2064c0c9184103d6221937c81930324069c57f0005032606487211f7a034c561800716820bac2e28045288609741ae40d381923ef40038b4105d6060417f40c98afe001c0018b4101922b0c0c08c2118ea0b4434f40c98afe000c00a879b011e01141de8cf305de06146944055800e2d02022c04509660154064804509620122064c1530a0a01140648055808a015407a40ab977205fc5de40558156015407f8c750382034c07b8e931841) (q (ReplayFast.packedGroup 6 0x311207ac03b16d903a601d8be481cb00ec50c40e18076281206ec03b14d5035601d8abc81a300ec53a40c58076361a061c03b13b502de01d8a38816300ec4f840ad80763cd2055ca7f1b6502a62ba8002814f138400640a58cbe4b8423e852510d1028e233800c80e719f403940658116197c97083690b5e019202ed30f06f2059c0de805c812f37fc006409584de18ba049c3a30791021e26f800c80b7418c00640359916016c01a800d1af230d417580871a123eac31e8b210cea0b243cd87a31f7a1c841a18db306ba296c0fb825d012609ec56a83690539021e01a849f22c901ee3ca8f6c806b30d401a8a5b00f6353c02d8f0b012901ee5a48035800e2d5c6458d79186a10cc56a8c8b006a141c0038b5711aa0bac03d8d71058e4a6414183eb0e4235d4079873102920de42fd81bd012e017203dc03508da001c69e80971bd900d66bc8d09186a18f4645800716ae0bac01a86750f361e8c390872d06be0de40de807a806b001c5ab82eb0c7a05f426288d109de14040438fbd0e420c0417f835d06be035401a81df02ce05bc27084e30da2116c072877b0a620ff46b8408789de322c0038b570e620de40de8e87111603cc6ff90631b7a102c043409d911603ec0b3870b02b2138204bcd4f19162d5c0b38c35263a072425289b2812b12cc4d94093858e322c2748a5b0866016a043cc3502ce06bc645836706d22d5c56a80871aea0b44047c327261d021e0d7836906ce4ab46bc8ad516ae322c61a81670d364c3c39587210f461cc41bb82c904f60a04043827d082238942de869c810f1a7404a871f1ce901ee61a8fbd01f603cc0b3805d863e069a02dc00716ad011e00a804680ab17f412a84770429014e71b84d31cb5010602d8c6700a631840208015000615d403f911506562e0c6358c6517da01540498291152e16f421c405580b6319c0298c610082001c5848055001a2fb43308c6b222a2e0c33c8c5f09d64c2c505870b280a441454b40558082139c02a405b80a6318402bc01501a5014e020805300ab12c462f40539a323552020cc690077005402d80568057000c00ac4b5002900668848baa802b00ec04b8015095e00ec05b8041003200aa021c4e700c100ee02084af007501062578d1902c200542508019001a01042738239179633fc37b8d64808302dc02a87850e82139c67b8bc31f1a354201dd15d003312bc1d28dff094200646f2831480533aec77a81411cb100661d28dff0032065425b8161002a128409b823306de0f8c9d34019895e128418a401580b612bc00384a1002a0e9401d92d7003212dc2a780f507be104c1d482fb090a0f3400684b5000e197c29d864f053208dc116810d03ee139c67f80611902359411c8d610c7a029a00cc015000e0e9425b84af0a9e006200ac4b7002a12bc25a915d002a12bc25a807d03aa00a432784a1074a37fc23380430082038418a4041800e4324020805d0bc616fc77b40438e1e07a2014c015095e12841d2803b25ae37fc01492ef00860f7c8a34043800e198409a84bb0082418c7748a0f0e1e4512014c007002a12bc25083a5096a01f46ff802900ba45cc25d91d120c500a625a800700a5006625a915c802b12841d284af002a017400c8dff03360c5200cc0151f0a057a00ac4b5095e01241d2803b25ae001c25083cf0cfe00543308dff08ce0ad497080f30206010c1ce8027013a3dec014831c802b12bc25a867f00920e9401d92d7094200342858d1f002a021c03d8485003211fc936845b0c3e1894314822f0346023c1ef826c811f15bc2df8ea51df2139c09e8cff2432359200cc4af096a19fc250850b1a3e00ec006801500f6021c1d292d702060694013866f02ee008435787452266093c00c85f11c5501ee01d84b5077248142f185bf034a083a00ac4b5001a00ec1d291470832435c22190b707723c748b280152265014e8a084b5095e0e946ff80f308ce023407884b500f6014c3989053229d014e25a8fbd060a35bc86a403b800e12d433485b70b7616b42d984af0076014c079808f096e01242508bf7013a0f3c0518a7500c21a8c1738b170a5a13ac0e4905313b61cc43b392891606467c2c684110b7a193c11b89390add028e014804880f707f4a31914e8053119c07980a301f63ef439880291b0a357457191e5193100a607980fb0e261a5c38886eb066e0bac262807b15ce358464e826121ea0724838837f0052051a03dc0f301f61c2c7ac832500f629ec565891115d501ee29680fb0e220cdc0fe807a8147311411c8bfb15220b440fe946106f502765ab8ad51aea353c64582d10392428c61a408f896a12bc01d85b722ca00ec2d684b5001a001c2dd84af0b6644cc2738acb00c207f40bc82d11901014e2d680070b7612d4257803b0b6e0e946ff9165001a139c6ae8acb00c21f2c11c403b8b5a014a00cc5e302b600eca198007048e0ee400c92670e3e4dba008c3f11c32031c0084085885a0fca041c319085a465a02bc505016e015c5c48639010631e432b8785008a03745c4408380ae2e245f98083093e3182041cc8d1eae3f1c3c2930b01a1019e898821480af001c041805716b218e4029858500aa099c81d87870f0a1e3c01a87210e2e1cb40ba8c3680af020c0038067010a0ba402a8331207639cc3c2878f027a3d6438b8056810b01848fe8331165a) (ReplayFast.packedGroup 6 0x36cc0d0837b059203e40918889046e00f402a41498ca206fc93384e7013a048c830815f060d04761758ddb023a048a096c4a3002e034409480ff093e054c0968465094a012425090cf240a499c273809d029e072498e8167060e369c0914129894600e207ec0fd006a128406940fd893e11940d8812901fa0c1c250803909ce433c768809d1ef6048a07ec49f0252139c0b3801702b206c401a8465000e0b9c0f7861500721c940af90cf240a03f419c8363007504761aa803a8217042c26140c7818e3cba074c0fd000e066c21982e68113022476040e19d6e04f477540c79e66134c76540a18142015a052c4b907cd015e1d983b1080a00d402b801501f2001c1738035018e3dbc0808395073e1034052815903de12cc1f380e1265e17dc074853b0076376c17581da81d31a9c07482e91bb60afc01d40e1806a14fc11881db000e00d41758db31bb61c4401d83370f32047412e91f504a9029606384b3073e031c7b783e7014a14fc118820704ae08cc24f92c4814b031c207840d01f2001c01a82e7072a03f417580a50076376c0fb827706d200e2052c0a503b9031e1ec80f9002a0ecc202839f076205247b78459018e4edc01a81df01a6139c32684650202027406180e10462079c12a40e1804e057c0704149885e10ac07c83b1006a0f9423b81df09ce021a07cc0391ede052411a810101f105261f28f6f0292187c3148465241105260808e8507ca10b41c183d91f0200bc252840507ce0e9c033814904a905a60b380c282cb0bbc0908b5d0f39058639f8c3e82832524054894a815f02bc7cc412383e602a401a40f18146021a039c5bd059201ca001c3d7000503be1e8800281cb0f5400140d98882000a067c4c515a10036271800c8187139400640c187fa0032056c3f900190276330800c811b05fc06740758b5a01d2035c42d14ed019623481e4808b02741738065008a018433e8039054e113c0354045808a019604e82e7037e023401d806500710236330809d05ce161413c808d007102ae173809d80de00e2046c0d10d5a0172037c015015a000a01cc039011a06142d9809d00de001c06185fb02ca0b24102408d811a015c01a408d807201bc2f6808c807300e4055800709d2003403780c10b660594061c5fb05be0daa060c0c100ae001c0ee40c1896601ba046c08d030902c633e844f139102ae8bc8034813b127c0374039802a000c0f980390aea00d201cc03903e601bc2f6808d0762056407e818509d200340b68dff013a00ec079852f000e0b34173403980de16ec055800d09d2074401c818525ce42a438f86888073005401c800281570054037849f070d02762de838507e9023600a809d000501be00a8003011a01bc078809da2f200e2037c08d03820ec4060803b08ce37dc037904313f240a40f9408d83d200d400381ed0156027404681fd03c201f4965409d806a0274058801501b102ae01a81e9013a02c40e0801500062fdc0b08140813b001c0f6806f0382119c31f80ef0156027401d81fd011a0784224945103e6063406140b18162048a070c4eb030902c627580b08187070400a800301ca45e401a818b000e030c28b84e70b7607140e881bb0a2601f42ba857f03e6074c16f81f501c2058405891dd26b207dc97d80be82c30d3c11b864f0e6e09ca0aec4e702a504360ae847e8087001c021402b8aea00aa03cc64500f103760e885e480df044427580dc80bb022c0f18369005e00ec01a85b500ba01bc086415f82e60032086c117047206ac0868178828315d40f9410d85de139c3ce87a3001a1cb4233837721221852037c08b005e0da421980f500c206a419f830b05de0b240de879b0e4201ba062c4e7072a0034233916880bb00bc296811f0302067c0d0804105d613dc31e82ef017e3a3c3ce825d08b63d7c181403b807601741b48177000e1a8c218810c80bb05dc0c1810d09d605a400386a309663c2c024403b80ba060c00a8003007605d4056c57f1a3200d202ec14102ee00ec0ba82d109d605a42598049000e1a8c9d7810c807700ec056803b030616cc274800d0a3a059201dc141018a4b6401a803b001a04342738169093e057c31e84fb0cea1e6c0038fbd1fae1a8a01dc14108ce058496c803502ee031400a90cf0006043400386a303fa18546d9869b0e4a1ccc385816700ba4c2c27281030aea05bc1fc802703e614fc0eb4035807600d20c9c03b0325082e01d9276809300ec024407d807601f2078c03b01e1082601d851e840b00ec19141f5807614420f9c03b082107c601d928883df00ec90e41ed807645020f4c03b2835023601d808c83c300ec8a741df80764d220eec03b04e9076e01d837483a700ec84241d180760e220e7c03b24e1070601d915c837f00ec40f41bb80761f8a0dcc03b0ff106c601d88f4835f00ec43741ad8076346a0d5c03b182d06a601d8b34834300ec5fd419f807632020cdc03b1939062e01d8a50830b00ec5334183807629920c0c03b162d05e601d8b0282ef00ec64c4175807636120b7c03b17c105a601d8d5c82c300ec477415f8076345a0adc03b1721056601d8ae682a700ec565414f80762a820a0c03b15c504d601d8aea825b00ec3fe412980763582091c03b1795047e01d8ca0823700ec6c4411780763122088c03b1ac9043601d8c4281ff00ec54840fd8076)))) (q (q (ReplayFast.packedGroup 6 0x3067f38004817f158400240b79f5e0012058d393000902be9e58004815b3f7400240ab89520012049c8c5000902367448004811719ec00240858cb2001203cc64b000901de324800480eb191c00240738cf20012032c65d0009016632d800480af18fc057402f9a1613d467b4023800a12d400284b9000a12c400b802f0046009a017c0050962005c01780970047008c01d80ec805f001400b847d005e1af43238a150cb900be00280170d7a12c401188e109363cca011c015002e1af400284b1002e015c7758023005e3c8409d81d51f7e11e403281950a12030a011c017000a015c7758015027604cc01184b11f7e0f1202bc015005e394409d8143020e3a7c06f87f509321af407380c700b500be00284b5000a12c409d802f00ae038474f801725d2026c28783c50d7a008c07880cf018d015e00284a3000a04ec0738057005e3bac70984b1096a071c1f88137024e069c88a8561061e03241884057802e50ca017c005096204ec99e4027802e3f0c0134009800a320c004867902fe35440548d590c8e0cac7ee80072392357c5e68061135a14b417480171a0204843648a53047211c403c8acd08ba00ba004c0071ac600240698d50801300240308d6311860ec40e58057041a2b3430085551abe07dc0b840579906230c1688537159900265298c8300d2001402b8017122a01644ca80f709d634046ac8d63118601cc3898fbd0d2e1cc40a3814520a600240908acd179a336c0db407381ee012a02cc55b002e0162037c3ab000901a625c800480bb12c40024057800a12c40c7405586a20012029c0170109012600b814d1491011e023804900a6039402a8e3880a73d0c2698ed28093000c0778052808f011c00180ef1cb9011e73080e51e8901165998b6b02ca2bda021c9a5137613dc03f403b8076493c4d6403b89f613d44c44039847201847858a2e806b005c046400580723464002402f813a5012013c6bd01e1001601c8015000a009c0178035000e03f4055402f800a00ba01ac03b004e001401a8017000e03d40d481f1015618f46b9879e804f00140218027000e005c07a81a902f201840f882ef09ee1e6c3ce87210e7a40dc1ae4027800a010c01380688087011494f8046804f010c002c015002e001401385ad0092326c02e83c900ae092c47540698182034421e807480bb005400b80270092326c0494049804e001400a801706d2022c153806f0cfd009e0348005004e0bf400a803b00e601740244073806a14b417e801700e606ac07f81930472082c27380a322d20e546ed854d205a40da039c0730f960572039c2eb0a5a005c0519169072a09040dc80d502a602dc6ed863d011e0c2c05f8e8f03f207fc05a846108be034c0828705113d01a60028027002a00d400b8117022201a401d8433018a04d2034c00500d101be0c38ffd021501a6088801509ce03e40914005802a02b4002806f024601cc058806880e704d401a87cb007501be00280ad004e005c03980d5011e0b242fd806f02b101ce00a8035002e07f493d869f0d3636cc01d82d102ce1c2c7ac8123022602c40d640058966005403985b30cfa113c002915b08262ba40c483ed02a219bc0d181a5222604041c8847e80e700540ed8034800b00d405680ff002e06ac08b863d05fa064c2d9844f01ba01dc2058005222611dc27786150dfa1e7414480730ce1001633e81a3056e001206ec5b3002a005c18c40ad802a005c2dd809581160c62034c06f0235009e0be80170082047c0d08095004e01a43a18b7f013a0374024c06f01d1009e04a81a105d6047c00b8041035e005401a814f096607f402482ff0e161c5c386874116c62dfc0ad809d0146433c08c839508fe040c0918f7b0486009c01d80ad02d20d8a08cc1a105d6053c0fe82ff0e221b9c147811903e502560d082eb023e005c0208015006a067c27b8095029e07f417f87110e16139c37387410146184c8f19168812b0684034879b02fa005c04a8433023e0bbc0cf411985d6376c069803b04c6066a089c63d0cea13bc27d805a811f2c8404784ef09f6059c02d4101802a03f60588122818b031412040f984960342076c3e11e65034600b850f0183030407840b782a613dc06a4095808210cc05b407d89ce025a033c47f012a040c129905880cb11e40ca80c7010d015e35e8083082500be0038044802f128c252849f002e015c01781d500fa08cc1b78ee680af128c25280d1002a048c3268035002e1194119836f1c22019c77d854b1e460ecc02b806500063934076945a80cb005c251823300c9034668c812880cb0dbc79340559cbe134c73040178946015400b81130071005e02a8017076e411202ac017206a0154081803880ab129400b80071a32046200bc0070946127c01a805501e600e4081811301f200ec00b8015094a0124232806501fa07f487d8fa90c2a1c4c07287250d2e051c068823903920682068c2610ee9019601a810100c203440f984e7013a019207ec153029e1efc07f40f9802e326c080833880cb0054089893900ca49e2068c03b01a205e40e780f5041210fa02ac4a3007204b425180fd08ca11fc1ca84a1093e005c02a803500c208e40fe811c80ab128c07e8035025a119423f83950942127c25280490ca2005c8679205029249040fe92670c2a139c399809d0c5e14a42a687630e2a) (ReplayFast.packedGroup 6 0x600580010b7a170c64485c9190e16a4433801d00c6156c2408022803b01a44b68c890b520ba47e680ab18f23bb4020400b8002170c2e48035192e16f498f825d00161c2c3868f4d17f1002e0989102800317242e1855b001600d40348001220600740fb906f137a059402e80d480030ba43858f910e2e00047c3401d806a440c0fb906f002e3452000c63b0ba2173c00080510abe088c00e92810e661e741bc83771f4e0b3c0da82e90a2e00c47cc870b0d16120c263814a806304f40c6816a803b0ba438c86990e363ef43bd87a30e66440c7cc80d71f4e0de41bb81fb036a0b3c095812f0d9e117c23185170a05002e00082e90b92170c2de801d1f0e1c6c0058733186630c41bb807302a9007617485cf0ba218ec2af80310e4a1c847c8871b0e624a041bc8125003900c631d85d10b9e0004028855f007a01a4018828b1e9a00fc13d9026806318ec2e885cf000201442af803d04f20ba42e485c30b7a00cc7d3803f186630c401880730b52017c03d403f89de0ba46e392b702ce1cc43bd928308b6029a018c55b186630c460980ab006100f617482ff022a1d3c8ee87710e1606d4167870d0d16036c24181090392052c2688dc7002e304a00ec2e90e4a1cac3908f910d961e8c3988f9901ae3e9c1bc801d06ed002e38c871b1f7a1c84399817a800317242e185bd0002002c64480af1535002e01a8c9721122a7a000c2e90b86174431d803d009e0004005809126761d3c38d82030e661b843a48376807b170c17485cf0ba218ec01e855d1f0d00f634c871b0f461ccc33a837900da0dda019c2e90f361e743d18fbd0e361cb418093072501003e024800e805f091c007402d810a003a012c059001d00360078163001a01ba010c02101de039472b40219e6e000c72a400d80ba005c007801502c600847df925f00b201d401285b30a1e00b406580b900b600bc1f8800d034610241d3402f801e0154003841b08320fb4201920503d61d140a8402d801e058c7df80250a1e015406885b300b2008400380751cd64d1423b8eaf0126066482b80a1082d0096007801502c603340108fbf24be015403a80d10bd2143c01289d5001a43e401680a300cd0036007816304320fc4006402d801e015400390f9082a07ac2014025801e058c7df804c8043003c00a81631f7e197c00b800f000e015403a8244803f018434d8238803701540074013844a0aac54340118a5600440fc81ff016a004c0fe82e90c7e006c028933b150e1c642e1877b05aa1a4428b84c709d9006e05a8011036a0ba407180eb207e1b3428b879b0f3a07347de871b1a6d004e0da82e90c7e10a427c90bb0f361e747de877b0e363e64940813d027e1b6c9e740118a560ba431f91dd1f4e0fa47608e8f0bce07e40fe81ff0f3608940d980b51f7a3e64092813f0e0e00b2007c05d00d20044009823700361f7420e8de7002201e419e8e170932003a00dc015002601a400b8011000e071c00f80bf0065004e00b8069002a007c00d8547002201e40038021002600ca00fc0110cc6009200dc015003600440568669178d006e00a801100f2001c010803d007e004c0198e15014a00ba009c0130036007c810403f8022001c04e805b00e200ca01ec011000e0f8404f809d0065004600b80690021003635e804d008e0032008c1370021008e01183ca804f000c72c40238136043a008c01500460044060866922ed00460348011004600f41098027090200d405e83cb203e0962008c03d0022008a01ec023017600f4021914b0ab21224034803f28b9010e2db8022807b4f1c011402780c6008c8bc801700fe005401e80c909ce001c0118069002a005c01a8bb11666264401383dc807f08ec04c830c807b008c01a805d019233f2011c00700d2008c24e801700ae017401e898b129225b44d184f700a500f600380690046127400a801700ae00f402e8141015225bc0218052804701a400a8017007a01740408069002a005c01e803f002a38b423e884900ca03bc0114065802e00f40354057802a019402b803d00ba002406181c900ee020c0548bd680ef005403b803d012a019203bc01500ca02dc03b80a91a15030e00a806500d202a44da40958192431a041c13b0902048475580819f7e0f2a032c01500ca00f403489ba80cb015c01e805d17ba019400b807e80cb0584004405780ae018e00b804080af00f402e84811906139c00a80a3019d00f600a803c80a70ba48ee902707820fa201ec07500ca19a402e8053002e025400b807500ca19a4061808300d2005c03a80650cd2030c8ad803d00c6015c100901f009900f603a80650cd2456c034866b01860264040847d007a064402bc07500ca19a4003825904b608c40cb405380ae01d40328669018601740698023000e01a402940d992ce2452069c0d9002e01a40ea830f000639041f8831880af01a402e80150012001c03080dd01be0384069805718f1038600a805d01c1037e02e801501ba037c070c0d31785037e02e801501ba037c06989a281bf017400a80dd002e009c1f080df0242029475c40df81a633da013c0f3004e025a06ec01700ba030c5e489a919fa04841b78eb281ab0d042e193f081a33f840ec40cf8d7a237404340a589e213ec0044005814a0012012c0250009031e1958004817702ec00240c587020012061c4550009)) (q (ReplayFast.packedGroup 5 0x5c01d800b01b1003e00b8003000e0024034800106de07240e180410026002c00784f10051004e4fa8a1b27fa2782003c02d000e10940114011800e008a005c025013a016c0788097033a48e2004c0170002144c9538003802e00b400180010a260f8404e800727da1dda001c017005a0dbc00186250c5218b423b8469004200bc8bf93b8800701a40168017000e0004289836f0d7a15940788245013604dc004847d061a000c01b803b1e7d000e28980030076009a001c029000614647214009821a0082000c00100ba002a000c017000e0024020803500020174680801900c1000600b800900fe0174003804104722ea4680806121a233dc8f380010a3638949088e3500261e8c1a180108017005c00480411a022ea48f38015000e01840128cfd0016007401c80330ce61f542de8cfb20d60a9c67b912d1569002e67e8d011752010403f903f00d200cc4c44009802a002c02e823906de005c003800900c200b4050801f01e6025c1f080a51c3e008e2168244803f222c07d81670e163d64089400b80ba0e6402e8023248608e40348015001218f4015808f001618f422e80a51d1e19d494b879c80170b2400a800905fa08e402d8167003e4c7498787250e561c6c3d186730cea16f4214800b036a181c0ab92fd0be62f22015cb8712d652847b6805b0ede1c62011c01707c2028c27782fd004618f433a879b1f7a012c079907308fd008e00a8008803b006400b80691322007448f83a1225a485c0fb898b20de263a00ec01700ba262427384eb013a4b844824019802e01cc0638019002a017403485b5015e031416f85bd003a0ba485d8f9d150e00cc0fb82211312094412a84e7237a025a00ec2df015e005c5d484eb0876279200cc06900ba00d400b801d128a2ea400c81c925962dc200ec0c700ba01a40118035002e00ac4c58cf7006607247d2920f1f4e1cc400e8c12805701a400b802b0f3600cc7de9105123d00ae063805d00d2008c29682e90c7e005400b855b1f4e02cc277861908b6131c35e8086804700d400b8baf1a0a263c67d90ad039200cc51a811525b607f404e80b115750076277863f0e424c3c7a681670996161c053845b06b5002e00a801b0002170c005801d01522f4a00ec0010036170c00585c918122f7a005c035003600042e4800b01522f42000c007003a00042e185bd162a023400e80010b862c542e486a3001716a4039855b0b7a002c301401d802e00040038069093a0c942e1855b003a011459980610242022c0448b5d09de1ccc1bc81bd00d6149a00ec001000e00542e486a30ab601cc2d48138800300ac000400b885a23641e3838f0b3d) (q (ReplayFast.packedGroup 1 0x144c001800d00d23efc00a83ca800700540008003000e00149d9807c800f000c0508009000601a4016836f002e001c007800b1c3e0042005c0010a26) (ReplayFast.packedGroup 0 0xd80170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32801 : (runProg 6 (evenMask 217) (s32801,get4 s32801 0) p32801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h96 h99 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4259 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u20 20),(R Z4974 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1914,(R Z5525 u93 93),Z1914,Z1914⟩,⟨Z2924,Z6492,Z2924,Z2924⟩⟩,⟨⟨(R u102 Z288 102),Z4492,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨Z2189,(R Z5636 u96 96),Z2189,Z2189⟩,⟨Z3318,(R Z7006 u31 31),Z3318,Z3318⟩⟩,⟨⟨Z472,(R Z4737 u93 93),Z472,Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5337 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2420,(R Z5801 u127 127),Z2420,Z2420⟩,⟨Z3534,(R Z7538 u31 31),Z3534,Z3534⟩⟩,⟨⟨Z654,Z4846,Z654,Z654⟩,⟨(R u1 Z1677 1),(R Z5431 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2680 52),(R Z5867 u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4311 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z4995,Z917,Z917⟩,⟨(R u7 Z1986 7),(R Z5564 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6600 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4636,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,(R Z5245 u96 96),Z1127,Z1127⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5652 u96 96) u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3353,(R Z7139 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z503,Z4776,Z503,Z503⟩,⟨(R Z1339 u122 122),Z5359,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2497 108),Z5817,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3589,Z7724,Z3589,Z3589⟩⟩,⟨⟨Z689,(R Z4882 u127 127),Z689,Z689⟩,⟨(R u102 Z1744 102),Z5451,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2767,Z6020,Z2767,Z2767⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4395 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z5031,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2047,(R Z5581 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3032 57),(R Z6783 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4671 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5286,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2288 108),Z5687,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3424,(R Z7298 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4799 u93 93),Z551,Z551⟩,⟨Z1390,Z5395,Z1390,Z1390⟩,⟨(R u121 Z2550 121),(R Z5834 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3716,(R Z7795 u31 31),Z3716,Z3716⟩⟩,⟨⟨Z770,(R Z4900 u127 127),Z770,Z770⟩,⟨(R u99 Z1805 99),(R Z5487 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2827,(R Z6200 u31 31),Z2827,Z2827⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4439 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,Z5049,Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R Z5619 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6875,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5307,Z1224,Z1224⟩,⟨(R Z2344 u110 110),Z5703,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3491,(R Z7425 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u108 Z590 108),(R Z4824 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5411 u127 127),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u99 Z2651 99),Z5850,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),(R Z4953 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1851 99),Z5504,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2864,(R Z6364 u28 28),Z2864,Z2864⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z4979 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1954 102),(R Z5529 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2928,Z6512,Z2928,Z2928⟩⟩,⟨⟨(R u102 Z292 102),Z4503,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5223 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5640 u96 96),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3322,Z7048,Z3322,Z3322⟩⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨Z1316,(R Z5343 u96 96),Z1316,Z1316⟩,⟨(R Z2449 u79 79),Z5805,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3550,(R Z7646 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u46 Z661 46),Z4869,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1695 65),(R Z5437 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z5872 u127 127),Z2735,Z2735⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5000,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5569 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4647 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2276 108),Z5675,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨Z519,Z4784,Z519,Z519⟩,⟨(R (R Z1362 u28 28) u31 31),Z5382,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3595,(R (R Z7738 u28 28) u31 31),Z3595,Z3595⟩⟩,⟨⟨(R Z701 u110 110),Z4886,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u102 Z1751 102),Z5474,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 Z2800 126),(R Z6068 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4400 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),Z5036,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z2067 102),(R (R Z5586 u93 93) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3047 121),Z6792,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4680,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨(R u46 Z2297 46),Z5691,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3433,(R (R Z7353 u28 28) u31 31),Z3433,Z3433⟩⟩,⟨⟨Z573,Z4807,Z573,Z573⟩,⟨(R u84 Z1422 84),Z5399,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u52 Z2564 52),Z5838,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3735⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5491,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2836,Z6252,Z2836,Z2836⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5055 u127 127),Z1053,Z1053⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5623 u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),Z6920,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4711,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5311 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5707 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3503,(R Z7445 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z609,(R Z4830 u96 96),Z609,Z609⟩,⟨(R u126 Z1546 126),Z5415,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z5854,Z2657,Z2657⟩,Z3805⟩,⟨⟨(R u65 Z847 65),Z4959,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1859 108),(R Z5508 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2875 u127 127),Z6404,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4291,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z4985 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1969 102),(R Z5552 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2941 57),(R (R Z6536 u28 28) u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4601,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1113,(R Z5233 u93 93),Z1113,Z1113⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5644 u96 96),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z482 106),Z4748,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1322,(R Z5347 u96 96),Z1322,Z1322⟩,⟨(R (R Z2453 u79 79) u127 127),Z5809,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3568,(R Z7654 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z670 46),Z4873,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1703 65),(R Z5441 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5976,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z5023,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2013 71),(R Z5573 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6754 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),Z4652,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5257 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5679 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3386,(R Z7229 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4790,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5386,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u57 Z2524 57),Z5826,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3615,(R Z7756 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),Z4891,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5478,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 Z2809 126),Z6124,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z5040,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z2072 102),(R Z5592 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3060 121),(R Z6843 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z387,Z4685,Z387,Z387⟩,⟨Z1197,Z5299,Z1197,Z1197⟩,⟨Z2308,Z5695,Z2308,Z2308⟩,⟨Z3445,(R Z7369 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z577,(R Z4814 u93 93),Z577,Z577⟩,⟨(R u84 Z1429 84),Z5403,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5842 u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3752⟩,⟨⟨Z799,Z4944,Z799,Z799⟩,⟨(R u52 Z1830 52),Z5495,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2843,Z6304,Z2843,Z2843⟩,Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4467 u96 96) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5201,Z1072,Z1072⟩,⟨(R u121 Z2125 121),(R Z5627 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6936 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4719 u127 127),Z436,Z436⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2402,Z5793,Z2402,Z2402⟩,⟨Z3519,(R Z7453 u31 31),Z3519,Z3519⟩⟩,⟨⟨Z623,(R Z4834 u96 96),Z623,Z623⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5422 u93 93),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u52 Z2667 52),Z5858,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z4964,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),(R (R Z5514 u93 93) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 Z2884 52),Z6428,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z4989 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5559 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6572 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z5239 u96 96),Z1123,Z1123⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5648 u96 96),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3339,(R Z7086 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z487,(R Z4770 u93 93),Z487,Z487⟩,⟨Z1331,Z5354,Z1331,Z1331⟩,⟨Z2463,(R Z5813 u127 127),Z2463,Z2463⟩,⟨Z3574,Z7677,Z3574,Z3574⟩⟩,⟨⟨Z681,Z4877,Z681,Z681⟩,⟨(R u102 Z1739 102),Z5447,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2758,(R Z5992 u28 28),Z2758,Z2758⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4376 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5027,Z958,Z958⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5577 u93 93),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3022 57),Z6774,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4664,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5280,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5683,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4795,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1375,Z5390,Z1375,Z1375⟩,⟨(R u121 Z2542 121),Z5830,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7773 u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),Z4896,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1794 99),Z5482,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2816 126),Z6168,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4044⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4416 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5044,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2081,(R Z5596 u96 96),Z2081,Z2081⟩,⟨(R u108 Z3107 108),(R Z6853 u31 31),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4695,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5303,Z1212,Z1212⟩,⟨Z2334,Z5699,Z2334,Z2334⟩,⟨Z3469,Z7411,Z3469,Z3469⟩⟩,⟨⟨Z584,(R Z4820 u93 93),Z584,Z584⟩,⟨(R Z1443 u96 96),(R Z5407 u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5846 u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3763⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4949,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u99 Z1845 99),Z5500,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2855,Z6348,Z2855,Z2855⟩,Z4107⟩⟩,⟨⟨⟨Z268,Z4484,Z268,Z268⟩,⟨Z1076,Z5210,Z1076,Z1076⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5632 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u126 Z3301 126),(R (R Z6992 u28 28) u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z454,(R Z4731 u127 127),Z454,Z454⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,Z5797,Z2409,Z2409⟩,⟨Z3527,Z7487,Z3527,Z3527⟩⟩,⟨⟨(R Z650 u93 93),Z4842,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5427 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2672 52),(R Z5862 u127 127),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3833⟩,⟨⟨Z873,(R Z4970 u93 93),Z873,Z873⟩,⟨(R u102 Z1902 102),(R (R Z5518 u93 93) u96 96),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2912,(R Z6460 u31 31),Z2912,Z2912⟩,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4263 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z4976 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,(R Z5526 u93 93),Z1923,Z1923⟩,⟨(R Z2925 u116 116),(R Z6496 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4493,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5218,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2202,(R (R Z5637 u96 96) u127 127),Z2202,Z2202⟩,⟨Z3319,(R Z7008 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z473 106),Z4739,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5338 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2423,Z5802,Z2423,Z2423⟩,⟨Z3545,Z7587,Z3545,Z3545⟩⟩,⟨⟨(R u46 Z656 46),Z4847,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5434 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u52 Z2683 52),(R Z5868 u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4315 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4996,Z932,Z932⟩,⟨(R u7 Z1987 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6608,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4640,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1128,(R (R Z5246 u96 96) u127 127),Z1128,Z1128⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5672,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3372,(R Z7142 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨(R Z1340 u122 122),Z5360,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2498 108),Z5818,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3591,(R (R Z7733 u28 28) u31 31),Z3591,Z3591⟩⟩,⟨⟨Z692,Z4883,Z692,Z692⟩,⟨(R u106 Z1746 106),Z5452,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2769,Z6028,Z2769,Z2769⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4396 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),Z5033,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z2057 102),(R Z5582 u93 93),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3033 57),(R Z6784 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4672 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2293 108),Z5688,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3425,Z7304,Z3425,Z3425⟩⟩,⟨⟨Z557,Z4801,Z557,Z557⟩,⟨Z1391,(R Z5396 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z5835,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3718,Z7803,Z3718,Z3718⟩⟩,⟨⟨Z771,Z4901,Z771,Z771⟩,⟨(R u99 Z1808 99),Z5488,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2830,Z6232,Z2830,Z2830⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4440 u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1038,(R Z5050 u127 127),Z1038,Z1038⟩,⟨(R u57 Z2100 57),(R Z5620 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6889,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1227 84),Z5308,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2345 u110 110),(R Z5704 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,(R Z7434 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4825 u93 93) u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5412,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2652,(R Z5851 u127 127),Z2652,Z2652⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z4954,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5505 u127 127),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R Z2872 u127 127),(R Z6368 u31 31),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4285,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),(R Z4982 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1957 102),(R Z5530 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2929 u116 116),Z6516,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),Z4504,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1103,(R Z5228 u93 93),Z1103,Z1103⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z5641 u96 96),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z479 106),Z4745,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1317,(R Z5344 u96 96),Z1317,Z1317⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5806 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3563,(R Z7649 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z663,Z4870,Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5438 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5964,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5001 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5570 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4648 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5253,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2277 108),Z5676,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3382,(R Z7192 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z522,(R Z4785 u93 93),Z522,Z522⟩,⟨(R (R Z1363 u28 28) u31 31),Z5383,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u57 Z2509 57),(R Z5822 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R (R Z7740 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R Z702 u110 110),Z4887,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1752 106),Z5475,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2803 126),Z6080,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4403 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5037,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z2068 102),(R Z5589 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3048 121),(R Z6820 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4681,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,Z5296,Z1184,Z1184⟩,⟨(R u46 Z2299 46),(R Z5692 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,(R Z7357 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z574,Z4808,Z574,Z574⟩,⟨Z1423,Z5400,Z1423,Z1423⟩,⟨(R u52 Z2576 52),Z5839,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3739⟩,⟨⟨Z778,Z4935,Z778,Z778⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5492,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2839,(R Z6260 u31 31),Z2839,Z2839⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4455 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z5056 u127 127),Z1056,Z1056⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5624 u96 96) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4712,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5312 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5789,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,(R Z7448 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z615,(R Z4831 u96 96),Z615,Z615⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5416 u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u99 Z2658 99),Z5855,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3806⟩,⟨⟨(R u65 Z849 65),Z4960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1862 108),(R (R Z5509 u93 93) u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2876 u127 127),Z6408,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4292,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z4986 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5553 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2945 57),(R Z6552 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4603,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u108 Z2221 108),(R Z5645 u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3331,(R Z7072 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u106 Z484 106),Z4749,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1325,(R Z5348 u96 96),Z1325,Z1325⟩,⟨Z2454,(R Z5810 u127 127),Z2454,Z2454⟩,⟨Z3569,(R Z7655 u31 31),Z3569,Z3569⟩⟩,⟨⟨(R Z673 u30 30),Z4874,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5442 u96 96) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),Z5980,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4367 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z5024,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5574 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3019 57),(R Z6755 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5277,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5680,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3388,(R (R Z7248 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4792,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1369,Z5387,Z1369,Z1369⟩,⟨(R u121 Z2535 121),(R Z5827 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7760 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),Z4892,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5479,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6128,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4024⟩⟩,⟨⟨⟨Z141,(R Z4411 u93 93),Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5041 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2073,(R Z5593 u96 96),Z2073,Z2073⟩,⟨(R Z3069 u127 127),(R Z6845 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4687,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5300,Z1198,Z1198⟩,⟨Z2310,Z5696,Z2310,Z2310⟩,⟨Z3446,Z7372,Z3446,Z3446⟩⟩,⟨⟨(R u108 Z579 108),(R Z4817 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1434 84),Z5404,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5843,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3753⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4945,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨Z2848,Z6308,Z2848,Z2848⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4477,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u93 93),Z5202,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 Z2126 121),(R Z5629 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6937 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4723,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2403,Z5794,Z2403,Z2403⟩,⟨Z3521,(R Z7455 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z632,(R Z4835 u96 96),Z632,Z632⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5423 u93 93),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u52 Z2668 52),(R Z5859 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z4965 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),(R (R Z5515 u93 93) u96 96),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u52 Z2885 52),Z6440,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R Z4990 u96 96) u127 127),Z908,Z908⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5560 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2954 121),(R Z6580 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4628,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z5241 u96 96),Z1124,Z1124⟩,⟨(R u108 Z2225 108),(R (R Z5649 u96 96) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3341,(R Z7109 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4771 u96 96),Z493,Z493⟩,⟨(R Z1336 u122 122),Z5356,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2485 108),Z5814,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3575,(R (R Z7688 u28 28) u31 31),Z3575,Z3575⟩⟩,⟨⟨Z683,Z4879,Z683,Z683⟩,⟨(R u106 Z1740 106),Z5448,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2761,(R Z5996 u31 31),Z2761,Z2761⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4387 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u67 67),(R Z5028 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5578 u93 93),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3029 57),Z6780,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4665,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5281,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2285 108),Z5684,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3415,(R Z7262 u31 31),Z3415,Z3415⟩⟩,⟨⟨Z546,Z4796,Z546,Z546⟩,⟨Z1384,Z5391,Z1384,Z1384⟩,⟨(R u121 Z2544 121),(R Z5831 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,(R Z7784 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R Z4897 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1797 99),Z5483,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6184,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4055⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4419 u93 93) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5045,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2083,(R (R Z5597 u96 96) u127 127),Z2083,Z2083⟩,⟨(R u108 Z3116 108),Z6857,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4696,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),Z5304,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,Z5700,Z2336,Z2336⟩,⟨Z3471,Z7412,Z3471,Z3471⟩⟩,⟨⟨Z586,(R Z4821 u93 93),Z586,Z586⟩,⟨Z1464,Z5408,Z1464,Z1464⟩,⟨Z2613,Z5847,Z2613,Z2613⟩,Z3775⟩,⟨⟨Z811,Z4950,Z811,Z811⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5501,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2857,Z6352,Z2857,Z2857⟩,Z4111⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4485,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨(R u106 Z2171 106),(R Z5633 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3302 126),(R Z6996 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z461,(R Z4732 u127 127),Z461,Z461⟩,⟨(R Z1282 u93 93),(R Z5328 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2413,Z5798,Z2413,Z2413⟩,⟨Z3528,(R (R Z7522 u28 28) u31 31),Z3528,Z3528⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4843,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5428 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),Z5863,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3835⟩,⟨⟨Z881,(R Z4971 u93 93),Z881,Z881⟩,⟨(R u102 Z1903 102),(R (R Z5519 u93 93) u96 96),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2913,Z6472,Z2913,Z2913⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z890 u20 20),(R Z4977 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1951 102),(R Z5527 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2926 u116 116),(R Z6500 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z290,Z4496,Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z5220,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5638 u96 96),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z476 106),Z4742,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5339 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2428,Z5803,Z2428,Z2428⟩,⟨Z3546,Z7642,Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z4848 u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5435 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,Z5869,Z2719,Z2719⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4319 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4997,Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6656,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5673,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3373,Z7171,Z3373,Z3373⟩⟩,⟨⟨Z514,Z4782,Z514,Z514⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨(R u108 Z2499 108),Z5819,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3593,(R (R Z7735 u28 28) u31 31),Z3593,Z3593⟩⟩,⟨⟨Z695,Z4884,Z695,Z695⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5453 u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2770,Z6056,Z2770,Z2770⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4397 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),Z5034,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z2059 102),(R Z5584 u93 93),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3034 57),Z6787,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4675,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5291 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,Z5689,Z2295,Z2295⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4804,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1392,Z5397,Z1392,Z1392⟩,⟨Z2556,(R Z5836 u127 127),Z2556,Z2556⟩,⟨Z3719,Z7809,Z3719,Z3719⟩⟩,⟨⟨Z774,(R Z4902 u127 127),Z774,Z774⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5489,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2833,Z6244,Z2833,Z2833⟩,Z4076⟩⟩,⟨⟨⟨Z194,(R Z4443 u96 96),Z194,Z194⟩,⟨Z1046,Z5052,Z1046,Z1046⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5621 u96 96),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3197 126),(R Z6891 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R Z5309 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2346 u110 110),Z5705,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,Z7443,Z3500,Z3500⟩⟩,⟨⟨Z593,(R Z4826 u96 96),Z593,Z593⟩,⟨(R u126 Z1544 126),Z5413,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u99 Z2655 99),(R Z5852 u127 127),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),Z4957,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1855 108),Z5506,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2873 u127 127),Z6380,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4287,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4983 u96 96),Z897,Z897⟩,⟨(R u102 Z1962 102),(R (R Z5531 u93 93) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2930 u116 116),Z6524,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z294,Z4508,Z294,Z294⟩,⟨Z1105,(R Z5229 u93 93),Z1105,Z1105⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R Z5642 u96 96) u127 127),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3324,(R Z7058 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z480,Z4746,Z480,Z480⟩,⟨Z1319,(R Z5345 u96 96),Z1319,Z1319⟩,⟨(R (R Z2451 u79 79) u127 127),Z5807,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3564,(R Z7651 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z665 46),Z4871,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5439 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5968,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4341,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5021,Z943,Z943⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5571 u93 93) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4649,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5254,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2278 108),Z5677,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3384,Z7197,Z3384,Z3384⟩⟩,⟨⟨Z529,(R Z4786 u96 96),Z529,Z529⟩,⟨(R (R Z1364 u28 28) u31 31),Z5384,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),Z5823,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z703 u110 110),(R Z4888 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1753 106),Z5476,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6084,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5038,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z2069 102),(R Z5590 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3058 121),(R (R Z6839 u28 28) u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R Z5297 u127 127),Z1191,Z1191⟩,⟨(R u46 Z2300 46),Z5693,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3441,(R Z7364 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z575,Z4810,Z575,Z575⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨(R (R Z2585 u54 54) u58 58),Z5840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3742⟩,⟨⟨Z780,Z4940,Z780,Z780⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5493 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2840,Z6272,Z2840,Z2840⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4463 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,Z5196,Z1062,Z1062⟩,⟨(R u121 Z2121 121),(R Z5625 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3208 126),(R Z6923 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4715,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5315,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5790,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3506,(R Z7450 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z4832 u96 96),Z620,Z620⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5417 u127 127),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R u99 Z2659 99),(R Z5856 u127 127),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3809⟩,⟨⟨(R u65 Z851 65),Z4961,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z5512 u93 93) u96 96),Z1871,Z1871⟩,⟨(R Z2877 u127 127),(R Z6412 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z4987 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5554 u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6560 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4615,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5235 u96 96),Z1116,Z1116⟩,⟨(R u108 Z2222 108),(R (R Z5646 u96 96) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z7073 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u106 Z485 106),(R Z4750 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1326,(R Z5349 u96 96),Z1326,Z1326⟩,⟨(R u46 Z2456 46),Z5811,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,(R Z7657 u31 31),Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z4875 u127 127),Z679,Z679⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨Z2746,Z5984,Z2746,Z2746⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4371 u93 93) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),Z5025,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),(R Z5575 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6759,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4659,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5681,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3390,(R Z7249 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z543 u67 67),Z4793,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1372,Z5388,Z1372,Z1372⟩,⟨(R u121 Z2538 121),Z5828,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,(R Z7767 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),(R Z4893 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1757 102),(R Z5480 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2813 126),(R Z6136 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4041⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4412 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5042,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2075,(R Z5594 u96 96),Z2075,Z2075⟩,⟨Z3071,(R Z6848 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5301,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2321 u61 61),(R Z5697 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,(R Z7401 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u108 Z581 108),(R Z4818 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1435 84),Z5405,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5844,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3754⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4946,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u52 Z1834 52),Z5497,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2852,(R Z6316 u31 31),Z2852,Z2852⟩,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4479,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u93 93),Z5206,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5630 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6973 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z443,Z4724,Z443,Z443⟩,⟨(R u121 Z1271 121),Z5322,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R Z5795 u127 127),Z2404,Z2404⟩,⟨Z3522,(R Z7458 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4836 u96 96),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5424 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2669 52),Z5860,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3825⟩,⟨⟨Z859,(R (R Z4966 u93 93) u96 96),Z859,Z859⟩,⟨(R u102 Z1899 102),(R (R Z5516 u93 93) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2888,Z6448,Z2888,Z2888⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4307,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,Z4993,Z909,Z909⟩,⟨Z1977,(R Z5561 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z6584 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4631,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,(R Z5243 u96 96),Z1125,Z1125⟩,⟨(R u99 Z2233 99),(R Z5650 u96 96),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3351,(R (R Z7128 u28 28) u31 31),Z3351,Z3351⟩⟩,⟨⟨Z496,Z4772,Z496,Z496⟩,⟨(R Z1337 u122 122),Z5357,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2487 108),(R Z5815 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3578,(R Z7692 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z684,Z4880,Z684,Z684⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨Z2764,Z6000,Z2764,Z2764⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4391 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z5029,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),(R Z5579 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6781,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4667,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5283,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2286 108),Z5685,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩,⟨⟨Z547,Z4797,Z547,Z547⟩,⟨Z1388,Z5392,Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z5832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z7786 u31 31),Z3663,Z3663⟩⟩,⟨⟨Z758,Z4898,Z758,Z758⟩,⟨(R u99 Z1799 99),Z5485,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2825,Z6188,Z2825,Z2825⟩,Z4059⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4424 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R Z5046 u127 127),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z5617 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6860,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z4699,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1220 84),Z5305,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2339,(R Z5701 u127 127),Z2339,Z2339⟩,⟨Z3472,Z7415,Z3472,Z3472⟩⟩,⟨⟨(R u108 Z587 108),(R Z4822 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5409,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u52 Z2620 52),Z5848,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R Z4951 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1848 99),(R Z5502 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2858,Z6356,Z2858,Z2858⟩,Z4112⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4487,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1079,Z5214,Z1079,Z1079⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5634 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3304 126),(R Z7001 u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4734,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,(R Z5333 u93 93),Z1288,Z1288⟩,⟨Z2415,Z5799,Z2415,Z2415⟩,⟨Z3530,(R Z7530 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z652,Z4844,Z652,Z652⟩,⟨Z1659,(R Z5429 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2677 52),Z5864,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3837⟩,⟨⟨Z882,(R Z4972 u93 93),Z882,Z882⟩,⟨(R u102 Z1905 102),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2914,Z6476,Z2914,Z2914⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4279,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R Z4978 u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1953 102),(R Z5528 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2927 u116 116),Z6504,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z4501,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),(R Z5639 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,(R Z7044 u31 31),Z3321,Z3321⟩⟩,⟨⟨Z477,Z4743,Z477,Z477⟩,⟨Z1315,(R Z5340 u96 96),Z1315,Z1315⟩,⟨Z2438,Z5804,Z2438,Z2438⟩,⟨Z3547,(R (R Z7643 u28 28) u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u46 Z659 46),Z4868,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1694 65),(R Z5436 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,(R Z5871 u127 127),Z2732,Z2732⟩,Z3859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4324,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z938 u20 20),Z4999,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5567 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5251,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2274 108),Z5674,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,Z7173,Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4783 u127 127),Z515,Z515⟩,⟨Z1355,(R Z5362 u127 127),Z1355,Z1355⟩,⟨(R Z2504 u110 110),Z5820,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3594,(R (R Z7736 u28 28) u31 31),Z3594,Z3594⟩⟩,⟨⟨(R Z700 u110 110),Z4885,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1750 102),Z5473,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2771,Z6060,Z2771,Z2771⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4399 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z5035 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2064,(R (R Z5585 u93 93) u127 127),Z2064,Z2064⟩,⟨(R u121 Z3046 121),Z6788,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4676,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,Z5292,Z1177,Z1177⟩,⟨(R u46 Z2296 46),Z5690,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3428,(R Z7334 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4805,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1393,Z5398,Z1393,Z1393⟩,⟨Z2560,(R Z5837 u127 127),Z2560,Z2560⟩,⟨Z3722,Z7847,Z3722,Z3722⟩⟩,⟨⟨Z775,(R Z4903 u127 127),Z775,Z775⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5490,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2834,Z6248,Z2834,Z2834⟩,Z4087⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5054,Z1049,Z1049⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5622 u96 96),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3199 126),(R Z6892 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4709,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5706 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,(R (R Z7444 u28 28) u31 31),Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4829 u96 96),Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5414 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u99 Z2656 99),Z5853,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3803⟩,⟨⟨(R u65 Z845 65),Z4958,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z5507 u127 127),Z1857,Z1857⟩,⟨Z2874,Z6400,Z2874,Z2874⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4288,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z4984 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1963 102),(R Z5551 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4512 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R Z5231 u93 93),Z1108,Z1108⟩,⟨(R u108 Z2219 108),(R Z5643 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3325,(R Z7059 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z481 106),Z4747,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1320,(R Z5346 u96 96),Z1320,Z1320⟩,⟨(R (R Z2452 u79 79) u127 127),Z5808,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3566,(R Z7652 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z667 46),Z4872,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5440 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5972,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4343,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),Z5022,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2012 71),(R Z5572 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6743,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5678,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3385,Z7199,Z3385,Z3385⟩⟩,⟨⟨Z535,Z4787,Z535,Z535⟩,⟨(R Z1365 u28 28),Z5385,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z5825,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7754 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z704 u110 110),Z4889,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1754,Z5477,Z1754,Z1754⟩,⟨(R u126 Z2807 126),Z6100,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4405 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),Z5039,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z2070 102),(R Z5591 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3059 121),(R Z6840 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z386,Z4684,Z386,Z386⟩,⟨Z1196,Z5298,Z1196,Z1196⟩,⟨(R u46 Z2304 46),Z5694,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R Z7367 u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u108 Z576 108),Z4811,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1428 84),(R Z5402 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2596,Z5841,Z2596,Z2596⟩,Z3747⟩,⟨⟨Z795,Z4943,Z795,Z795⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,⟨Z2842,Z6292,Z2842,Z2842⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z5200,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2123 121),(R Z5626 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6934,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4716,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z5319,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2401,Z5791,Z2401,Z2401⟩,⟨Z3517,(R Z7452 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4833 u96 96),Z621,Z621⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5419 u93 93),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R Z2661 u116 116),Z5857,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3821⟩,⟨⟨(R u65 Z853 65),Z4963,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1883,(R (R Z5513 u93 93) u96 96),Z1883,Z1883⟩,⟨Z2878,(R Z6416 u31 31),Z2878,Z2878⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z4988 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5557 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4623,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,(R Z5238 u96 96),Z1119,Z1119⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5647 u96 96),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨(R u106 Z486 106),Z4768,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1328,(R Z5350 u96 96),Z1328,Z1328⟩,⟨(R u46 Z2458 46),Z5812,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R Z7659 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z680,Z4876,Z680,Z680⟩,⟨(R (R Z1734 u38 38) u42 42),Z5446,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2757,Z5988,Z2757,Z2757⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4375 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5026,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6771,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4663,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5279,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5682,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3412,(R Z7252 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4794,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1373,(R Z5389 u127 127),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z5829,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7771 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),Z4895,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1758 106),Z5481,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6148,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4043⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4415 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5043,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2076,(R Z5595 u96 96),Z2076,Z2076⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6851 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4691 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),(R Z5302 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2332,Z5698,Z2332,Z2332⟩,⟨Z3458,(R Z7402 u31 31),Z3458,Z3458⟩⟩,⟨⟨Z583,(R Z4819 u93 93),Z583,Z583⟩,⟨(R u84 Z1440 84),Z5406,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2611 u122 122),Z5845,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3756⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4947,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u52 Z1837 52),(R Z5498 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2854,Z6328,Z2854,Z2854⟩,Z4104⟩⟩,⟨⟨⟨Z247,Z4480,Z247,Z247⟩,⟨(R Z1075 u93 93),(R Z5207 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5631 u96 96) u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6982 u28 28),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z452,(R Z4727 u127 127),Z452,Z452⟩,⟨(R u121 Z1276 121),Z5324,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,Z5796,Z2407,Z2407⟩,⟨Z3524,(R Z7460 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4837 u96 96) u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5425 u93 93),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2671 52),(R Z5861 u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3830⟩,⟨⟨Z864,(R Z4967 u93 93),Z864,Z864⟩,⟨(R u102 Z1900 102),(R (R Z5517 u93 93) u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u52 Z2897 52),Z6452,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4308,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z4994,Z915,Z915⟩,⟨(R u7 Z1981 7),(R Z5563 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z6592 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R Z5244 u96 96),Z1126,Z1126⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5651 u96 96) u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3352,(R Z7132 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z499,Z4775,Z499,Z499⟩,⟨(R Z1338 u122 122),Z5358,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2489,(R Z5816 u127 127),Z2489,Z2489⟩,⟨Z3579,(R Z7699 u31 31),Z3579,Z3579⟩⟩,⟨⟨Z686,Z4881,Z686,Z686⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5450,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2766,Z6008,Z2766,Z2766⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4393 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z5030,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,(R (R Z5580 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6782,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5285,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2287 108),(R Z5686 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3422,(R Z7297 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4798 u127 127),Z548,Z548⟩,⟨Z1389,Z5394,Z1389,Z1389⟩,⟨(R u121 Z2548 121),Z5833,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R Z7788 u31 31),Z3665,Z3665⟩⟩,⟨⟨Z764,Z4899,Z764,Z764⟩,⟨(R u99 Z1803 99),Z5486,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2826,Z6192,Z2826,Z2826⟩,Z4060⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4435 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1025,Z5048,Z1025,Z1025⟩,⟨(R u57 Z2097 57),(R Z5618 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6869,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4700,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5306 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u110 110),Z5702,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3488,(R Z7424 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z589,(R Z4823 u93 93),Z589,Z589⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5410,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2626,(R Z5849 u127 127),Z2626,Z2626⟩,Z3778⟩,⟨⟨(R u1 Z817 1),(R Z4952 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5503,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2863,Z6360,Z2863,Z2863⟩,Z4113⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4488,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5635 u96 96),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7003 u31 31),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u106 Z470 106),Z4735,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5334 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z5800,Z2418,Z2418⟩,⟨Z3531,(R Z7531 u31 31),Z3531,Z3531⟩⟩,⟨⟨Z653,Z4845,Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5430 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2678 52),Z5866,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3840⟩,⟨⟨Z884,(R Z4973 u93 93),Z884,Z884⟩,⟨Z1909,(R Z5523 u93 93),Z1909,Z1909⟩,⟨Z2920,Z6484,Z2920,Z2920⟩,(R Z4251 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32801 ok32801)
