import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s26985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98962489376779) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 8412616112101741101100) (lf 12148056197) (lf 12148056197)) (node (lf 114362699776136) (lf 1117019159478976608) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781975) (lf 114362363281476) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 1026926277485690944) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 8043744285419708792884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (lf 3162391)) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571364) (lf 136347495694390) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7181459523) (lf 87970996813846) (lf 7181459523) (lf 7181459523)) (lf 3162443)) (node (node (lf 103364831690892) (lf 981902372551442456) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691389089) (lf 1116998268757999680) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856929895) (lf 999900283084193824) (lf 62129856929895) (lf 62129856929895)) (lf 9060483083))) (node (node (node (lf 1335435) (lf 102263641554998) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 1026915279752134700) (lf 11879637157) (lf 11879637157)) (node (lf 13624713357) (lf 6493920521460625080328) (lf 13624713357) (lf 13624713357)) (lf 17248936127)) (node (node (lf 1187979) (lf 1080973870792310856) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1080962874132398132) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 7453178237092054122508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863)) (node (node (lf 1482901) (lf 1026915279751708696) (lf 1482901) (lf 1482901)) (node (lf 1414164371814629418) (lf 7896107285733515526202) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848296484) (lf 855785094336987158) (lf 195719848296484) (lf 195719848296484)) (lf 3514795)) (node (node (lf 12819095707) (lf 1035953265466703896) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 9150548940839411433544) (lf 5570601027) (lf 5570601027)) (node (lf 16040943791) (lf 93469494558756) (lf 16040943791) (lf 16040943791)) (lf 6442647563))) (node (node (node (lf 10000343173) (lf 125353654517814) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 1026919677798301748) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 6493974564656153624584) (lf 6375989323) (lf 6375989323)) (lf 17248952513)) (node (node (lf 1140957193) (lf 1035947770123173978) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1026922976333217846) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 828744804740546580) (lf 122610245066955) (lf 122610245066955)) (lf 3522869)) (node (node (lf 117658348609670) (lf 1116991671687872536) (lf 117658348609670) (lf 117658348609670)) (node (lf 1548475) (lf 1053944574500405306) (lf 1548475) (lf 1548475)) (node (lf 135255434215590) (lf 6272613645666841002010) (lf 135255434215590) (lf 135255434215590)) (lf 3309935)) (node (node (lf 12953329809) (lf 8633886968994110799916) (lf 12953329809) (lf 12953329809)) (node (lf 13490495683) (lf 8855419057754612645974) (lf 13490495683) (lf 13490495683)) (node (lf 1153054011731837136) (lf 909818389160575014) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 900814492802809900))) (node (node (node (lf 1368199) (lf 1026922978682372154) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 7896071253637961613364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 792708305905909768) (lf 53331750363153) (lf 53331750363153)) (lf 3293449)) (node (node (lf 14026940553) (lf 131950455947360) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 1117002666804314166) (lf 12148170915) (lf 12148170915)) (node (lf 14967070935) (lf 96766955749396) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 14698111123) (lf 1080966172666970136) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405471) (lf 9150485886046581620800) (lf 106115691405471) (lf 106115691405471)) (node (lf 1071986469458690250) (lf 7453340374375221149722) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408249)) (node (node (lf 1351717) (lf 8412553061706957799468) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1117012562409160794) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859795) (lf 12752191550) (lf 1859795) (lf 1859795)) (lf 837768490630152203)))) (node (node (node (node (lf 286731) (lf 1035926879402246196) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 963864884700430380) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537163) (lf 9150621013826612281444) (lf 14698537163) (lf 14698537163)) (node (lf 25233924214) (lf 999910174259494982) (lf 25233924214) (lf 25233924214))) (node (node (lf 1206973497100812292) (lf 1053947875249963072) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 8634040095779488186420) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 6051207673089068548108) (lf 14430134419) (lf 14430134419)) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 1117021359509012586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 1117018059967332406) (lf 34638307680295) (lf 34638307680295)) (node (lf 15369789603) (lf 828752501456273430) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 2214846487) (lf 1053959967663112216) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 9150611986836148224064) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856897071) (lf 7674728328156437577760) (lf 62129856897071) (lf 62129856897071)) (lf 98965106622488))) (node (node (node (lf 7158066364012550996100) (lf 105557411676171) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 8634103141776224976940) (lf 12416508041) (lf 12416508041)) (node (lf 15906513037) (lf 81372987424776) (lf 15906513037) (lf 15906513037)) (lf 16577716415)) (node (node (lf 1695889) (lf 117656804655190) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 7010501415318493364236) (lf 14967038103) (lf 14967038103)) (lf 3440941)) (node (node (lf 47830433718291) (lf 1116987273641295896) (lf 47830433718291) (lf 47830433718291)) (node (lf 11584834533905444192282) (lf 8633977048683239768122) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1062975421309026468) (lf 999900282413105174) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424613)) (node (node (lf 14966841503) (lf 1053968763756265496) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8634058121173113978952) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 936849888569327652) (lf 1974385) (lf 1974385)) (lf 128651921014808))) (node (node (node (lf 13221601413) (lf 128649974431755) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1116991671687888948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 87970057289736) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 2214731785) (lf 1117012562409111559) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 981890277923356726) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489244826) (lf 6493974571253223391252) (lf 122060489244826) (lf 122060489244826)) (lf 3522871)) (node (node (lf 18143619751945) (lf 6442893336) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 9150611983537613340730) (lf 12685058221) (lf 12685058221)) (node (lf 61030076801099) (lf 6493992588950267789338) (lf 61030076801099) (lf 61030076801099)) (lf 3441009)) (node (node (lf 2886000675) (lf 864785690750533676) (lf 2886000675) (lf 2886000675)) (node (lf 1646789) (lf 1053959967663194198) (lf 1646789) (lf 1646789)) (node (lf 1153054011731607728) (lf 96768432144426) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 981879286095626284))) (node (node (node (lf 9740205138888510980100) (lf 1053944576446644282) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8486367063997741006900) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948553) (lf 101164197134344) (lf 16174948553) (lf 16174948553)) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 136348770959456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 837768498751226002) (lf 1035945568885194806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14967038159) (lf 999900282278887444) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 10805797013) (lf 105559559241752) (lf 10805797013) (lf 10805797013)) (node (lf 12819325103) (lf 8486466149786613104704) (lf 12819325103) (lf 12819325103)) (node (lf 1071985919098699946) (lf 114359544709146) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506553)) (node (node (lf 29140078338053) (lf 9150422824656682041388) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 9150612001129799385178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 111063023042630) (lf 2023543) (lf 2023543)) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053941275965161483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8855401020266358947884) (lf 56628540137507) (lf 56628540137507)) (node (lf 15772377291) (lf 9150639029324633423974) (lf 15772377291) (lf 15772377291)) (node (lf 2105581) (lf 15972810822) (lf 2105581) (lf 2105581))) (node (node (lf 1187981) (lf 1116998268757737483) (lf 1187981) (lf 1187981)) (node (lf 7449600047) (lf 8412697181293080428596) (lf 7449600047) (lf 7449600047)) (node (lf 1728661) (lf 675616914617319436) (lf 1728661) (lf 1728661)) (lf 3244315)) (node (node (lf 10182836929063844724740) (lf 1117024657037197323) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 1117021358502264886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442819) (lf 747680006213517334) (lf 15772442819) (lf 15772442819)) (lf 3424599)) (node (node (lf 4228112407) (lf 1053962166686400536) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 9150639008433912496192) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175194347) (lf 111061412429856) (lf 16175194347) (lf 16175194347)) (lf 102263909990424))) (node (node (node (lf 4630585349) (lf 119852807667719) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 9150638997438796218412) (lf 12416589961) (lf 12416589961)) (node (lf 129756332376204) (lf 828744803935240200) (lf 129756332376204) (lf 129756332376204)) (lf 140753998954686)) (node (node (lf 1302663) (lf 1035945568885194763) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 9150620987438333214772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711868617) (lf 7010555458514021908492) (lf 16711868617) (lf 16711868617)) (lf 3211569)) (node (node (lf 47832446984211) (lf 900818886352863256) (lf 47832446984211) (lf 47832446984211)) (node (lf 102816351084699) (lf 8412679170193105797178) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808136231) (lf 882787995034877974) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 35736342700049) (lf 810742494550982700) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 1035937872303882312) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792661942320) (lf 765703200816054310) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 136348770959384))) (node (node (node (lf 7231862348606289805445) (lf 136348502523958) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 8043618184630142189620) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 738665110377365512) (lf 14966972619) (lf 14966972619)) (lf 3482023)) (node (node (lf 5436088337) (lf 125351037239303) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 1053947873035026486) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826911) (lf 87970862596116) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 1261025489527668744) (lf 864793387331960856) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738356244535) (lf 9150666026733141884986) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545428901930) (lf 6494019610548032061466) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539313)) (node (node (lf 12013838499) (lf 94564442882092) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 9150611998930776129622) (lf 13490495621) (lf 13490495621)) (node (lf 974899) (lf 7674755355251759988778) (lf 974899) (lf 974899)) (lf 1035922479140667403))) (node (node (node (lf 900799099506311300) (lf 900825487650652224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 7896107282434980642868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 855758700689211400) (lf 1728595) (lf 1728595)) (lf 3211535)) (node (node (lf 3422724115) (lf 1053967664244621323) (lf 3422724115) (lf 3422724115)) (node (lf 169328347856916) (lf 1026940568519524406) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338081) (lf 114359142055956) (lf 6510338081) (lf 6510338081)) (lf 3162439)) (node (node (lf 12684845205) (lf 1116998268757737496) (lf 12684845205) (lf 12684845205)) (node (lf 35738356162593) (lf 981890278326222912) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726061) (lf 828753601639006240) (lf 15906726061) (lf 15906726061)) (lf 3416479)) (node (node (lf 11611185315) (lf 864785692898099244) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 8855491117547673960538) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798679) (lf 13960151120) (lf 7986798679) (lf 7986798679)) (lf 963869285364187188)))) (node (node (node (node (lf 1335429) (lf 1080962875944468532) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 8486484153190006341676) (lf 11745419427) (lf 11745419427)) (node (lf 14027415749) (lf 6272523563778688778248) (lf 14027415749) (lf 14027415749)) (node (lf 17249001711) (lf 130855843250256) (lf 17249001711) (lf 17249001711))) (node (node (lf 11610988677) (lf 109960223260744) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 9150566944242804670516) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 6272586616372495335436) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 1220755) (lf 900814488306286616) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 8043645209526441345082) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542276) (lf 765694404723032086) (lf 195719848542276) (lf 195719848542276)) (lf 3277151)) (node (node (lf 10805829783) (lf 126450683084824) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 8412679177889687191624) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175194319) (lf 747687702794911780) (lf 16175194319) (lf 16175194319)) (lf 117656804573208))) (node (node (node (lf 2483200005) (lf 9060483126) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 900818886352879668) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 82472499068936) (lf 5436465223) (lf 5436465223)) (lf 2105585)) (node (node (lf 1695903) (lf 1026940568519524359) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 864793387331960886) (lf 12953460911) (lf 12953460911)) (node (lf 6107586635) (lf 107761535320076) (lf 6107586635) (lf 6107586635)) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 1026919677798285336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 8855419042361449857082) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135805726941351) (lf 111060741341206) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 10625612834976808763408) (lf 7896017206044386557996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530236715013) (lf 9150611991234194735176) (lf 55530236715013) (lf 55530236715013)) (node (lf 141303419363537) (lf 999900283486847014) (lf 141303419363537) (lf 141303419363537)) (lf 94561624227851))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 8633913994989921583156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 91268592222216) (lf 53331750412361) (lf 53331750412361)) (lf 3178761)) (node (node (lf 11879456909) (lf 126452897726560) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 981894675969933366) (lf 3959857203) (lf 3959857203)) (node (lf 52232909938767) (lf 91269397528596) (lf 52232909938767) (lf 52232909938767)) (lf 3350935)) (node (node (lf 10671579283) (lf 102261024309272) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 8412616123096857378880) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407411962059) (lf 8191120065332397817882) (lf 131407411962059) (lf 131407411962059)) (lf 3506547)) (node (node (lf 15235080355) (lf 1116987273641377836) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 1026940568519573594) (lf 15369543813) (lf 15369543813)) (node (lf 1666396739890462770) (lf 107763951239216) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987274916986924))) (node (node (node (lf 352267) (lf 105562176749632) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 8486403092794760036404) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586627) (lf 909801896486158344) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1117012562409111606) (lf 101716973740181) (lf 101716973740181)) (node (lf 1859683) (lf 828750302432985110) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 12684894349) (lf 1035937872303685656) (lf 12684894349) (lf 12684894349)) (node (lf 1441187619047604256) (lf 8855419045659984740416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941733) (lf 96767761055776) (lf 1941733) (lf 1941733)) (lf 102263641554955)) (node (node (lf 125906229436579) (lf 9150449846254446313516) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1053967664244621408) (lf 14027399365) (lf 14027399365)) (node (lf 16712130791) (lf 12751257662) (lf 16712130791) (lf 16712130791)) (lf 981883680853491723))))) (node (node (node (node (node (lf 155653) (lf 98965375418420) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 8855337969871575646252) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1080992560946430048) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 963869282746941492) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 122054918258696) (lf 1728659) (lf 1728659)) (lf 3211543)) (node (node (lf 14161207443) (lf 1117019159478976523) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571348) (lf 1035953265466703926) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15504023779) (lf 6125057705276382412822) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 103364428988556) (lf 117654187327512) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691323553) (lf 8486529200181396406336) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929871) (lf 12349341728) (lf 62129856929871) (lf 62129856929871)) (lf 126452897726475))) (node (node (node (lf 1335443) (lf 102258474139659) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 1035922479141093420) (lf 12416508069) (lf 12416508069)) (node (lf 15906463885) (lf 828743704423596040) (lf 15906463885) (lf 15906463885)) (lf 17248805055)) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1116991671688233012) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 8781343810401557757964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195179)) (node (node (lf 12147925125) (lf 1035922479140667416) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814629402) (lf 8043681238323460374586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 129757741859012) (lf 882806692101259286) (lf 129757741859012) (lf 129757741859012)) (lf 3539297)) (node (node (lf 14966579355) (lf 1053967664244621336) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 981894676372734024) (lf 5033746499) (lf 5033746499)) (node (lf 16040911055) (lf 828759099465662500) (lf 16040911055) (lf 16040911055)) (lf 9328918552))) (node (node (node (lf 13221568645) (lf 126452897726518) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1035926877187260468) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (lf 3162371)) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1053944574500094006) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 8191029990041315360788) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 18143619768341) (lf 102258474139672) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 1116994970223116346) (lf 12953559221) (lf 12953559221)) (node (lf 135255904018598) (lf 7453205266386399789082) (lf 135255904018598) (lf 135255904018598)) (lf 3342703)) (node (node (lf 105563922088080) (lf 8855247897879028072492) (lf 105563922088080) (lf 105563922088080)) (node (lf 125907571876035) (lf 9150566962934502342742) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153054011731837104) (lf 11140644902) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 963864887317676076))) (node (node (node (lf 1122313) (lf 1026922976333217803) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8043645206227906461748) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 96766150443016) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3326217)) (node (node (lf 11879587985) (lf 131948912312331) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 981902372551442486) (lf 12148170899) (lf 12148170899)) (node (lf 122610245099679) (lf 855785094202769428) (lf 122610245099679) (lf 122610245099679)) (lf 3506497)) (node (node (lf 14698373275) (lf 1116994970222805016) (lf 14698373275) (lf 14698373275)) (node (lf 12953575611) (lf 8043744292016778559552) (lf 12953575611) (lf 12953575611)) (node (lf 1071986469458690218) (lf 107762474844186) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424633)) (node (node (lf 29140078338083) (lf 8486340038001930223660) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687883331) (lf 8486529214475047567450) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859763) (lf 1071961177267748926) (lf 1859763) (lf 1859763)) (lf 837768496066019380)))) (node (node (node (node (lf 286739) (lf 1035926877187244043) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 8412679162496524402732) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 8855491123045232099428) (lf 15772278987) (lf 15772278987)) (node (lf 3080313) (lf 13556596806) (lf 3080313) (lf 3080313))) (node (node (lf 9887652990688889487364) (lf 1080969472745799744) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 8855401024664405458996) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 6272568601973985820684) (lf 14698569923) (lf 14698569923)) (lf 3424537)) (node (node (lf 1220629) (lf 1117021358502264843) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1053968763756265526) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772475619) (lf 738672806958759958) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 4228128799) (lf 119853210615832) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 8634112159970596012096) (lf 106115288670369) (lf 106115288670369)) (node (lf 110620845065368920025317422) (lf 107762877497376) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98965375057944))) (node (node (node (lf 872488965) (lf 109960223064118) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 8855464070661142249516) (lf 12416589989) (lf 12416589989)) (node (lf 15906414733) (lf 5903633718300100444168) (lf 15906414733) (lf 15906414733)) (lf 16040845503)) (node (node (lf 1302667) (lf 1026938371845161046) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 9150611980239078457396) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 90169349013516) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457325)) (node (node (lf 30238650343447) (lf 98959670804504) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276715) (lf 8855337977568157040698) (lf 105015911276715) (lf 105015911276715)) (node (lf 129757741613220) (lf 12349259798) (lf 129757741613220) (lf 129757741613220)) (lf 3457381)) (node (node (lf 1318945) (lf 1080992560946429976) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8855419050058031251528) (lf 14161584323) (lf 14161584323)) (node (lf 62129856716849) (lf 12349374500) (lf 62129856716849) (lf 62129856716849)) (lf 131950455947288))) (node (node (node (lf 11074183301) (lf 128652189450294) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 7084387492795500675124) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 6272631650169745866760) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 3288473609) (lf 1117012563415990362) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 105559559241782) (lf 12953460881) (lf 12953460881)) (node (lf 122060489179290) (lf 828750302298767380) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 1261025489527685140) (lf 125351036895256) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548469) (lf 8634112156672061128762) (lf 1548469) (lf 1548469)) (node (lf 61030076604459) (lf 738675005982015514) (lf 61030076604459) (lf 61030076604459)) (lf 3457393)) (node (node (lf 3422871587) (lf 900814488306368556) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 1080981565830070358) (lf 15369576645) (lf 15369576645)) (node (lf 1153054011597390000) (lf 12349423658) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 94564442800139))) (node (node (node (lf 9731907717) (lf 1080966174210916410) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 8633941016587685855284) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399313) (lf 936849886690279432) (lf 14027399313) (lf 14027399313)) (lf 3293453)) (node (node (lf 1204243) (lf 1035953267681312868) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1053959967663112246) (lf 1482805) (lf 1482805)) (node (lf 14967038111) (lf 107762072190996) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 10805797005) (lf 1026926274868150296) (lf 10805797005) (lf 10805797005)) (node (lf 12819325087) (lf 8634040102376557953088) (lf 12819325087) (lf 12819325087)) (node (lf 16175177963) (lf 122056126218266) (lf 16175177963) (lf 16175177963)) (lf 3539321)) (node (node (lf 55528894341157) (lf 7379562415175108132908) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8634112174264247173210) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 122058139484230) (lf 8121147495) (lf 8121147495)) (lf 900818890580885556)))) (node (node (node (node (lf 1106053) (lf 1053941278180196404) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 9150548925446248644652) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 9150666050922397696102) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105533) (lf 8191291228506517274698) (lf 2105533) (lf 2105533))) (node (node (lf 11611021453) (lf 963880280480464968) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 8486484157588052852788) (lf 11879702699) (lf 11879702699)) (node (lf 14161584277) (lf 82472767504396) (lf 14161584277) (lf 14161584277)) (lf 3244321)) (node (node (lf 1243006692703223812) (lf 810742494416699416) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11437512780695877238806) (lf 1117024657037197366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442787) (lf 91269531746326) (lf 15772442787) (lf 15772442787)) (lf 3490135)) (node (node (lf 6375596055) (lf 1080983764853276696) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 9150666030031676768320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192090831) (lf 114359947362336) (lf 132507192090831) (lf 132507192090831)) (lf 105562176487448))) (node (node (node (lf 1409392645) (lf 119855827861558) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 9150666019036560490540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129755929673868) (lf 675614715594063880) (lf 129755929673868) (lf 129755929673868)) (lf 140753462083774)) (node (node (lf 1433735) (lf 1080981567373705302) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678096) (lf 8855491096656953032756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2040009) (lf 96766418878476) (lf 2040009) (lf 2040009)) (lf 3260721)) (node (node (lf 84022336846697872777953286) (lf 963869282075574296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221098) (lf 8486466146488078221370) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13208400242012121219142) (lf 107762206408726) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383)) (node (node (lf 53328528744465) (lf 6862999537914772619308) (lf 53328528744465) (lf 53328528744465)) (node (lf 1017928978064244931) (lf 1053952271081799752) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 202317723467824) (lf 855785095410728998) (lf 202317723467824) (lf 202317723467824)) (lf 810742499986800684))) (node (node (node (lf 1105927) (lf 136347495350283) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 837768493180338228) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 90169080578056) (lf 16040714443) (lf 16040714443)) (lf 3514795)) (node (node (lf 5436219409) (lf 125353386082400) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 1080969471201902646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034775) (lf 6272631656766815633428) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 1269787) (lf 900822184887795736) (lf 1269787) (lf 1269787)) (node (lf 35738356244527) (lf 7896107289032050409536) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630361895557480490) (lf 7010528444612839030810) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091)) (node (node (lf 15235063971) (lf 1026915279751790636) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8855473100950141190230) (lf 125907571875973) (lf 125907571875973)) (node (lf 811091) (lf 111062083518506) (lf 811091) (lf 811091)) (lf 1053936877918584843))) (node (node (node (lf 1138699) (lf 900825487919087680) (lf 1138699) (lf 1138699)) (node (lf 1351106279510409228) (lf 8043681235024925491252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 104462731952136) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 1812127763) (lf 1080989263955099748) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1035947767908483126) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 130851816718356) (lf 53332689952801) (lf 53332689952801)) (lf 3211591)) (node (node (lf 12684845197) (lf 981894675969933336) (lf 12684845197) (lf 12684845197)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175177957) (lf 91270202834976) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 12148056227) (lf 8412580083304722071596) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 9150639022727563657306) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 14899675230) (lf 7986798647) (lf 7986798647)) (lf 963869282075574283)))) (node (node (node (node (lf 1597573) (lf 1116991672695062580) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 8634058105779951190060) (lf 15503515811) (lf 15503515811)) (node (lf 15906513099) (lf 6493884492663606050824) (lf 15906513099) (lf 15906513099)) (node (lf 17249001695) (lf 130856782774366) (lf 17249001695) (lf 17249001695))) (node (node (lf 1417357) (lf 1026930675263766600) (lf 1417357) (lf 1417357)) (node (lf 11745452199) (lf 1026919677798645812) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 6493947545257412608012) (lf 52232641470535) (lf 52232641470535)) (lf 3211559)) (node (node (lf 12147925139) (lf 963864884028997656) (lf 12147925139) (lf 12147925139)) (node (lf 136352328261812) (lf 8412580091001303466042) (lf 136352328261812) (lf 136352328261812)) (node (lf 195719848542244) (lf 7453250300183650320406) (lf 195719848542244) (lf 195719848542244)) (lf 3318163)) (node (node (lf 12819112095) (lf 128649974775832) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8486466154184659615816) (lf 1597507) (lf 1597507)) (node (lf 16175194287) (lf 828755800930730020) (lf 16175194287) (lf 16175194287)) (lf 119855827861528))) (node (node (node (lf 4630683653) (lf 9328918582) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 963869282075590708) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 693629114103578632) (lf 6376005711) (lf 6376005711)) (lf 2105537)) (node (node (lf 1695919) (lf 1026940570868416602) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 900822184887795766) (lf 16174686383) (lf 16174686383)) (node (lf 6107521051) (lf 9395814412) (lf 6107521051) (lf 6107521051)) (lf 3424565)) (node (node (lf 86871553228934) (lf 1035926877187244056) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559227) (lf 9150566947541339553850) (lf 12953559227) (lf 12953559227)) (node (lf 135255904018658) (lf 114359276273686) (lf 135255904018658) (lf 135255904018658)) (lf 3457387)) (node (node (lf 10625756950164884619280) (lf 8043591158634331406380) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1459205866317692932) (lf 9150666034429723279432) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132507191877809) (lf 12349390886) (lf 132507191877809) (lf 132507191877809)) (lf 837764097751072812))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 8855274923874838855732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434569) (lf 6494019600652427411464) (lf 62127843434569) (lf 62127843434569)) (lf 3211529)) (node (node (lf 14026940557) (lf 126450683084811) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 109957605818422) (lf 3959873587) (lf 3959873587)) (node (lf 52232909938719) (lf 6494019607249497178132) (lf 52232909938719) (lf 52232909938719)) (lf 3375425)) (node (node (lf 12550660251) (lf 1026922976333217816) (lf 12550660251) (lf 12550660251)) (node (lf 11732417495893935505438) (lf 8486403099391829803072) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407411962027) (lf 7453277323980437848090) (lf 131407411962027) (lf 131407411962027)) (lf 3539315)) (node (node (lf 12013887651) (lf 7379535393577343860780) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 1035947767908532314) (lf 15369543813) (lf 15369543813)) (node (lf 2023651) (lf 11811733552) (lf 2023651) (lf 2023651)) (lf 98965106638900))) (node (node (node (lf 614411) (lf 105559559241739) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 8633977045384704884788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 936823494653034504) (lf 6107586579) (lf 6107586579)) (lf 3195157)) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 125351037239350) (lf 103916265447589) (lf 103916265447589)) (node (lf 6913040483) (lf 7231844335302459260950) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 12684796045) (lf 1053952271081603096) (lf 12684796045) (lf 12684796045)) (node (lf 175926222913568) (lf 9150566950839874437184) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676909) (lf 882806692772347936) (lf 15906676909) (lf 15906676909)) (lf 105562176487435)) (node (node (lf 12148121765) (lf 7896107278036934131756) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 1080989262411497568) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130775) (lf 114361960628286) (lf 16712130775) (lf 16712130775)) (lf 981883684142137396))))) (node (node (node (node (node (lf 286725) (lf 1026919680147488820) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 9150485875051465343020) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500754599946) (lf 1117021358502264928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 25233924214) (lf 130855037943876) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155085) (lf 1035933474257109003) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8412679166894570913844) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 130851011411976) (lf 14698602707) (lf 14698602707)) (lf 3227927)) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 1053967664244621366) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15772459235) (lf 6272631657866327261206) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 103364831641740) (lf 1026938369496236056) (lf 103364831641740) (lf 103364831641740)) (node (lf 141300197744817) (lf 8634103152771341254720) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856929839) (lf 104464342564896) (lf 62129856929839) (lf 62129856929839)) (lf 94567060045848))) (node (node (node (lf 1597587) (lf 102263909990454) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 1053936877919010860) (lf 12416589991) (lf 12416589991)) (node (lf 15906513093) (lf 666607516339306504) (lf 15906513093) (lf 15906513093)) (lf 16577847519)) (node (node (lf 1302673) (lf 1117002668079775816) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8486529193584326639668) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419007622332438) (lf 87970325725196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309867)) (node (node (lf 1237015) (lf 1053936877918584856) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 900822186498523194) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 129757741858980) (lf 101165136658454) (lf 129757741858980) (lf 129757741858980)) (lf 3375461)) (node (node (lf 12819095703) (lf 1080989262411497496) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 8412697192288196706376) (lf 5570617411) (lf 5570617411)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023)) (lf 125353386082328))) (node (node (node (lf 10000375941) (lf 126450682740747) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1053941275965177908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 720650711867850760) (lf 6375989319) (lf 6375989319)) (lf 3187075)) (node (node (lf 3288473613) (lf 1053962168632688730) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1116994970222805046) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 82473304375316) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 13745439023113) (lf 109955995058200) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 8634103149472806371386) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720846502) (lf 87971265249306) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375473)) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 1026938369496318038) (lf 1614019) (lf 1614019)) (node (lf 1085498367919390896) (lf 1071947978161831974) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981879285827190828))) (node (node (node (lf 9739988966106397196292) (lf 1035930177937129530) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 864790090944610356) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 855785093397463048) (lf 14027448521) (lf 14027448521)) (lf 3178765)) (node (node (lf 14027071633) (lf 136348502524000) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 117654187327542) (lf 12550824099) (lf 12550824099)) (node (lf 14967070927) (lf 101165002440724) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 120409073868947) (lf 900825483422728216) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 963875879816708160) (lf 12953575599) (lf 12953575599)) (node (lf 1071986469458493610) (lf 10335338522) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3449251)) (node (node (lf 55528357404707) (lf 8633913990591875072044) (lf 55528357404707) (lf 55528357404707)) (node (lf 98530627489893313900199942) (lf 8634103167064992415834) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 107764488126532) (lf 1728691) (lf 1728691)) (lf 864790088797028359)))) (node (node (node (node (lf 548883) (lf 1053941275965161479) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 8486466138791496826924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 9150639028225121796196) (lf 14698504387) (lf 14698504387)) (node (lf 17249018041) (lf 13959299142) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940485) (lf 1116998268757737479) (lf 9731940485) (lf 9731940485)) (node (lf 4228243495) (lf 9150548929844295155764) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 6493929530858903093260) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 29138736029715) (lf 1117021359777448042) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 1117019159478976566) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 90170020102166) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 2080595991) (lf 1026940568519524376) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 9150620994035402981440) (lf 141300197695665) (lf 141300197695665)) (node (lf 13503516619794991923246) (lf 936836688792567840) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060139032))) (node (node (node (lf 1409359877) (lf 117656804573238) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 9150611975841031946284) (lf 11879620745) (lf 11879620745)) (node (lf 129756332376260) (lf 6124994647185017716744) (lf 129756332376260) (lf 129756332376260)) (lf 140753999085790)) (node (node (lf 1433739) (lf 1026938369496236043) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8634112153373526245428) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761481) (lf 7453250294686092181516) (lf 1761481) (lf 1761481)) (lf 3522861)) (node (node (lf 47830836387863) (lf 837768490630152216) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911276699) (lf 9150485882748046737466) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 1071957876451164182) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 35736342749209) (lf 1117021358502264856) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235326147) (lf 9150566955237920948296) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713616) (lf 7674728330355460833316) (lf 202317723713616) (lf 202317723713616)) (lf 131950724382744))) (node (node (node (lf 13221666949) (lf 131950455947318) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 7379535397975390371892) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 6493992579054663139336) (lf 14966989007) (lf 14966989007)) (lf 3350935)) (node (node (lf 5435957257) (lf 1117012562409111563) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 1026926274868150326) (lf 16174817457) (lf 16174817457)) (node (lf 120410617757850) (lf 7010483405318030360596) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 1261021641035644936) (lf 128649974431768) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548461) (lf 9150620990736868098106) (lf 1548461) (lf 1548461)) (node (lf 1630363545429098570) (lf 7453223280784909303834) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023)) (node (node (lf 6644097059) (lf 963864884029079596) (lf 6644097059) (lf 6644097059)) (node (lf 13490495621) (lf 1117010363385905238) (lf 13490495621) (lf 13490495621)) (node (lf 974947) (lf 11409080362) (lf 974947) (lf 974947)) (lf 94567328907308))) (node (node (node (lf 13490004101) (lf 1080966172666970123) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510458404) (lf 8855301945472603127860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948497) (lf 999900281473581064) (lf 16174948497) (lf 16174948497)) (lf 3326221)) (node (node (lf 1543675923) (lf 1035953265466703883) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1117010363385823286) (lf 29140480991253) (lf 29140480991253)) (node (lf 1004422578034032798) (lf 9932685332) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293509)) (node (node (lf 12684894363) (lf 1035933474257109016) (lf 12684894363) (lf 12684894363)) (node (lf 864796144299262110) (lf 8855401031261475225664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15906726117) (lf 828752502127362080) (lf 15906726117) (lf 15906726117)) (lf 3187075)) (node (node (lf 55528357404677) (lf 7896071249239915102252) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 8855473103149164445786) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 1507398) (lf 8121147479) (lf 8121147479)) (lf 900818886352863243)))) (node (node (node (node (lf 1138821) (lf 1080962875676033076) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 981879283209945132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 9150666053121420951658) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941693) (lf 114362765934666) (lf 1941693) (lf 1941693))) (node (node (lf 11610988677) (lf 963880280748900424) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 8634058110177997701172) (lf 11879702695) (lf 11879702695)) (node (lf 1613973) (lf 6051225687487578062860) (lf 1613973) (lf 1613973)) (lf 3277089)) (node (node (lf 1243022085866012676) (lf 837764092583575576) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526453) (lf 7379562422871689527354) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 8781397859094644441110) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987)) (node (node (lf 6375858207) (lf 1117012562409111576) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 8043744296414825070664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090799) (lf 122056528871456) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064088))) (node (node (node (lf 2483134469) (lf 119852807667723) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 837768490630168628) (lf 101166882275492) (lf 101166882275492)) (node (lf 129756332327052) (lf 7674521149379438624776) (lf 129756332327052) (lf 129756332327052)) (lf 135255903944894)) (node (node (lf 1695879) (lf 1117010364392734806) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 9150639001836842729524) (lf 11879702701) (lf 11879702701)) (node (lf 16644751560) (lf 12349177868) (lf 16644751560) (lf 16644751560)) (lf 3309873)) (node (node (lf 84023517438318590189256710) (lf 981883680853491736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855787295844221082) (lf 8412697184591615311930) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400238163494748198) (lf 936831191234428950) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359083)) (node (node (lf 53330676293657) (lf 7084360466799689891884) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1080973869248675912) (lf 1613893) (lf 1613893)) (node (lf 132507192107217) (lf 101166210400294) (lf 132507192107217) (lf 132507192107217)) (lf 810742494416699403))) (node (node (node (lf 73735) (lf 900822189115768890) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 8412553066105004310580) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 828753600028393480) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 9731940489) (lf 125351037239307) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1116998268757737526) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 6493992585651732906004) (lf 53332690001999) (lf 53332690001999)) (lf 3244351)) (node (node (lf 50031738740763) (lf 963872580610506776) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 8043681241621995257920) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407546245323) (lf 7453250302382673575962) (lf 131407546245323) (lf 131407546245323)) (lf 3391859)) (node (node (lf 11476983971) (lf 1053936877918666796) (lf 11476983971) (lf 11476983971)) (node (lf 1876165) (lf 9150621006130030886998) (lf 1876165) (lf 1876165)) (node (lf 811059) (lf 12349472816) (lf 811059) (lf 811059)) (lf 1116987274648551468))) (node (node (node (lf 106507) (lf 963875882433953856) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 900818887963639860) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 882780298453483528) (lf 5839151171) (lf 5839151171)) (lf 3260687)) (node (node (lf 5570256915) (lf 1080989262411497483) (lf 5570256915) (lf 5570256915)) (node (lf 169328347742228) (lf 1053962166686400566) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510223393) (lf 84672461881366) (lf 6510223393) (lf 6510223393)) (lf 3227975)) (node (node (lf 10805747853) (lf 109957605818392) (lf 10805747853) (lf 10805747853)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974509) (lf 7453250305681208459296) (lf 1974509) (lf 1974509)) (lf 9059893259)) (node (node (lf 15369281699) (lf 8633941012189639344172) (lf 15369281699) (lf 15369281699)) (node (lf 1477224663142154308) (lf 9150666044325327929434) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7986667575) (lf 15973417070) (lf 7986667575) (lf 7986667575)) (lf 981883680853491719)))) (node (node (node (node (lf 1335431) (lf 1116991671687872523) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 8855419034664868462636) (lf 15503581351) (lf 15503581351)) (node (lf 14027415693) (lf 630578719320277000) (lf 14027415693) (lf 14027415693)) (lf 17249001663)) (node (node (lf 139275) (lf 1026930675532202056) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1035926877187604532) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 828747003226963980) (lf 47834326425623) (lf 47834326425623)) (lf 3227943)) (node (node (lf 12147925125) (lf 981879282806915096) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 8633941019886220738618) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 828759098526138390) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440993)) (node (node (lf 14966595743) (lf 131948912312344) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8634040106774604464200) (lf 4765294659) (lf 4765294659)) (node (lf 16040943847) (lf 765702101304426532) (lf 16040943847) (lf 16040943847)) (lf 6442647559))) (node (node (node (lf 4630814725) (lf 125353386082358) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 981883680853508148) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 84671522357256) (lf 7449747535) (lf 7449747535)) (lf 17249018097)) (node (node (lf 7600842271574581133446) (lf 1026940568519524363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 981886979388424246) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 114358605185036) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 963857191810515078) (lf 1053941275965161496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685107381) (lf 1026922976333529146) (lf 12685107381) (lf 12685107381)) (node (lf 1108016365720846502) (lf 122055857782806) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539307)) (node (node (lf 10625756967207516225552) (lf 810742497369554988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940559313576148996) (lf 981902372954128470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057660081) (lf 7674728331454972461094) (lf 132507057660081) (lf 132507057660081)) (lf 864785690750451723))) (node (node (node (lf 1122439) (lf 102263641866298) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 9150422829054728552500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192783) (lf 765686708141637640) (lf 62128917192783) (lf 62128917192783)) (lf 3227913)) (node (node (lf 10805715081) (lf 128651921014880) (lf 10805715081) (lf 10805715081)) (node (lf 3691405331) (lf 1026930672914726966) (lf 3691405331) (lf 3691405331)) (node (lf 12913148743045081579550) (lf 7453250299084138692628) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 14698143899) (lf 1035930175722176536) (lf 14698143899) (lf 14698143899)) (node (lf 11732412989545260630046) (lf 8633977051981774651456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407411765419) (lf 909828290133966874) (lf 131407411765419) (lf 131407411765419)) (lf 3252619)) (node (node (lf 15235113123) (lf 8043618180232095678508) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1053962166686449754) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 114361021104176) (lf 2023635) (lf 2023635)) (lf 98959670804491))) (node (node (node (lf 1155211) (lf 1026926277217255488) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 8855337974269622157364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 9127378952) (lf 1761491) (lf 1761491)) (lf 3227925)) (node (node (lf 14161191059) (lf 1053968763756265483) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 128649974775862) (lf 103916265447573) (lf 103916265447573)) (node (lf 7181475939) (lf 7674566193072293806102) (lf 7181475939) (lf 7181475939)) (lf 3424585)) (node (node (lf 87971266199692) (lf 1080973869248479256) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691421873) (lf 1026926274868412480) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941677) (lf 101165807747104) (lf 1941677) (lf 1941677)) (lf 109960223064075)) (node (node (lf 11611185285) (lf 8043681230626878980140) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 1117018059967332448) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 13153910852) (lf 2023655) (lf 2023655)) (lf 98962489376775))))) (node (node (node (node (node (lf 548869) (lf 1026919677798285323) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 8043744281021662281772) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328513094792527882) (lf 1117024657037197408) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924214) (lf 936859778536783942) (lf 25233924214) (lf 25233924214))) (node (node (lf 9887652990688889487364) (lf 1053947874981527616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 8486466143189543338036) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 81373255860236) (lf 14430134467) (lf 14430134467)) (lf 3277079)) (node (node (lf 14161240211) (lf 1080992562489983082) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163456660) (lf 1080989262411497526) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15369789635) (lf 6493992586751244533782) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 2214846491) (lf 1035945568885194776) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 8855464081656258527296) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856897103) (lf 882793492593016864) (lf 62129856897103) (lf 62129856897103)) (lf 98959536357383))) (node (node (node (lf 1597603) (lf 105562176487478) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 1116987273641721900) (lf 11879637129) (lf 11879637129)) (node (lf 14027366541) (lf 8191020976244990836744) (lf 14027366541) (lf 14027366541)) (lf 16577847487)) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 8634103146174271488052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248573974) (lf 828752500785184780) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3391789)) (node (node (lf 30238247673875) (lf 1080958476085461016) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 8412616119798322495546) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 125909249589412) (lf 936849887629803542) (lf 125909249589412) (lf 125909249589412)) (lf 3391845)) (node (node (lf 14966579351) (lf 1117018059967332376) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 8486484168583169130568) (lf 6644359235) (lf 6644359235)) (node (lf 8855513644349823500462) (lf 96768029491236) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 126452897726488))) (node (node (node (lf 11074117765) (lf 128651921014838) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1080962874132054068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 8191075019440519381000) (lf 7449731143) (lf 7449731143)) (lf 3195139)) (node (node (lf 5435957261) (lf 1053962166686400523) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 900825483422728246) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060489244874) (lf 828747003763834900) (lf 122060489244874) (lf 122060489244874)) (lf 3424567)) (node (node (lf 18143619768329) (lf 117653515976728) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581245) (lf 8855464078357723643962) (lf 1581245) (lf 1581245)) (node (lf 1925227) (lf 6272631660065350516762) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 2617548835) (lf 837764092583657516) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1035945568885276758) (lf 15369543875) (lf 15369543875)) (node (lf 9445818464107209818288) (lf 114360350015526) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 981879282806915083))) (node (node (node (lf 79791760533807327459983364) (lf 1035930175722176523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 8412580087702768582708) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948559) (lf 882806691161735176) (lf 16174948559) (lf 16174948559)) (lf 3195149)) (node (node (lf 14027202705) (lf 136347495694347) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 1026938369496236086) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 909828289731313684) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 981890277923356696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 8412679173491640680512) (lf 12953575583) (lf 12953575583)) (node (lf 1062978719843958954) (lf 111061009776666) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473785)) (node (node (lf 55528894275619) (lf 8855274919476792344620) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8855464095949909688410) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135255098540210) (lf 13154844740) (lf 135255098540210) (lf 135255098540210)) (lf 864790093561856052)))) (node (node (node (node (lf 548899) (lf 1053941277911760948) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8634040091381441675308) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 9150666049822886068324) (lf 15772246211) (lf 15772246211)) (node (lf 140754200477880) (lf 14898937926) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11611021453) (lf 1116998269764829248) (lf 11611021453) (lf 11611021453)) (node (lf 7449468967) (lf 981883681256456244) (lf 7449468967) (lf 7449468967)) (node (lf 1728709) (lf 828744804203675660) (lf 1728709) (lf 1728709)) (lf 3195163)) (node (node (lf 29138736029701) (lf 1117024658043895920) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512784544503578662) (lf 1080992560946430006) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 828753600967917590) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 4228112411) (lf 1035947767908483096) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 8855491103254022799424) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192090855) (lf 10737991712) (lf 132507192090855) (lf 132507192090855)) (lf 102263641554968))) (node (node (node (lf 2483101701) (lf 117653515976715) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 9150620983040286703660) (lf 12416491657) (lf 12416491657)) (node (lf 114362766885004) (lf 6493929528659879837704) (lf 114362766885004) (lf 114362766885004)) (lf 140753999085758)) (node (node (lf 1695883) (lf 1035945571099918422) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 8855473082258443518004) (lf 62126769446929) (lf 62126769446929)) (node (lf 2040023) (lf 93467883945996) (lf 2040023) (lf 2040023)) (lf 3178801)) (node (node (lf 47832447000599) (lf 864790088797028376) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911211163) (lf 963872581281824826) (lf 105015911211163) (lf 105015911211163)) (node (lf 56631493189671) (lf 104463671476246) (lf 56631493189671) (lf 56631493189671)) (lf 3539301)) (node (node (lf 53328528793625) (lf 1117024657037197336) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161633475) (lf 1026930672914923592) (lf 14161633475) (lf 14161633475)) (node (lf 202317723713584) (lf 909817289648947236) (lf 202317723713584) (lf 202317723713584)) (lf 136348502523928))) (node (node (node (lf 13221798021) (lf 131948911968267) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 7896044232040197341236) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 828752500516749320) (lf 16040730831) (lf 16040730831)) (lf 3449251)) (node (node (lf 3288604689) (lf 1117012563684425818) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 1035933474257109046) (lf 16174686353) (lf 16174686353)) (node (lf 794715) (lf 8191075026037589147668) (lf 794715) (lf 794715)) (lf 3440955)) (node (node (lf 1261025489527685128) (lf 136347495350296) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564735) (lf 9150639005135377612858) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098538) (lf 90170288537626) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506545)) (node (node (lf 11476967587) (lf 981879282806997036) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 8486529212276024311894) (lf 15369576645) (lf 15369576645)) (node (lf 974931) (lf 1071950177185087530) (lf 974931) (lf 974931)) (lf 1026915279751708683))) (node (node (node (lf 13490069641) (lf 1116994970222805003) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458380) (lf 9150449850652492824628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080978823360086160) (lf 12349145096) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162383)) (node (node (lf 1812111379) (lf 1053967666190827620) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 119853210615862) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510338129) (lf 111060607123476) (lf 6510338129) (lf 6510338129)) (lf 3342661)) (node (node (lf 10403094669) (lf 1053947873035026456) (lf 10403094669) (lf 10403094669)) (node (lf 1581121) (lf 9150548936441364922432) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 90170691190816) (lf 1941739) (lf 1941739)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 8043645201829859950636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 13557497930) (lf 8121147447) (lf 8121147447)) (lf 900818890849321012)))) (node (node (node (node (lf 1204357) (lf 1080962874132037643) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8412697176895033917484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 6051162634893771505672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181802684) (lf 122059750096976) (lf 17181802684) (lf 17181802684))) (node (node (lf 1155205) (lf 981894678989979720) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 8855419039062914973748) (lf 12819243183) (lf 12819243183)) (node (lf 14094467220) (lf 6125012663782550487052) (lf 14094467220) (lf 14094467220)) (lf 3195173)) (node (node (lf 12147925139) (lf 864785690750451736) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 7896071256936496496698) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 6494019608349008805910) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 10805829787) (lf 125351037239320) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 963880277863219272) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175194343) (lf 130852622024736) (lf 16175194343) (lf 16175194343)) (lf 109960491499544))) (node (node (node (lf 4630618117) (lf 119856096297014) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 864790088797044788) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 8191029983444245594120) (lf 5436465227) (lf 5436465227)) (lf 2105593)) (node (node (lf 1433759) (lf 119855827910746) (lf 1433759) (lf 1433759)) (node (lf 132503030849709) (lf 9150666023434607001652) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 7674728317161321299980) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 84023517546408279848181766) (lf 98962489376792) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855787295844155546) (lf 8486484160886587736122) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407143526567) (lf 10066903062) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 53330676293649) (lf 7379508371979579588652) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530236715075) (lf 1117002666804510792) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192107185) (lf 936849888703545382) (lf 132507192107185) (lf 132507192107185)) (lf 94567060127788))) (node (node (node (lf 188423) (lf 963872583899070522) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 8486340042399976734772) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 747672309632122888) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 10805715085) (lf 125353654517856) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 963880277192015926) (lf 3691421747) (lf 3691421747)) (node (lf 53332690001951) (lf 828752501322055700) (lf 53332690001951) (lf 53332690001951)) (lf 3277119)) (node (node (lf 10404368998033136959498) (lf 981886979388424216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 900825485033406528) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407546245291) (lf 7674611231267590848538) (lf 131407546245291) (lf 131407546245291)) (lf 3424627)) (node (node (lf 12013854883) (lf 1080958476085542956) (lf 12013854883) (lf 12013854883)) (node (lf 1613957) (lf 9150639020528540401750) (lf 1613957) (lf 1613957)) (node (lf 679987) (lf 7674728336952530599984) (lf 679987) (lf 679987)) (lf 1116987273641295883))) (node (node (node (lf 221195) (lf 981890280943468608) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 8412616116499787612212) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 107761266884616) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1080983764853276726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1585320401457250336) (lf 6493974572352735019030) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260743)) (node (node (lf 12684894357) (lf 1026930672914726936) (lf 12684894357) (lf 12684894357)) (node (lf 1441187619047604256) (lf 8634058116775067467840) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177901) (lf 792721500045443104) (lf 16175177901) (lf 16175177901)) (lf 9060139019)) (node (node (lf 99517413499043) (lf 8855301941074556616748) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477224663142137864) (lf 1035953265466703968) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2040055) (lf 107764890763326) (lf 2040055) (lf 2040055)) (lf 981883683873701940)))) (node (node (node (node (lf 1597575) (lf 1116991672963498036) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906463941) (lf 76974940848136) (lf 15906463941) (lf 15906463941)) (lf 17248936159)) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1053941275965521972) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 693631313126834188) (lf 52232641372183) (lf 52232641372183)) (lf 3260711)) (node (node (lf 1220741) (lf 94564442800152) (lf 1220741) (lf 1220741)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 96767089967126) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145)) (node (node (lf 10671579287) (lf 136347495694360) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8855401035659521736776) (lf 5033730115) (lf 5033730115)) (node (lf 16040943823) (lf 7674611236765148987428) (lf 16040943823) (lf 16040943823)) (lf 9060483096))) (node (node (node (lf 9463472261) (lf 125351036895243) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 98962489393204) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 6125039683181291503624) (lf 5302214727) (lf 5302214727)) (lf 17249018049)) (node (node (lf 1187857) (lf 1026940571136852058) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 102261024309302) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 6493929535256949604372) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506485)) (node (node (lf 117657878806662) (lf 1080962874132037656) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685107373) (lf 1035930175722487866) (lf 12685107373) (lf 12685107373)) (node (lf 130857387704486) (lf 130851950936086) (lf 130857387704486) (lf 130857387704486)) (lf 3285391)) (node (node (lf 12953329823) (lf 8412526040109193527340) (lf 12953329823) (lf 12953329823)) (node (lf 13490495683) (lf 8412697199984778100822) (lf 13490495683) (lf 13490495683)) (node (lf 141303419117745) (lf 107763280150566) (lf 141303419117745) (lf 141303419117745)) (lf 900814492534374444))) (node (node (node (lf 1237127) (lf 102263910301754) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 7379562419573154644020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 93467615510536) (lf 62128917192777) (lf 62128917192777)) (lf 3260681)) (node (node (lf 11879456905) (lf 128652189450336) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 1080973869248479286) (lf 12550840499) (lf 12550840499)) (node (lf 122610245099727) (lf 93468420816916) (lf 122610245099727) (lf 122610245099727)) (lf 3440961)) (node (node (lf 12550627475) (lf 1053944574500093976) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 8855337980866691924032) (lf 106115691405487) (lf 106115691405487)) (node (lf 129207851638955) (lf 12349292570) (lf 129207851638955) (lf 129207851638955)) (lf 3375481)) (node (node (lf 8338730055520019054755) (lf 837764095133827116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1080983764853325914) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 104465953243198) (lf 2023603) (lf 2023603)) (lf 837768495797583924))) (node (node (node (lf 1269899) (lf 1026926274868150283) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 9150485879449511854132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 111059801817096) (lf 1794259) (lf 1794259)) (lf 3277077)) (node (node (lf 10403111059) (lf 1080990361923141643) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 131948912312374) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181492323) (lf 8191075027137100775446) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 103364831690900) (lf 1117002666804314136) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115691389105) (lf 1053947873035288640) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 936849888300892192) (lf 1957999) (lf 1957999)) (lf 117656804573195)) (node (node (lf 15369347237) (lf 900814489917128748) (lf 15369347237) (lf 15369347237)) (node (lf 14027399305) (lf 1053968763756265568) (lf 14027399305) (lf 14027399305)) (node (lf 2023639) (lf 111063828348996) (lf 2023639) (lf 2023639)) (lf 98965106982964))))))
set_option maxRecDepth 524288 in
private def p26985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19162f78ecc80b7016c322474183123a9a099c28702651cfe1468ee68d130624344472980ea3b92034c05500d1019602a806480cf0154033421580b20852123c079048d055e03b815687cf016c1f3408780ea021a203c07b080d0f9602d83e487d3016c1f4413980ae04e209ac057026904de02b8136880b01ec202408980ea0222124c07904911c863b287568e231d9438846fd8eca1bf2363c7650d8d1a2e3b2868a8e031d9439446a78ee21a9a33ec75d0cf91a063b686808c871db432146e78eda1c02372c6e70dc91b4e37386d28d831b9c36046ad8dce1ab238fc7210e3d1c4e39087128e771d3439d47338e9a1cca37fc74d0dfd1cae3a6872a8c931dcc32447358ee61cd2398c7730e611b6636c87428e1b1b6438646ef8db21bba38dc71b0e811c6639f87188d2b1cfc34a46478ede191a34bc76f0d2d17663ad85d88ea71d642ec46498ea61762008c6490021191e32380108c87190c00841b9819201540dc4e9b80b23a6a752c0f300ae3a92733c0811ccd397e0408e5e9cc302047304e3d81ca38f210fc061043d0986040826084b3020412c425b8102096a12ec08104b938c60408e3084bf020412f4e35810238d209dc05f0275050602f814080e30174038413f80be04fa09ec05f027938fe0218e3e9c3f018470f4f058af2185a0dcc1b900c93c0e0cc869f80be1a7a780c511005119ee32d876f0cf6044a77fc2711dfb1af4355c74d0d553a860658ea09df70e3c30b8579062a0832358c3490afa09ea351c6b10d453be61a28e2a9def15f42164ef5867e0cda779c6390c6538ce234842c8ceb020471943fb80860fea10bc059042d027e33a809e8df3030c37c4ef181ce199622680bc811719940454eef857202f2776c2bb017919fe39f867e8de31bc432c47518ea21b9c372837a9dd301f404184309d370a2474d4eaf8de61c0e3b787028deb020414980bc8ce7027c75781348cdf027c33786730eda1d7432c86f51dd20f9220bc083082d3bae030829501793b9e0c780771dcd3ba6003806880170c340054ee781e60c3476147558eaa105a772c02b01151d5600f80bc8cf319e404f46a1813e19bc3b6865900d11a2602a814702691a06337809e8cc3048424b42b38ee21d542ec413386e20aca005c05502661c6c350821500160014340413380aa198434481328daf1cfc36b46718022027c33886468d4b1c6c3524ee3817611ba375c75d0dd53b860e7827c9dbf03dc76346658cca027a384c09f08c61c243374edd9daa0dea0dccec503713b6e32e8668848b01e41224ed981f20612366c7710d993b5e352871b0cd53b563b186de8c97192c38647638eca1d8a33bc677013d3b4e16c82f08d970dcc32bc6570d953b4674782ee9d9f0b641774ecd85b20c8c765c6cb0ee61d7c3034ec9889e02f2763c05f034a04ea34ec75d0d393b16349865d8eba1972750c0591d413b0e02b809f1d5e04e2357c6af05653b063b986ca9d7f03940e14ebd80ea09ac0454eab9d1e181a724c0411c913a8601680648ccf1dbc33346fb8bb23a8439246f9830e1a6604f80890ccb19bc3b686648c9b1bec325c09f0c9a19e2322c6990d42191432586590df23aaa75dc673013d3aae75580689d731d7437a4eb78d421c6c37c413380ca000c0994eb5810e0ac433386b18ede1ac2759c44b01793ac6757809e9d5b3ab404f46858eba1a12757c6850eba19ca756c6751c8e04ca35ac64b0d693aae00383e69d530f1c2914ea780ae00bc06481470e97019404f874b0cb13a960c681328d1f1dbc34746f18eda1bc2338c76f0ce11a7e07b813a8d0f1a1c39f869e8d0304cc03286810eda1962751c76f0cf53a863b987529d3b020474e4e438106390a74fc64b0d411cde3b887369d3b0a7412e4e9b839208523a5c76d0cdd1946328874a9d330f542914e7d88ae10b20b3c07f02cd1b2631c85970c5d195632a86c883b339f436541d783ae07642f34e65868e399274bc09108693a562f586049cdf39bc3654e9385b23a4630482f11d1f1d8435cc7710d71193e3b1864f0dbe0dca746c2a906e53a2e1a586169d1317c41f084a09d0f042c1784e858c7a183a741c1d30051195e32b86da9d0306d41ba4e7f8db61b0e3b986c28d771aec1ba864f0dbd39f63b986b69cf70b5c1784e79825e0c4273bc4cf142d1d5e3ab85d89ceb11b42e34e738bee18ba738c1070d1b04142f346538ca61a32737c7730ebd1c3e3b9870e9cdb0cd419b82e504b539ae3b286ba857b0b4415e80bc9cd3008c01285149ccf077414f825a9ccb070404881809cc717d409784a29cc30a7412c41b1855e06c41bd4e5f8536096a72ec57907aa10b2374c3bb00221ba43b686429cb715bc72cc4110859395e31b860e83a307440e783389cab0cd419c8081039e0a7412d4e5386c60cd2728c31506860c02727c33f0671393631d8e4b868a185a724c05d01ba01c2723c73f0d0d391619e82df0601074e0e881d30bcd390e22884169c8306742764e3f81ba01741fe80709c7b113423747098eda1c221fdc05d01c20fec0384e3b8afa38e61a686169c6f0d1c30b4e358aae38ce14f825c9c63075412c4e2f8c0e146c716c7610e4f1dc43934e2b8afa185a714c5ed0c11389e2f786089c4b120424180289c470ab42d94e2185b60d441904e1f83aa0a6c10f4e1d855a09b21fac3e107e9) (q (ReplayFast.packedGroup 6 0x82413f485b83f60c1a18fc31f10be133c6a4885a9077372c65a82671ba90c7e41d831f1a8d1b262fe86c899630d3c317431f863e18fc2fb860e909717e4307483b909620ea654c4d10afe18ca2dfc56b0b7d20ee41d85ef068e01f403f81830216048474988029097212c6a4807d00fe0d1c0c1810b0242133c7e787fa99370b342e547cd840614921a2c7610d723b4a18fc31f068a35243e484cf0f99325628d88258e561af23f1c07d00fe060a18fc3191a8e0c7c41283150fc60b5c03e807f068e389c3b086b91e460bc218fc319063e351a425cd49099e20da18fc315068e3eec1c58381063e01f4040884b195e09ac6e4484b862a0d1c7dd838b07020c7c040884b1b411abe79a86ae9097098c00a8021068e3bec7dd431f84c6020c03e8015010200841218c95063e32c44258ca8992b090c1318083002a02040108c9b192a212e1068ecd109636944094fd19cd63b3a6d2cda51d9d3f3e7698da58d821dac7134cb184d209946584c9b80fa01fc1348265193532a665482671b493f1e27e851a9e47042c0c14e798bea39e26a4c08300fe3c8a6a3c08300fe23a42678fc6992b01f4040807f192a351c1338d489f8f3c8c4674125824a0c427e2c3491f890d162be834500fa02047e34fcd8aee09f27e5c243064e153c7e4c73b0da116fe04180810b7d3f1e15f827c9f8b07ec13f4fc38bde19527e0c6cd0d89195618886090caa1daa7dfc46f08613ef6041807f090a13327ddc07d00fe0602250c5cd0ba612820edc1db03ba179a7dcc61305ca3ede2f381dd0671190e02c81c70c853ed622183a30a620fa27d9c0f30ce53ec60cd80bc9f5f038c7d6c19d01793eae0e782589f5338b43034fa7890a21127d2c1fb046d3e8e27e851e9f433e5c05e807f06713cfe79f854e9f3f16bc7cec6510ecd3e6e7a98e269e5f13ec27f8b049daf3cbc1f2424584ce021c76b82448eb71d6c3344f998af2148a7cbc081053a02f27cac56f0ac53e4e08281669f23191c32d467380ae19ca7c7c04f00511a8e14182b10d460912758c19f01fe04f209bc1891d6204da7c6c1a1065e0a741b64f8b9cd61b7a7c4c09b03093e1e27d851a9f0b1cc43924f83862e0c0a7c0c1fb06013dfe31f86169efb12142644f7b8c7a3c1a7bcc56b0c2d3dde28c87010e713dd631e86169ee7175428f4f718ae6172a7b7c6c105dd3db616f83389ed711fc24b4f698136058c0c14f6788fe3d961ea84969ec3190416685c29ebb0d0c30b4f5b86860c0a481c16311fb104426648ed87aa14a246dc6cf118739ac76948b184a2393a433c411098d21160b184c89017190430b47d1908a1b3c38087630fa218dc481880b076a0f5447686050b9a1462405c7d111b6133c461847f108a1b3c3b18e6b0c6e240c24b810b0242202c7ae82f0908b01dc03c88b10ec21ae442288ed1ec2179416a832707aa219c24b82df02160bc440548458fa222c43b087370e4e21147ad88c30c3e3d1447e87d10c221e0c039841108fe13342b0816109f21444289851900520ed47b1c11f092d3d863e88f5b1186211430d878300e611fc1ea84970bce047c08c8f5f8a12141c01448b18fa218dc48188451eb6230c2708e29116121164228f5b11853d762e886089eb7133c46d4f598822221623f84c6908b1f4431d888500f211fc264816310ce38844224f5780f601e42a84f558b3602f27a9ced506e93d463b186089e9f04841824f4d855a09ba7a5c57d1e870cfc30b4f39869e0dd247fc2510ac51f467a1807700ea01e430b834706960d341a0888510161f4443382d9064e1b44355873b04de0aa415688ff1e72170a7a4c25106653d1e16c83269e8b01ec03c8f3a9e87185403d807500f215d42be856f0af223fc3e888fd11da13f42a9873d0d5a09c413781e103d60ab4405888502420c541834f418c0a3cfe3b187389e7b18a419a4f3980f601e42bf85911e713cee27e85529e73154447e4f378bfe18d279ac07b08861a02799ce65068e02f403e81808de3199c37943e787ce1bc40344665833a03943324f318a161582797c6f100cd3cb626f8f2b890a131a794c57d08653c9e2f381d30052141c10641b986e2062c0dc4247851207241234f25818e00dc0434ecd8ada3b32780c65900d1384e04d81809c13144c780443b8876384c21c8e089e4711fc2664f21816e070a78fc34b06010e163a6821686fb0df41c286169e3b16643164f1b81c6070a1c4c3890c2d3c662ec865506213c5e2b785669e2b14142914f138ad616fe2c885648b7b16fc2de86169e2318ec3174f0f83520db2786c5751e1718e430b4f0986c202f2778c29703523bc2783c5750c2d3b9e28585669dcb0e741f245938b2602f2766c5050acd3b1676281ba9d6f0b641904eb5814e02941b64ea785de1ae436e83729c0f19647504139893e04e221dc43b088a381a1d6c1bb075a1a4a3b8c77106d93a96089867f00213a6e0e9820c8cbb197403447738c921ada3b8c2a50c591dbe05d836c8edb17fc316476588d2172a3aec56f0c2d1d4e2bc8e368d0f3a6c3438ea48e271c4c3a9475b8cba019233dc02d0cf60192335c57104f90eb633e8112848f091c352866b010d0eae1d683ab0bcd1d0e14280c5006a09ac3a14759818a0a1401a81c704d6085434d8667010d1d5e34e82148e9b3adc1f3474380ea3ad2045c0750115) (ReplayFast.packedGroup 6 0x18467683ef19e23364675846f188e106421385a919de321c03d843f074600ac060900319c233cc14785310b1624042a4860b0ec20f54393851911d5338602f8cc500c233643a5c5bb0b72338430b82850e963a2c668474b80a640240c4874a8a871ae417a453f8a86176c29f4de58162028c0e1490f9a46051c6bd458f9bce0fbc6f6446180ba40ac2308c691bca40b4815805d08c231a402f8d25028a042c1f583e70b1e12d2483c4fd1fd123ce262842102f9118623083eb07ce12d2230c46107e640ac22f805f209e241c47984951a62051c6c348f387ce02c40518e8b03860e3c78288f2920f413c230902b00be241c0a28d36920f40ac67648f38c2e15d4483890f11e6414e27e8fe90c15413e230904f0b1f0fcc22f83e70f5e1eac817860b0ec21c9c2c74f6588fa3d922c7c4cf0f3611f424b83d50f4a146427c84fd09f61ea43d3858f20a310442b0504f87ce042c3d7860b0ec21ae4267879b02421e24769878f184b13847d34137861a0a3409b4461a05601740308c5700be30cc22c846107d60f9c05880a3096a126427a8c4503860e046388191061a0a3439f8c3b02d605a460e8c2500ea03b4761504d8afa026c21a464d8c9a0fa281bc4f502a140ae1f3845f2056243c30587610e4e0fb41f880b101460174637903918ee125461483d511e640940a1900f03860e3c28c8e3709fa241a815c45908c218e41f3902b209601741f883ed18ee15d481c8495185203b424c806118b2115c2e086171d16403c0c48143206e0a343158c72a0970fac25a50498aea1702801c5fd2005411e27084b4880b0e8c2024fb3831a3eca17ec2fd068e0c6a822c7d5103607ac47b50438d720bba820c4fb0a310d161a2860aa07f07ac290503d8162028c0e1901ca06f1dd43394ffd89f6019a1f3c4af07cd365e02e8c6e986b017461443e79ffa30d481b8c350162409c05181c31b2e017c680400f801e00141f35037a06e04bc81dc4b3112540de61a9013896620aa6cbc4b3200130d6058902701463ff40e18c35206e403c6cb9039025e404a81cc05f00ba30e281bc05f07e234dc0a38d8e920f15d42b78906a06b13fc0334ffd986a40cc2fb83eb204e02c4051879f0386409480184af1ffa13d46c7503389661e52818c5730a4540be2ba9024a03b017c02e901ca05b125467241278256049c3384de587e20fcc6f2502b80ba383c814c3f11905409e2fb8dd4a04b1e7c22f87aa9d4f0b5c75350239a8e3e1a810c56f0b4d4076665901d1846017c02e901f828630c280ec05f199601746214ccb9996051c0a48cc09997332c0a28cf8a03705146935019988e185a745c0b101460d1c0e14c47816a028c2ba846e986f15d47454c2780be017461b8c27188d405618c81c2984f050c6134e1b9c1e14c470d5011899e1e6a666d0170c2d30d605980b10146018402e8013003a17dc31b8e57062e37540e18ccd186a1e7c3c9878d0f120b5c25784b3099e1e6c23f90110d7a1ae432886dd202a08dc80b8617069a0d04106836d0f1e3a241a88ffd18e1405e009801d0af215f410650158c6e0aa41b9834f06a239cc3c7857f068216c430b85b70f55404617882ef0216125c1ea87a503d61e147c4c34d1f113ffe1a0816302fd30d68088ccd0bee37548098fff036a17dc05a80a300be017425784b3115222640978c35186611bc1f0900311b13ffe2fb8dd52022404c66690151106017c02e84af096621d4438812f1ffd40562fb8dd52022404c80180b50146017c25784b310ea11bc0978d3aa02720e40da8826a023333405880a30bee37540e1900f80ba3122806c6b905e1402e0f082a9046d402602f9007828e0524662500191321e540da8870999b02c405185f71baa070c31b80b500be12bc259900108de15d430b9003199a23643d388831086401c4574ccda012028c05881c300be33346808d3707c23ff46cbc8a9036a21d2666d0090162028c0e180b300c233340a3878d1ffa370c186834106da37e2666c0611b2a35cc6c7853107de0f847fe8d971b1620b40a2862b092a0c3466650098162028c0e1805f11321e54438882b1126401e0da9005825e3402801c0610b2e150a800c0b10146070c030805f1c2e371c7068d3b1b26051c3c68ffd061a150c3158dfa9fff0f846194e578bee395a6bec05f00ba349463481471af93ff63d3879507c21e62635c05f00ba349c63581471afd3a2603087138a061502033c5f10e263a22003c65f0dee0fc41f2800700cd016e02d82169cff39fc1ba4ffb8bc217940ef470b838e1c16147821681ab118c32e870a807f00fc06a80708dd710141dd86eb0e093c7631c8f1c8e3702e405481c28e0f130c0b3458b880e162c38d87069ff30d0430b4245850609127fbc4870b930ec42f345c58b8a18442e44f2d88123cb27fac1b51fe73d4c3054ff18302061407c81669fdf125421a4fed8e6a1ada7f5c15306453fa63b087270a313f9e19d86169fcb165c7f1c5fd0c593f862ea82f29fbf13f428c4fdd890a12aa7edc19b1f2d375618c8dd49fb310442194fd78a06148a7bbc4fd1eee15327eac2e302360c127e9c11903093dbe27e87250e6a1532791c58109fe15321e9c34d0afa026c13e43c387860f4c0144ee7810602047734ecd8bf2375631f860e9b4b13f428d8d479ede1cba42fc02b0115082603e80810af6))) (q (q (ReplayFast.packedGroup 6 0x116c0dd814500160e046f2400b837601846e18e0d1bb637e414280cd00151526156837a88c302d4051900888b70e2c6f2417982f2185a088c1111b1d06460c88548851f0cfc31b861682230a3c0888011026e017c69a80ed0292032433d445981920192147c011026e0524145c4610f3d09e60c480c90e95044608881890377017c69b4111802204dc1f580b5014611bc08881bb04f216f40a4802d1976376c22d8edb1d4109e605a80a307d611bc623841d0c2e16f42dc8e11051e052406480531c16376c79a8e06837701846e141118222004409b8149019200b465d81778eb6116a088c613016a028c1f5846f188e004409b8149019200b4059805f003a109c20e80650cb2196c751817704f23fe412c81111a6203b40894111805a018402f80531b8634dc7058dcd01da04420bbc613019202cc029801d03760b0c2dd8ff904b205dc1448e111e6a382a144c28f0512373a0ddc061196d05de030805f1a2237046d88d991b8a01ec14584430e81004602e805f186604dc634817708b231140c480ed028604d434286931c8e1a0c1f5801118f603440dd846189e61182008cc47002104461cf878280233a8c333805d00be30cc622814301da018462b810b0166014c009801d1f121cfc60e8427083a31d463c803b073e04443c1807b00220bac62e81c704b6314478a820c8f0701e40e486468e7f00cc22dc0c30111116602e805f186603b41f58de51d160e3c22c901918f511666f2805d00be30cc1c08c710322018462b838b18c20a1418680d308b23b0c39f8075187605ac60e445988b2116c81588e08eeb15d429246918cfa1a420bbc13700ba05dc63446f987aa148c1f4c5e1092d07363b3860482ef126402e805f18660fac05880a3096a0f9c0bb8c7b039a405462241cd828613cc3cf41778932017425a83e709a2017c619810b016a028c2378c47101631140a1879f09a61e6c23f84c70832125a09bc137039a05dc3ba904f00ba31dc1f58445016a028c623846f00c2017c02e8053073a30a461c849f1016064c6248c5907d216ec2dc8c63050a185c0bd8c1f02e201d401b86f918790fa6030805d0a7e3214029828f0a6223643d3878307d23ae40d98eba986b12d4475c47d092d1dd60e6817700ba31f43a1cc7707da3202394c0610c021502045c269011505de394874302ee0fac05a80a308de1dd44058d8e8eeb1ca41f5874302ee073409b858f19da02d4051846f09a2017c69b81470f3e1dd43068491095e185c3cc84d30f3605c42644775a05a048418d47298e520fcc0bb8e0c8e97051c76280648e871ca41f9817707d6311c7064729839a05dc6fe47038ae63f5a339c7670c1505de33983f107de07341f5805f0b1e33ac0bb81471a6505de05880a30e061d0c6c48dad02ee070c1c782ff19991c0e05a80a308de311c4754673826e07341f783f1071a127c0c984450e0638043ba806100a636fc3398dd90b7614fc3a58e048e0707341f783f1016a028c1f5846f1c010e3602f8d32839b125482e813700be073424f8cc4839b417c09b905d07d607321c4c38d0711073661a8445016a028c030805f19e2336466284250832109c237819319de321c03d83a3005603043818fb503991c0e060807b00c233640598053003a1bcc75c87030cce3aec20387290512151c131825b19bd417e82e83f11869417624a8ceca0b7071c10a50598486388282bc05f0bc2176c2554f058bfe12aa339c0cb050a1a04339865900060192755c8250a4133ce2ce8f3080170644005474b8a621e9a34ec285038e09ac045808707be19a434e82168b1717bc17eceab1cf504de3a5813719e60bf41f883ef07d61e7c24a80b50146017c700858b08de311c0a388eb9016362a17ec13719e623ac46c874b07d602d4051806100ba12546378c5918ee14c41f682fd190923ae3a58cf311d60fac05a80a300c2017429f849518de31dc1f682fd99020bf423748eb87e223aa679d04f19e604dc1f580b501463c1423790559c1a0fcc6fe4f058f3e0fac02f8d371bfa051c1f98d8f1e0a3832679c4950e9733b409b83eb016a028c030805f186a0fc41f78cf119d63364662878108de311c20c842719de321c21f90030056030446c8531039b1d2c67941cb839a072c324464d8c0a19243af4137826e30d409b864d209f017463e502d8c8238da326c13708c2413c82a902d0a62193282ac3eb016a028c02e905508de320282ac3eb00ba321464082fd87ce311c2dc82fd0c2d40b6030805d18b1193614784470afe0f9c2308137205a0fac030805f00ba014c61c853f0312125425a87a70f0631dc24c81b3073a1932827c1371b2d40b627b871d0ec61a2c0a88dd78c161eba6dec5030a4932de02e82368e8701846c48dbd1bca0e2c0ba8dd706de1d0c65b502b8aea202a2a4c28d001504de2a48461026e23ae1f580b50146125481583ef11d63802815c0b501463834475d00308dd04de230813711d540262378f05988e202a475c3eb11d533863208fe691d7383462380b5014611bc02f8d371c1e0f9c25a880b1b1e051c26784e10f3504de2a4846107d60f9c05a80a300c2017c02983ef0b1623ac6df8e011c0612d42378c470932202c6c580c9028e1e9c3ba853107be04dc702862b1bed202e6f28e8b101523ae24a85488b171254699454988c20fac1f380b50146) (ReplayFast.packedGroup 6 0xdda846cf7d15e94066156845f0d090e3e2fe838e9faf18dc7eb405b8676016c31d9018a0f30ab40f58ea6803f0f5424b8579003e178c28483b120ea105c07c844b20f1422e74782f4a08738bc3b085d5208517462e88d46a10b04ec2554f73944a2fe40f590850c12042c3b084970e4e1ae41da8f72a1132a542678a9ea10f15dc7a15085980a32ec54f50838aea3fe2840c12f1a1141fe28785e6a0fb2fa42678bfc996f32dc54e507b812e0f5c21a507981063aec01483a9086a41de0b78496a0eb0ce419a829d04b541ce54884cf153541c657d84cf15e141be2ba86391ff141b60858cbaa0d72dcc2678b7ca01b182424b876102164032834c34f066d419e2ba8ce0a0cb39ac38082f320aa147a831c3b5092d41861da8fa8a0bf14240fa8524a0bb18042f35055876a042c24b504f992a0bd2817c47f205b013c02584969ed315cc7b4502b9cd63df264dc6411935193e32786069f533ea47ef4eed85523bb2810cc052037133c5f94f739ee60bba326c2d70c9940661b18740a02b13ec2f58e2ea01f0b5c2f986489d1b0d3c7465009904a0bd27fbc5e31ca93fa60f58f059e0a389a7f2c1eb1da30b5c76886089ddb06ac1bd42cf859e3bb27ebc5f70c593ed60f58f7d85ae0bba2e4c3af0b913da631e85c09ec717742644f41855209ea79ac2c30b951d063a086309e0b0b5c7684efb88fe105a76ec5ff0bcd3b6e225846e9dab3b4c17882d715813b1e30085449d8b133c4c64cbb99761822761c11900513a3e747860a9d7b105c22584349d770f5c7b14eb986a23e6a751c637188d3a8600588a29ce7002c4384e678046009413080bb082d397e0a98f469ca70b5c1794def88d602f200fc01f1bdd38c676e86089c0f133c5514e0582b606026f7c0b5082d37661d884169baf18ec3164dcf89fe17ac3264dc583b23ada461c8c30e71370e7378eb69b8317f42a24dbf83ba073c2924db18bd63d047914dad87963f5a6ccc5030a75365e072846e9b133b44305405b86c6016a677c4cf153133ae7fb841699bf117c66cc7370e8e16b2666c45f0b590046008837a9977150c3b04cb7899e2a4a63dcf8b06f531e600e80b304c1016e31d805a98eb3d1c0ec8ece98e30f842994c69816600a21e6c3cd086931762348c598796100262bc1970179314e3668e208fd7002c3f54c5183fe14aa14dc29f0b8907560ea829b04c1016e31986310bfa016a623c5f70c6130ee160828081ab033406a4007819a001a122c0c50489118622b8460826f15c409b4035806a3af23c1c0590f05307e1a08f688ecb15d43b24133819e04ca60ec33b1ca5202e29887d08dcf0b7c373445983461162104c34904111fce31c8fe48ab7156c73347ed8c6e39ca3adc29b1c611d5e3a58862801f14c4007474b80ee01e47a3474388aa0a7c05e47418bbe0cca39fc1eb04e11cf639e87cf0ada1f4a39ec57b0ae223c2369c10b05e91ab60b183f6864b200439f87ed0aea205c356861100ee01e422f85790afa15bc40387b510220ab47a287e90e7a1cdc36987470b5a15fc2c087d10bfa18bc1a78363064a1f8239fc4b3103a15e42b784ad100e20443f98f450bda3d02382c4cf0ff11ab603a80790e0a205c2bb856b0ae61ed440888071e8a1cf4356826e8e0b01ec03c856f10221c143e8873f0aa2154c2bf84f90bfa14ea39fc73d0d5a01d403c826f0afa1ed2382c56f102201ec2c087051e451c1e1b1862e8e0b1cdc3a385ae8dcf0cf4199469d8bfe3c4234bc5e30a811a4e282856d0a491a162d98f9d0c151a0e16f833d0669016e229829f0aba169a007c00f00b519ee2708f7c8b730ad4106458f9bde37d42a58dca88c30fc482a4459820e1c1a1fbc47f09910e3e2f383ab071b143c014428b83aa397a0c6c0ff1d8d05de2b78511081e158209bc25104f504d634b869a81e701dc079818d0ce104462f584fb1fd2181a043c5310e0900ce05a80b30aea4082005c0330016017c02e808707de30e2043c033001604dc04380332071021e02f83f11a76017c1f58461071a340402f8427005a03240a48177192500ce09b8111028a002c0198086822304dc00580330222050c1f5805d0e86115c14541118066002c09b808787d6021c08588ea810f044425a403380660fac09b8087026a0514145438b8992105a145c05d190211846244135801604d4257811182220f9a09ac08700660fac02f848f0f3e12d46eb87690e3e13dc2688f04810f00cc1da813701da0fac0a18189010e12d46eb84990ece04d437f8e470cbe0fdc0168458810f021c27883e6810f04dc0a1879e806704dc0198143051500ce00583f1010e00cc8078e8b071e017430b842b183d031e34d82168067002c09b80870066004c00e85b91bca3a2c1c7838b0c2e40bc2be8efb018e0fc4030805d00a63164631858f18a516e61f8900e871f0e3c6f2458f838e0a1475e869d0cd204ac3ab445b896e13b2203c6390c59021e09b810b010e407402e800b07d6017c2038c3107e2118480d4407810e04dc0a28d96810f0174637800b07e2021c060858f1be2109c65a4087826e00b4032800b07e204dc01680b300c2017c029801d0cb2196c37386670b1e36ec6958df101da10642138def196a10fc1d18407010e1e0c2a3826304b6372a088c49f0f31002e0058dec80233b54305400b87d604dc008811108c2)) (q (ReplayFast.packedGroup 6 0xd04370cfb70c52211236dc4031e750af62cd82bd212e02f230dc16308fe44342668ebb21e904c609883411f150cae1a0816318d104c6370801f06562bec370801f06562df45108bf906823dec5fd82ad22362f6488b8a9b05ae235c46a88d1095e2f1423985f50c360d3c1b98ea70dba1b6c0f181e90d861ae4159831105e2140409781311d49186e31b91290c36311a195c32b0dc21c4488b8a9f144a2bf416b81eb20463b345ff432b8dc21c445bf8a2506823dec60182ad0656445c54f81eb11be2bf416b8ea720460d3c5ff87ed0b4a39b40ad84af22510cae370871116fe1b843888a2506823dec60182ad02c6445c54f81eb0bee443457e832b20d23a9a388c4af0e212b2e39787270dca1d1c1b990f10b5d1c461a09113219a1c424f8c4b314e91c861a0802321611c4678c911302b644a41a786e121fa1c4427e89bd142a27c44e88a0905ae11cc2fa87210c920acc36f86b70d8a0dd417883110286247a388c4b306823dec27e8acb15fe0ab41b990fb0dba1b7c39387111f8e3f7c0f58a8f147e2a0c49b8a7508e617d409783ed09492bfe57f8bdf15422f2c0f582d708e61dce2fa87731ef92b2e27e8acb16e22d9453284730bea07ac16b86490e4a3f1a87ecf192226056c894832d068243f2894c637188e443c2765095812e061278cc341226a1b8488991371f7644a408584fd05aa0cac19b834f1e320bc435c86dd0d7a1cac35b8f7b22762b2c4e8909515fd44ee27e9139142a282423985f50c9144e60f58fc69e332a3c51f8a83126e11cc2fa812f1e3144de1a085f71f6e124485e513585be048485e475581061d52899c2d70e4211c4832502b83d640aa390c2d70bea1c82880c1eb220144c60a9817ea25f3ac409f802305ce41d2766c3191d9944b6085814aa1cb0ab4872512b876a147a6cdc1eb1b3544a61a0817f214602dc0cd8e6ca24f133c50d512189fa153a88ac2d72221441e2678a949f6f3edc83a50f5881a42a2370c3410dc23e2e6348163095e433238bc4cf13751b8625986371ff215d400f911522423e2c37090f50e2e133c5f350f5899e287238bc1eb099e2fc48928af68dc343d473b82ad099e2e944c6845f036a0dec37086e30ca21c7c2d8871709ed43d62678637211a24744e789fd143606d422f84fd220e0ed47ef872d0e5e1c7c37284f721ea3a02883c2d7095e281c2fa812f220e1ae474382b2a20f1b143a3831121e216b2846c1eb055a441c22f8e230e8e1c9c35c8fc72119441e4b99107036a31ea7c5c6371ff217dc1a08163221a179416a832b099a0cdc211834f0302060c0d5810b1f160dd2892c2d71b49448e35e872b1f8d448688a801f223644842678b72a243133c5bb8ac913de447e16b911d83d6369288dc3411f7618dc7fc85f702c644342f282e5099a2114206842309a2060c1f3811f2165445625986371ff215d48899117218644542678a73126a26ec22f81b522330ab43a8c7510b65445e1a082df21fb04847c150fb855a388c87d837286570b9419590fca22b133c53151138bee058c23f86ad1a92133475d84d1081a0f9c854910ca2233a047c5cf8b05e1443e31b87ed08aa311a886c34120ea0ce423f81daa217139420484caa21311442764def88ca37ba883cad91f6a27f2882c1b51241440e0b190bca2030b5c81150ff862e395a87ec7ed053e096a87dc6510dc11c5e2bf84d11fad1c5638a87170ec61cec30385cd0a9d43e605d829f21e543de0ad845509d943d6268834f188d43ce31d869d09da18ca081c103027d43c62bf834f0fd9121e2438edc9cfb100c73e50ef8092060a876c2ad0b5d43ae398874498d30d8c63450e984361502873c5731b7943960da837aa1c717fc7fb50e1808608da86fc2050a553cfe156864e9dff0f1c2944da39e7e181a6cdceff05dd329e1e58522803715e400d809707b23af2122cda31b36329c627802b04894376204842c9f7f01f404180a1015e3efa86dc00b0f294366854833284a700740ef82530179435e03f802120e943560728e96a1a7133c4ca50d18a1207d429450cf82be3952401c8030ffe42ca866c5f706c63fdc3f6845509da02ac30d50cb8232125a864c45108a63f5a863c4ff0b02153a862c5ef0bda28ea861c4cf152d43062678a72a17f0e541158396a17b0d0485183352177066c0bf401f87aa007a85cc335066e020485450b780fe020419b50b588aa39027ddc0a10156070c7dd50b3868242a401490b182be41d2857c0a909d942b62678a1ea1570ab413750a985ca0b9c01450a783860602634c337066a02042ef8c68a14b117c71150a382fe060c06b81c29d7b3af421950a18866036e06d846ea12b0ab41b9461b8346425200fc01f08fe35243568163092e133408c811f0c3531a631d83631cda0cdc14f862e95cb17b42f78ae48c37058c1a09093081a186c3118fb918d239b284fc0bb09d94276199855b0bcd3fde31d83630c61007e1a08579213a125c00f843302de3fda00fc579003e148a84ec5790bc2148a84dc5731e1542662068028a12f07041cb4e8788e2175c7434ff78a463fdc2955095816e06a47364dad8af236b2849c5791ff142460858e909d0f3a1c24b508f8af20f54295426f86821aa436f837306f60d3c0d58333030a08fc042826e86ef0ab41a086a90dbe3874139823f010a0ccc0c2834f0356) (ReplayFast.packedGroup 6 0x1c4631d87d48dc31b841078711099e4182388c6e1041e049c16f8717099e3952370c12705aa17941a08163108a133420183b702161b8417886bd0e763cec11f83370c46185c1a085e502c6211426684e71a92177c30d84230146429a370c12705be04c418d8245868217940b1884505ce139c09e8d4905be177c30d906f01661e243d987db0fce1fc440a8711025e0ab468e420f841e049c16a85e50262309412286e103d642b2370c2ef0d7a1cac7d183b5092e042c3704245824e083c61282df026233ba107c131048a0cac8568131024e0b5416f82450bca0cac67782e705ca178c2ef820e8fab0d041b18c691fee43dc317420f83d6133c46788cb17862be475d85f500520f1424b810b05e6265435b812f0d860c4c811820f0a822fba3e2c12705aa4472122c131024e091485681310fb21f54129c5df0c3509160988253024e0b7c17285e5003e0d040f584cf048a2f0c57c8ebb041a2654897831b2101091609385e502620b5427e81eb20ca1ce416f82e5003e0d040b184cd08063cec11f8241076e047c18d820d06821ab40b183370c46185c1b485e5099a35242ef831d2106186c211871100ba09121dbc4970842060a129c12705be177c098881f1036133c30d8a98824f049c17582530262007c1db8c050f8a11f47b985ef15f91f160938253076e28940f58131180a2f242f68ed115f9136623e88b6876f136423e83b7024e094c3e289d10bde0b5c45bcfa920aa3a423e2c3b709fa049c325c1eb1c5e17462e8851a89b30edc093825309fa433426c8a09142a274426dc4730c99136609381eb076e13f41298ae51c5d0ee630085e7071b14341c643b784a604c40938a2703d6449458042bd8aea0f24719426f8a1e43a20f2c4811d4905360b18334824f094c390834121ae04c40938a9f11ba3f92093c341057a11f414582bd09fa1f14129908d137a29943fe8801126e28fc2f78e270ec21d9c3b4876b0ec61c9c32886530dca41bc2568aa114ea0ab40d88e230b5e161457f8fdf076e0ee4137843d03ca0fcc085812702990af627e88b70f8a094c1a084d9057a2a0c31d836308e60ccc51f823f126e17b409786090ec21d7c39b870f0a9e32a425142bd8682048415e44d9916e1f1412990b1150617b423988010ffa29944de8131126e38a451f87670ebe1dac097906f0ca21c3c3728aa1094612d415681b11c4616bc26c84db07d60dcc23182910c9542c627e908d86820484182906983c219ca45bc2530e420d0486b8131219a2a3c45b8fe5824239b418247c584a604c4551825302620d04090830511ca1c8486b8e6c84a7133c12946738ce6146a129c7c504a60d04462c47d0515094e46282530f8a43348468341183a0d8c0ad83331f1643e412d90691fca286a834c23f0c7613f485889cf0c9a1824238876103b61cdc2fe9121143216040889069143942c60f58afea11b2a5427e8341183a18ec1b18333147a08fc71387610e4e1cdc890857f0c5e17742fe8a930b02146454b9069876a0b3424b8169072d326e2ba846919353c9e2568ad88f8b094c1a090d71e4e41a423e8c25211a27bc4e787c5123a17bc16b8edd036a3a447cd810b069e125c1998ebb078a0774859508d984a41d67f48ac9180612b484650699e4e094c86690619f1641a450d89cf09fa0b5c3268e9108e2042c8308496a0d33e2c0f58aff20d1351e6a38fa2a0d33e2c7f2cfe515e93ede5318a3d1c4e1d9c256906f0ca229cc8528a969e4f094c46290cd137639565318a3d1c4e1d9c3b5906f0ca21b94681ca9717ff0ab471184f506f51dce3808e6b05ea0bbc08585d52256125a129c4cf04a50dde0f582d70ee5094e09888c506ee2ffc1298a99143e2fcc0f5912515f10a2e1b185ff213a1a72129c34121ae058c72a907506720a2c1294bff86ee231409890cd17e613f45e18a1f068243f40f58c1d0c760d8c0ad8eb106662be411f828b21f244cc12d8739039e153c4ca857f025e18bc68185fd1a1614c45f746e1a2460bd21bbcf27118a43f40988377217a12b40b18a1f16f642345ff43779e4e04c446290fd0dc2058c50f8bf316f62be45e181eb09fa44cc1bb8bfe8dc304c41a0833903061b8411f8085143e2be46cdc2d71b353c9e46290fd0e420d0486b8131023e0c6c834847d1f6e058c50f88cb03d617fc79390b09f6f17fc7db506982620c6c1a09069225e05a40b18b7b132a2be45e1910d836a04bc67c50fd82622a64866c1630dc142c60b481631ada2dec0da8994a0d3042c0988341066a0d3c3708a9916f6265488a8af88dc30d0419a847f0dc1231626788c49f1717b42f78ae2918b3e2c1a08121060a39540b1872121ae04c483485ef2162231473650b18682048418281e115fd41a64198e6c9f17133c098834102420c1472a81630e42435c46581f30402137c78cce251d4b0f1424b4e6d840207cc26f8e25092e0eac1e086a38bfe12d226fc1f3040200a21b0c2a5054214fa129c34102c60ce40ee833506c23e9c26f8e6504a50af618a830283cf15fc31d836f14361f144e782bd0bde287430487610ece2bfc39b865103ce44842d685af01a61a8a716c6390b2e1fcc2e18ef10b8119ce3958672980741bc57b4bffa0de2fd25e5c76304dd237e46f860a8c9b17bc3264aff8c0a237e7168fc68e230b4c06c80e303011a0e0b1868305be)))) (q (q (ReplayFast.packedGroup 6 0xc2424d82b281ab413c47285ed0c0a1d9c328805f00ba34dc61c85fd209e239480188e100c2002c29f857f1d12150446984f90ce616b4017843901a9418602f80611a253e467c88068a09f002c2598898800f127c003502985b60d44187501fa242078411f827a858f15dc32082c70b85406e2f384910609317602e8c5c9e930cfc7a4500d8af60fa429448ff8ae223fa7ecc3b508ae100221dc4d108753b5e04d8f289d5b15ec62848ed8af223b209bc33f026d00d60628034988f15bc7ec474d8c6e311a0cfc33d033d1a2602b8eac810f17e46cc400d8a621d340434007828e001c1f88e470d1200340018ed69f6701dc7d94c7b98f63b4a7e9c16701223f4a162c363072e0b146344c478bee18b41528c468db30104038458d8cf21b642c64f8186923e027f6c5fd0b4a18ba7f2c7f30b2e1b2477885c29f6f38b43644faf8a46417c1e14fa38692185a7c5c0e51d913dce0fd8e449eab07842904f539ea6181a793c5991ea93c8620484c69e130a647d74eab86ce0d9405e47cd8a061f32754c5631cef1d6c2a24e6d80fa020c2194e55975a133c5db468380fe01f405080ab0d0538ce1a88372985f141c754468f8292050c617465b8d1e196a70bc5390bcd1f5685487d49b5711fc24181668fab1f540144cef9b7e0982666c0a71e41332e0cb81669953066c0be4c718052057c85c4c2384fe0a0415b826084db090c1364c039b5632d41348dca97f7332c621901f18452fde23f84cd02e2125a5e5cfed0a9d2f26132837295cb01fc0408338921b184c0c248038106200a484c6130b8519c60b0867091ef0a4c12e48dd8216422a46bc2930532158a462c29304b122fe12183209177073c12f419f85be0c0a07fc19f01fe04ea45bc1a102cd200e1d480288877110421d47c58f8a271235dc6bb05dd05660ac817f033204223ecc15d09911f5608c815f21791f1652e824315691ece70790291c2d1d5629285e30a0e14241828117822e00a2394c2e105c600a2390cc39093e31f2370c6e121451c467ea830505c200a237dc121060d03f604d843081f703ec07e85e68d1b1a340c146e1833a05fa341c1c302f919c624684c88c9714bc324461b8ae209441a6809b03fe09fa1afc35f1e1116de0f5904e8b0b3aac17744798bca3aec0b184788b072b444b7812f16d5136e00587be89b3058c26644b9945e07ac55844798bca352487a84cc86570784119428b89f60dda129c4fd0a990916229875484830ed4088420f8b0231c20f3ca3303d62ada098c6fb1f0d007e093801f035a234c46b813117fa079c2f282d505be2a6c1228afa83cf049c0d6801f03ce2a6c510813117fa0d048378bfb041e11f41458afb16fa17bc16b8240841f06b400f812715f6049c0d6801f219a2f645e2847302622ff42f6906f17f6079c54d8bf914420b5c74886091b9e042c3b18bf70bfa1c448558b7c83cf0d040908305024e06b400f872111a6235c0988e6c835b049c00f81ad099e2f9400f8131024e06b4606834108fe058c26683b702422a9c39490cc835b079c267820f05be0b542f281ad024e007c612907304a641c2122cebb0bde09120f3c4cf041e0b7c16a85e503ce06b4093801f065641cc45f88bb1f163aec122420f824e007c86684cf15e2079c1a088c5035a049c00f81e7219a17bc267906717ce18243b08737024e007c1a083630e220ccc2fe823f218e2f8a0f3c1ad024e007c0f3820f05be0b542f2907320e2133c129cebb0bde22fc45d8245a1520f14806420f803e049c0f38e77041e06b400f812703ce41c4267906f0bde0b5c5b98be704830ab47488e2702162f2a107c1e7024e007c83987210682435c0f381270262007c267834102420c1445d8e6c83cf06b4093801f068211fc0b190cd1a92133416a85df076e042c0f382f10d821dac30d8e271079079e23f868302620c6c6128245219906b600f8127026241f400f8127026223dc47d82532199049e098812705be079c0d68a9f180a28947f48afc835b06b4370820f09fa079c09382d50c96274450a85ef09b6136450441ad824e0b7c0f386e1041e0b942ef82d50bca06b438885b7092e3aec1e28802835b28fc2f78a8f10021ff44de84fd14ca18243b087670ed61cdc15986510dca41bc25c847908f62a842a68f3b055a388c2c1858504822bfc1bd80d1126e07b40d686708dc3083c0f3812705aa17941a08163184a133457283b702163a4409382df0682058c634813106363094122420f8262079c09382df15461f1451341e783ce049c370820f0e52133c57a8fe914351ca616a85e50682058c26683b702163a442f685ef184a2baa107c1e70262406c0f381311212243410781268dc3079c09382df220e049c16f81e7101e204c107c2e705ca17941a08163099a0edc08f909883cf049c2ef82d50bca083c37087b30faa079c3ec45b78bc6177c1a0863b06c631a47fb86170c5e01fc0ad816909d216da0f3c4fd06820c7431d836318d23fdc317807f02b613a42bf88b7099e079a2dbc397053216dc2d382cb0e5202f245bc1eb20ca3c1426787491806333479347d98dc21f543d9820f024e0b7c1b1869d0afe133c83384ad152e29cc6668a3d1f3a389a3eacc250dc11ece370820f024e30943d982d50bca133c83a89cf0bde22da3d9c2df0e2e0b7c2678fb68dc3049c2ef86e10656) (q (ReplayFast.packedGroup 6 0x13442ee82d706a23a440858497013e211442a409f8c06016c05880a303860c6c1fc8d7e8007035427785e90c121d9c3288003089216b2002c1e1046d000e304876b0dca0dec1578375050e06543b086b90016014c04f86d700063b4c74882d706b9000e02981950d02196433b8e9f013e391c030805f00ba04e40018005007200b40878f7d0d1208546164139832a018402f805d00d237946158c45187e0c3407681388937003426880d50bba1f6c71387610d9a17fc3f884d30fee126c1a888450fbd126e42287df09920bf616d8fea836f1dac37287690e3e06dc27b80d306f50036301805b001a0c6c17e903d061f17fc3cc42fd801a17a408585ff0fe20bf4416400d801a0c3a144c1b51b0100362f480d50c06016c304875f0d860c6c05180b10386177c2fe800d0f121e4c3d3878d05120b5c31286291d22042c881878f06a240a46f185311bbd00362fe85e90c0618243af870f0d861d8435c800b0636177c02f8d7d203a042c1d382891da61894314800d104211ee0b183410669003616b812f1cc60bcc696831308ea111c0e3800c874f017c3f3910d0fb50c3e24c805b014602c40e18603016a017c27685fd06360a243ed88cb1a510a26030805f00ba34a46f58db918da360424e81470f4e14bc3c641bb8d9a0e1202dc809037620e405a80b100b613b42f485fd0c121d84393863b068e185c14488430afa1edc2bc883d03d63e1a144c3470c76185c31285e90bfa18243b086b90bbe177414484cd09b2054c187857d0f763fa42bc8860861f1b3435c85db0bba3b4c7a3810b047e15a42be800b0af20c3c7f4824311dd0c3e04587be85130d1c20184c50aea30741448ed30216108c0c1428988f6219202dc5e90376035440485fd0c121d84366863b00b617741d3830f098e132471b84030aea054c1448633069e0e14432882108f721ac6d888690ae215b43dd8fe910c10c3e1a385e90bfa18243af86c308f60d3c31385e9099e20cc46082d71c360c3a23dc63b0bfa18cc0198616874f18ec2fe833b06c61d043198211816a02cc7f385570b4e421c00f405b901203540dd88390422016a1d2c74b108a1de2108c5e90c121d84366863b09a20d1c10883a5105a134c41943a589a218ec2f486090ec21b341a38211074a133c45343a589a604bc3cd42118bfa177442284c70992185c0a98575051218cc1a78211070a1e3c0978820870b0b641914211905a191442b41cb8216022e1e4849680b720240dd883900b620b416b85fd115e18ec268836f0bd2017c3048fc30ec21d9c3af834f0d721ccc3618633062615fc1098211011614bc69b408b832a002c3bf80530ba6022c22283a507ca1bcc37b86d70e320d6c26e8ed31d9e11ec01c8646811717a4299405b8bfa134440480d5037617a426b84d309aa022c42188c105ae38a47e1875f0d860c4c0e5849b00b5072e146870f001612940e58649074e0e12045c0d509a606ec26888090bd2022c304875f0d861c3c25285d705ae0c4c297c52f0c99175e2f486090ebe1c3c25288330bae41842f4864a8baf177416c884510410a2605a80b30aaa169a045c0d509aa134c26b81bb09a2174c2eb849b00b617a405a80b1106638a47e18767069e1ccc879857f0a65016e02f805d18660184688863b0bfa177405a80b300a6131c71b857500b610442d38c79083e106c21190171a320a246988d351922342c01880cd0115202606a81bb107217743f885fd0c76202446984d109a61fdc2638e37080615d440a8db10822203a469c7db037620e43f8806100be234c46c88cb1a21236641c81bb11a61f6c3f885e90c121d7c36188d90bae127418948d990721fc42f481bb0fb618243af870f1cc61e22469c7db0bfa20243f885e900be234c298852f0c0a1d843af88e1093a0c2c32448d38fb6017c69b88cb825e1e22454c3ef1c0106ee2fb806100ba004c00e81bb0c820b3411b83470c2e15dc45442c780ba0b340308237002600747b082c7115315cc10641bb907222d442887af025e0354030805f0bfa240445481bb11a6232c68a48d380c2017c2988d129197017c2988d3e915317f431d88510f5e04bc2ee80b50166169c31288a909a6232c26385551c6d22a602f8d3c91330f3c8184839907217ec43cc4ad1d4120e6300800b107212b444f48399072002c2f484ad10560b5c43c909111d521e6256885d876a002c1ea8111113520e625687ea8fff17fc02f879f890a1e7a06ac00b1132035425688a88f3f138425542dd9f3a181a06ac0d505ba20e23c0c5050ada329a1f1c145028631221bcc2d90c910c2635c82d91d0e192216ec12f0f3d035682788e50bda18143b586e50ebe1c3c830805f00ba20e406a88d9042206ec1f1907511a6175c18482d705b60b7425187ff10ba13447fb88791872002c3c0805f00a60de47c8802d024233121bcc0cb01920de2469c0d511b206ec1f190610a5e20e4108904f0f3e23942f686050ed2194c3b086b90e4e002c44c805f056611c423b903918b2234c064814b0216125c1fc8d3a91a7002c3c0805f00a6190c7c8802d00620bcc28e87ff11a6080c6864c59801622643c0805d00a6115c84086431f2200c428e8c5911a5190e01786431e01420606680d1029d41d606a88d903764184298852f1072413c47285ed0c0a1d8402f88e19a7e189c3128d2f1a7a) (ReplayFast.packedGroup 6 0x17f43c1879b126e1ea44cf877703c23914180894912b20b542f782430c0a1d84366873706421dfc89047a98f06395a3cdc7830afa247c281899703d61ddc3c4ce57133d1e0e2be891f0ade266c28189970f0624dc88e857d0ade140c4cb82d9024e25623c1c783062e267a3c1c57d123e184437b899d0bfa182c3b3876b0ca21b9418a8969055a16bc1b9877f8afe32c23bcc1eb07791dde28189970ade237c4cd4741849a393a38cc59d0a751bde2ba80d50f463eda281c5030de715e474c46d79c4e2522292c1ff0af6149236ac2df129238cc4ac46cb8c72165c2b98fe50b811b1e22a8f088d6716747eb46a18bfe13ac3184667863608d2010c5fd0b3a14f200ec615030100660138021003a00641a090d8875b3f5c77887ec831303b40c483ac806b1a6c33380348a5715e42954447881a0eca007c447001d1a5606080688cf3062c06886788d1f169c22a86308d130a7c13046819c420d44365466d8c763aac31842dd85ba16ca0dec1bd0d2a1aca32ec347030119660ed82588c9733c41f88cec8c87076c730432385b60c8a2ebc9c31da6279a2e9c1a7028106ee0dd868f1841174603c807719311736013802505d20eaa2b4cdb5061a377a2abc6ef0cd914c6851819902fd14be06e81c289e3050409f80a5002e01c20d7c56d035d016602b80590625031e3c180c6846700fc11944dd81ee04fa26bc1a502810ef61de83e58b9a17421ded0430c0d0ede027820c874f0cf418243a38a1a15021aec56f1efd0d6e27e872b0e76407c28d432b99b21532188c04f10050c3e2708f2a858f14c46f642af84aa092c00f4287832e01fc0728eb2842b0154350421195b2133c56d4187887e0e8c1f240ef81de061c0ab41dd84ba09640ee8560837705240a38cbe835f14142b141ad8b22170a019c1bb0db9004e2c88562800b0aa4195400380261e6406a80b1014600140018875038606d46c14003800a004c3cc81ad116a1fc400180b5016200cc80e882d1d1606bc42b8ff709da11fc0b183b709b106be2f780d50016224c267835d114d001605880b5035e18ec0018013035a22d4002863109da18bc3f88061105a17bc1a3821510ae058c19b83350bc61504108421580160d744494005916a1fc4030805d06fe20b42f780051da100ce31d8013035a22d43f8800302160d1c30b803306c6215c7e7882c806718bc0198e89105a22ac7f4857d0f8506be18d81ad8026002c81d4013835a004c0d784b30fd506be187812f0c6e000c1f384d10c620d3c06a84d30bea002c16b83110d8a1b1c36686df0966225c23f84c902a60e1442a8ff71d0221c2009c1ad00261e243d78e290ec21ae40d7831b1efa07840dbc06100ba08e20d7c0130f5e38a43b087370e4e12d40d685f5000608540d781b6842b404406a41af80c20f3c0d787a509f213ec2a087a6836f11fc31d878900060abc3c7836306763f9c26c81630c5e100c2aa83370afe1ea411f8550835f0ed41e785190f49004e25a81ad0bea000c09781af036e206c71487610ebe1c9c361870f042a134473185d300260ed41e785191009004e40d812f1c521d9c3288012842b18ec3188ff7069e1f7c16d83108027002c030805f00ba004c00e82151a5630e469b8d33073a0a1c7268389041a08da143cd330062145c29583bd04561bbc68f8663019601a210ac05d0802115c0308287102a405c11b82a90b6506de0d681af0c7606dc163875304290b1e09783470c2e017c80b8d0c850f16d4163421580c201740f09045057e08da0dbc1ad05ae06bc31d812f096a000c7148fc30ec21d7c1a786b90e1e18c42688e6303670f2474341af825e002c06a80b10146018402f805d03860c6c80e83a719f230c4687810b092a0b5c0da81af0366348c44780311f861124146835b0cba1b520d6c00b01aa02c4051806100be017414384d107ce06b40e1878d0fb61ddc18d882710a240746be81b51c5217b4085849519f2310c6b881b7197635ec0948214874b115c1e48400835b1f6c05880b5050e13b423f863b000603541d2882106c63f9c317857d035a155426c43a5816202d414384ed09a20f9c1d242878016000c06a828709a6135c7fb87db105620cc41084b3074b002c41583a510a1135e14380d509e20a1c05180b103861e34005849d093e35f4809831a893b017c05180b10386340224dc653225a125a224c5ed1d250e962f6835d87920aba187c00b20650abe749828982163daa143c78d07ce21443ed80d5000638a43b086cd050e0d1c31d8ff70c2e18c4410857d069e1edc1c28eb7099e054c121883309961044423428787ce035405880a30636209c0e18288842b0e7432141398a1623fa087c47f0115027e02f8c27013e333c0a38cc2813f05140a48cfe80b7133c06a400d8bbe17740b1884506823cf2001c003001a17dc43c88b4801b016c001800d01aa02c4051805f0bee21443d781c306364432006c5f7111d000e02d80030f261f9c30185e9104e0c6c16b90912079000e001800d01aa027c3cd84d3061d027e2f480d5093618243b586e50c06016c030805d036a0dec154831b207a042c1958cba8007035400684f10bba003426880d5093617a430487610d9a0e9402d84ef0006027c005882b0c06016c05880a3109a11a40e1831b18d61e3204fc00d01aa126c27785e90c121dac37283750016))) (q (q (ReplayFast.packedGroup 6 0x18e415d859a87873ebc82f8f5f0786437a2c9c5950b2536861a487109b030f5c24b4d7f8bde2bba6bec1ab1f1135ee1a6817e9a7f182c0a586530ed134f6286853a99670ea420b4cafa0d208da655c08308a23eb2133c267196632ac1328cae9a6b0f2425a4d3183464422694c3c9086934664ff84cf13f9345677e82ee9a2316042d64d0b8af614a2683c57f035d33fe1a58f4e99f30d2c2ef85dd0242125c18283b51ea90fe61fc849699c715c4128856699c300a4289825719b3104478b4cd5840e048c1824ccf9e3200a2662c0a321aa03941888430998715bc2be801e997f025c1eb843281fb15f407e4cbb8af607fc6de42a5854a3ec2134c347072d099e1338dc904d2369a133c26b04ce3682654c1a11951001e06480069913102c64443a785be0e9a658c3f11865329e282852898d7039c6354295852a087a64cc44d09d932362ac838a991315bc7984c798a6e385a636c62d0bb61582635c2991d91316e1f68ee498b316ec2374c4d83b60982625cf95075d310e2858f94987f0eac7c74c33819a01a2616c639210d30ae22883ae984f0d040c241bd86e2062c0de4c21869a023c0c245c78c7202f47938f1d089a171a60dc47d0955306660c826904ca323260ccc8904ce341a60bc48510cd2b9631c86a0933328fc4e881eb15f525a60ce81c29293038436c490187e20fb463b46d58b7e164436a8fd709a20f9a477c47d20b9239615686808f9b15e43e648d38af2234a470ce271cde388246cc07d01023f12469c3d51cd9232e0f08dbc91831904457c3471e0d229e1a581210fc521e631c8469209121c6134826719a921ae19d8ae490d3205418f486580fa02047e64861828a338a42bc473201d213605780ab1a9212bc276483d8c72170a419c83d1065211e2b98ce0901320244238c1704ca306a423c26704d23132421c5791b7920f61b1831e907302b4055831f06d920ce18f882d810201fc40d4821810201fc77a481b86760cda40ac08100fe0cf47b648099832312c1358c5a8e3317f42858718900b009c01282e88fef15dc7ba47f1868e426a3f3c3d507d30fa447647df8bfa41fa3edc27f050231e437a47c3878a1034794452587aa413476b844b0f86376429247c387aa413404d833f0af61ab40b18181033a393475f47bf869207ec13d47bb89c21db23dbc40b0ac11ea6545845f14e11e862ea82ee8f3b00844cc479b83523e5a142c285042d1e262748f1c8f0725040f589a68b37166c2e147778d8e170237bc2d90dcf090c19346d58ad6164431b86d50b811b5e2b986371ed21b561d685c28b1b36ec695830d1bc1073627f85811b45031e285859d0ac50086010899f018e1bdc4ce8503132e14b40e6858d123e1b5c4b486d506920c6a36bc99b0b3a14b428189970dee26740638021133e1ddc2858563047e163448f813912b217f431d83150c5e24dc1a78dc30dad1b560e6899b0b3a14b428189970dee26740638021133e1ddc2858563047e163448f813912b20dbc36a86e71292314c36e46d58042267c49b86d5039a266c2ce852d0a06265c37b899d018e00844cf87770a16158c11f858d123e04e44ac82d90bfa1ae43668ed31d6e0c9c085834f02a61b8431a46e783f625243c485ef1d9516363ce87a10ef224dc18a894912d217bc15686070ece1dac32886e50a92388c2d783730316034421e83550b19073637b899d0042267c2a381cd0c7625a44a485ef0c0e1dac37286e7123e0ab41b98351003e2562373c783039a18ec4b486130a06265c27e8021133e25242f78e2f03c21ddc30387610d9a1dac372878912b21cdc7d483b50dce087611f821d0aa51b9e13d8e8d0dcd1e261a88e2106e608fc7a04783818e00840e6863b063508762018ed6839b140c4cb8021133e031c10e8315039a24da10ec021018e1ddc10e46d58ec2182a10ec969133e252418d85ef0c0e185c3b08349067a1b3448f905912b100860638317126e18dc4a482d70eee140c4cb821d0042266c88e8f43123d008610e80c7062e24dc76689690dee267428189970a16167409c8021123e088c11282ad03d6369a10ececd0c6e17f436a899b0a16167435980210c5e087478746d5818e0c5c49b863712921ddc281899705ae447471c891e818f031c3c443af875e130420b40c7818e25221d0c0fb0051031e1d089370eee031c4cd859d0a16158c37b899d0f3617bc11f86070ec21a9c3668e2112b20944722891f03c238721d0c0c71336167428587770ac608fc28189970bfa252436b82d70ef21d8448f86cd04a225641908e21069e3c444b441278b3a142c6e040c7818e0e8449b40c7824e247c7b980c68743140c4cb81cd89fa252436b85ef05ae1d843af8fa90c921ae40e4c3b51d0d031e281899709fa2564063893712921b5c2f787610ebe3ea41da830881eb125c0858344818f2524093891f06922564281899709fa1ddc29681cd0e563f7c28d81e1007a0c040638e4d12d1031e16d85ef06a2181c3b0875f0ed61b3415986c30dca388419183a120521b5414181c901ea031a0e6c5ef0399049e3c1812712b2090c3d485ef12911ea61da8503132e13f437b899d0eee181457f87610ece07ac39b8651126e154c201842d08ae388c3cdc9690c763d72093c2630a8e140c09389968f07140c82989968eef15f448f856f133618543088503132e) (ReplayFast.packedGroup 6 0x1e263008d3c8eef0d2466a469580561a521d1c6010745004e2b580128eab0ffc4a4471d8ada3c5237fc5ff0f11174603a85d08b130d2c3aa4525868231c2079c5771845015e02b80f289ab400c71643f9867631a21d7c4c51a610d4e0258e82842b0d041a688c4832b1314721416d823e04641c64125953e05b455a8353151217b430284cf152a1d843938195156618e4783847f075e05c424b83b507aa2a9c28c84fb1d9605b455a812514d60d3c10a8f9b14890d4e10a816d156a04945358e61032a2acc2ff86391e11085654f81251da229aa0d8c2ab0b1216ba0cac93d032a2a240b68ab5153e049453581b50c161d9c3b486510e3e12b453d845f09ee13447fa85ad069e15fc79b4195832a2ab42fe816d156a17b454f86050ed61b940928a6b03622a7c0b68ab50bda18143b08195155a133c54a87670ca21c9c0928a6b101e204c7318e230b662704154834d1c76026c38e8cbb0502296455381e1042a14820cac52514b205b455a85ed153e18143b586e5024a29ac0ca81b188ae117c53d83c9209a3bf449e4195824a29ac0b68ab50bda2a7c302876b0dca1da438f87670ca21bfc4068e231382026c10a83f514f60f24826893d07fe06d47fa81b118ee13dc0ca83531972135442f421582da2ad42f68a9f0c0a1d9c328812514d6388c4e0876b0dca1da438f8653093220441da904d099e2a5423f84b507f20fac49e810b036a3fd40d8815109ee06541a9803109aa0852292c16d156a17b430287670ca21d843938341003e15f404d8525154e13ec7c3851903c20ed41408ef50e470aa422b85b28e3b307c04d816308fe1f0c08f8fb90fa905b631b816c89df15dc71c416d985e2acc7838575153e133c54a847f096629ec2778cfd0e3a1bf4391817102da1322391c80f1026125c25783b515120fd47db8aac82db134454f84cf152a30bc5598f0709de33f439186e5024a29ac49e81b5101e204c0b6846d09ce3c9c79c87ec89df3c1c54f84cf152a115c277816d88fe15d46c68a9f024a29ac49e81b502da1ddc0bd8fee8eef15d423f880f1026125c3bb88f29b1b13340b9843082db0fdc0b68d9499fb2a7c0928a6b08fe24f40da8eb309a20fdc442817102da125c257841915123ac46c6849f19f930be54f8e3b13820494535893d036a12cc53d845f223130761a88e8a8bf73d2c00f418d8bf6138433d8ea3031a3f723a7c57907aa30bc81885e10a12125c75d8ec285fb0f547564125824a2ad44608ab3153e133c54a84b3068e29ec7bf845f1986296474c87470e9e1b3438f8c1d09ee134475183f7069e0bf45224e99824a2ad42fb863b11822acc40788130b5a15fc316862f063213947888eaa983b049455a83470bee203c40981ab183a0c641c94c1d901e0d3c1b28367148a0c8c0a9910b1e650496844847f0249130e2f285dd1fee130c60e4125824a2a242f68a9f0c7623045598605068e1d843b3875f0ed2185c36686510d861c7c6618a591d32117c27a8a7b079224f424b810b148a3c660978d3e9d3318ec54f88c1156616b42d9857f05523c6426884f7035609a474c893c9e33291431d8633069e0d8c26482fd14b13a660928a89069e3a62162c63b06760b12092ca9f024a1804883863b095e2ad4612848509c2132452c863102a60d3c5228e270ec21b341914125824a007c6618e4c824b12bc55a88c1155a3a543af86c30bd6203c4098a59148a0b6c78c8f31069e04947954f318bfe18ec784ca9f1e1218c2795c63b068e0d941b383811e56169c7558f330f76024476cced9116d3cae2ff84e918353c662ff863b068e2a7c407881307260d941b38f11017a3cb48834f11868e0b2c0e08398872718ec1c94f0989c2441a780c4e51e393bf687289c09deb413400f43af87ee19ec31c880f1e0e18541d78ef514f50ebe23483c9075d3bd6301904a9dcb34d424b4ed1836a24f2765c6c915593b260a984cc9d672a7c27b88c1036a29aa74fc10b183d1fde1a687f69d332914745c2db1cf139be7cf86069c8b042c8984c5187da39121e5c3cb18a1398e2be8e23138139861a78ff29c8f0aa4718470387aa1c0a722c4fb0a6504ce06781329c6717ac08883b51d2a1d84184875e9c3707ac8114d058a36209417943c78af210341e3843298b3113c62c4c8b882218442b385650bc2187c26344e389c61f623bbc7770b9530666828c191915385e12b81de85e70b641794deba0123e1a6b8cd711a1e051c62a42a18542087a1c9c3930c61368e2b78ff8994f0d8c1c98ff698f315b46534c1785b60aca3d0c4e1182d155e32886bc806f00dc1dd8557011114e60f58da2829f07ac39386b90f42146a02ac05700aa053a0dec53918f2075c1744133837a04ca254c4a90ba5176627d85f10bb1161616c858495cb3aac5728f269bc7168c3164d17879614aa1c9c63b072a0e4c363862e894317c425085349a0b021460c8d0504d6345a6f0c2a11e1d377e2fe86308ee31dc43184dd9964a06d458a4dc9830201140bf4dc38096011c0c14dc18486431a190c54f1f920c82291c5231e2a141c75e4dbd8b2236e62ff86390c5d1ea63d48a828f3715bc828425f804e096412f829f02ed0ebe31c8617086a10b474b817b08a2125c2ee85e1075e166c3cd80129b6b06a43644da78ae2094419f827e9b471c9c35c8fe10a35166e2c8862e8b2b)) (q (ReplayFast.packedGroup 6 0x3dc09e4003800a000c18c800f00a604840cf405380060f9c2688005001e0d0c31f80b1024211147ad8f5d0856107c0c188851f25003e0598002801713fc10740038006002c007844509a5003e0018005062a134a005c3c900073a840028003057e003c18a83890016136c3f5882b1fd21ffa007cea10006001416682a9001e1eac3ca90250b661d243b186050bde1e32007c00b00060014030805d001e0e0c1be901d0242405c11c400f9d42018402f805d105617bc0078d211b663194430830b028a048474887ea801f3a8402f8061105617bc0018005059a228405a8405055201740298d251a1e30c4693828d019a003c737405381aa017c030882b096a12643be8003000a0b3445080b5080a0174029856902560c346b88c551b6e0e44066845d0cde0d642fd885484770e741dd4003800608ec269458d8c823dc211dc00500c2017418a823a893b07843894003800a12740058ea1062a20ac00187eb0bde11f416b90910016001441583150fd6125c2c683d50e26226c7f484da8b1b0014005882b062a21d43f545198c7638ea24ec06100ba08ea051c78f0609027e090879280b73de400f4005800a027c02d80a30f4e17ac30487610d9a02c43c2834b0f1a0484851849d0b1912c62c090ec893b0d0402d80a30f4e001416f87a50609028e06a809f036a1464258849d0162028c0e1805d07c6334228cc4ad0a3112c60908002893b027c24e81b501a9001628c809f0162028c02f80050f5e12b406a81c3116a06d48028850800b146425880048f4b078410190150f491466002800b00b6227c3c28317024214623ffc57911351e4e67f878f8bca125a3c2c00501660c6a2d7c57b1c71146600588a3096a11f442e849680b7001402d85191d420c5c0594519895a000c3c78792874b07ec67f405b874a400c030800b0bfa150427c8e8900b6226c25688aa80b7016c030853f0afe146425688b28a33182c3b087670e4e194428c405b8016224c3ff805b112d0e96005806100ba38a43b386510a7e15fc1d290030bfa22847448541113613e42d782a9195d146602e85191fb216b21d2c0610bfa15042f090030a7e15fc002809f1c521d9c328860300ba0c6c1d287ab0b5e0ab41548fa50f090e9600286030636027c2f680b10146018402e80d5038606d41d2888b076a125c17f8e47046d222e02f83c919f6127c6c343a5813e38a43b4871f00ba0e9443e48878932220e30184b490fb06d427b487786a22f2471048278bd6209a43ac1e11e09209e2c08e6e8f33042c3f3478f8bc2177403085408ef70aa4389c34d013615f414041b789f62b2c28d4005800a12b405880a3038606dc72b87af013e1e640018e290ec21b343c68121069605fc0cf858d82a60c8c3c741b7836e0014269c4ad000506de05880a30386048480e4005836e0ed4222809f0fd6395c750800b20020014415444582420d2c24b85e5060506de6f2805f00ba06dc24a8c67121e436a0dbc05f00ba2fec86d40058bde18243b086b900c2017416b82ef000a38c2059c4af0005027e04f80b31cae223a0c9c45705b902ce0c984451106027c05980a300c201740db823b03c20b4c0ff901510f911160c9888b013e018402e853f0afe08ec1548e57111e209c2f78e6e8327064c8018882836f027c0db42138aee3e8a0c9c193013e01841634193904e39cc1f5809f0ef6018402f805d00a6134c315823b0b7616341098df31be237b46958c6f0326127c22280cd0cdd16360308dba89a7027c030805f0b19027e739809f1116400c44187131ce60174269887d10ea09042004875813e335444544d3813e222c62e8e72813f33f4739809f09a611fc001879387921982269c0b5016213b204fc09f19fa21d204fc49909a637943c980030242027a269ce7309a61c4e44784b189620c5c00144d389a6220c2fe84d100c2017429f87130a8215fc43e84f920ae21d42f68e2f201639ba269c4d101aa33f443a84d310ee11fc4428867080636c44434cfd895a39ca66ac4691ce5328612b833898e301348774c6986760d8c85b8ca69203418c29048a99d560e4a230c461190222a470646598ac2159c14f865888c311844808c7c98b743c41b94ae58952135c75146f98af21be221dcae51d5636e2003c43b18fe38547058d91000e34e262cc1a91fc5315e30a8434985f01fc62b4c239bae0db25c9c07500f63282589ce25092d2ad66808d2f06e2347a246c5e7091a122c0144ab396262e4c1a88b50902717844094aad81c60e0c16941cd8bd60732553cc630b56320254fc5710a26093c2b1486190c23192335c33f04a219aa42dc34910b51bc62468108887310e43788f248e8702043a14a95814a02e42374a8986760cca1d0c05d00820e82163cdf5058e36ea438c871190d1b1e31786c70c611016073846e830f10147578186835b18e40d64a7b8bca120424184df19fd29ae04d857d1d79296612781de948b054c019406788e6134c03349c1899e24d249ec3511d0123ce1a89110806700cc1ba48c582163d9242fc1f103fa00a2409c10907190646064819086470d44191481199a20f8c680468989c219ec2ff863103421dc20edc5e30bbe17940ed81d50d1214f2407c59d1f2917ee6d185fa89ab0d1c84b443f89aa1b22202c43f080920360738c58879715f41e544398872316a2cdc6390b35) (ReplayFast.packedGroup 6 0x13a43f5888f0c5e0a641cb44ab8bfe18ec31884ab06ce1a7a20fc3470c76185c2b787e30e46125c25a842b083e17fc0c18185061e07040df8ccb1f26179c7348763017a223c7f647638bfe13a46f14723868e18ec30b847f090601842158c3480c301840c142618c6242d43174221916e1a840b3414d84c21e9c130814d0442007c5da84cf033e2eaa110c261029a1c8c5ac8b6113d61de41108a5e8e4709840a6801f033e1c8c72a822118a91c8e5dc897714022ebc15681b51c6217bc56e42218c161d8439382df19f233fc0f0867309f22fec2f3414d84c205345ac8b610c161d84393809b05922d746d3866b045608820a6c261029a2eec4be86df14fa2ed40da8adf1e0a17bc0f0877b1c610536130876305d61fbc1a0831b1e96026c110872308f21ab4311814c8e4739541de860b175207843b383b5048f1c4c328822d8e464132110c2630a8e369c3358251045a08846e58c6f1b7632d401580c1048d21ce7be8e7b03c2042c61f464d876a3a1c32647ef97722b7416b8e271e0a17bc74887738ed6078408586e5187d1d8e13087630dbe29fc30587610e4e026c16481251b4e03cc0f08a788ec729dc36fc2df074909863f782610bee227436f8a5f16ae2c4c4f58b1505b221cc2678b5508fe3aec3b1911d16b91b7e44e87ef04c218dc36f8b2b14fa25f45da82d9036a38ec50181eb0d760d4456f476391fa10442b7816101ee196236fc89d0fde09844798a39095e22943b1847f14ea0ab40f583890ee62b6c4a286df21c91d8e2578a390ec6272c15681eb071208424e5c9ff13960ee44fd4a7594ea27fa589c8a504c129d64e589fb0772246251cca75147224c41dc84af14e123ce31b8953149a2c946ec84cf164611fc71d89db03d615243b986de914b18dc71d489d84c212bc3e047ef84c204841a587ef0dc21164453834b02423aec75287291f051fbe2fb86371d462e943b847c1964e2d645d78add173225dc1dcc351036a39fc745426184c2229444e8fbb114e1fbc1a687c086fb10441be4261962631a41dc826108fe395422c847f18aa0d34370810b18b9112e16c88f284c331a435183b916262e9c08c810b092a12d4270826108952e9e24b83b5096a138472a84b509c217fc62a8ba717520d342858c670bcd31a647f83b91626048424b83b5069612d463384e11dba33fc27c81e10a3a1cac3b3860b1ca92c4e1dc8baf096a13845894c678dc212d40d184e11f2531960a9834f0065317620283451646133c5924c558c161d84202814f1a3130fe7c48eed0e25112e72a84050ef20d144ed4405a18229d2130c34d0136413476b8a9508963afc23784050302029c38983d302ce074c3d08260974f04445d884cf174d2ece10d8ffa9753182c3b087271fbe2ecc2678ba8940b281453f430b869a0c2a617c90d0ee232a431843b98d460ee45fdc47d09690ee65fd8119023e30bc1dc802903ae0d4c18d80df8472037c11a43b9823e046440284b509560ee43d2869f016e02e40d285a70c692fee25a85ff17f6184c3b88631034a12aa06fc0df00e114c67588530985f0d2c09088ff17f712d42ff84ab179303fc2984a7994fe405453c47c18ef21f02502c1eb14092e960d090ba88771bfc21d4b13899e2e92416c82d112f0b2c44b4acb88063b2253dc6391ef1000e0018b128e87000c3a1490f800630ba454c00311511236001848c9027000c4094903800631a21a9c00306a523fe0018a7a8d8f000c363485f8006217a0b6c00302d90e4e0018392916b000c653474f80061d3a167c003059d22ce0018da09157000c655438d80060e321dcc0030771164e00185928877000c21d48a3800630fa188c003062122860018c6a854b000c152489f8006333a2e3c0030b8d226e0018f5e912f000c777466d800619b2365c0030d950eb600183ac8daf000c36b489380064362447c0031d55222e0018f8a90c3000c79343c380060f0a292c0030a49162600185888fab000c3ea48038006200a1afc00306bd1ca600187288e23000c3884479800611e242ec0031bdd137e00184de90ab000c854438f80060e3a428c0031fb51bd600186f49057000c7cb47ff80063e823f5c0031e65199600186648f5f000c77840bd800602f2014c00300511eae0018e248f4f18dc2fd42c99fbe3f1c1da81e105911e9628884868f2b03dc47f41d983b23ed23c9d0ff15b60ddc53a478f853a166a3c6c34b1ef11e160a9867a826313ec2f881308efb053c3a3476392320ab409e8389128919be27e85d984860c82143c00301363e248268ed7050e060a2b4c37309b708fc15483d289a715fc1294499868e3dea22ec6c10bb110e631c8e3a842718e410943e78a163aa21c8c34706b90e261a88ea686fb15bc679430b8afa026c13f42c9a09a3b5c38980e71db50afe001856b0b2218e42e080b50b7e31b42b08ef10bb6166a15bc2c30169083e7018dff097a358a0d6c8d701b20b4a0cfc47f120505963a390ec827b24c40f589768273000c47e816519c104ae2b8825119163d0a08bc5e701ef000c70440f38b3a04e206ac56f1fcd033611f8d06816b15ac0d640b38ade38da058c5710c2d0186665818480bf15e421a405d893e10e2029c003023a045a007c0030aee026c13f8713056e0b247c48183185e119c07e840b0812003c83780f2801f008c1268cca800b))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0409181db0e52037c35883c5044e12d43c4880d08c1028e2be88d9069207ec7ea81d50bfa0e3c0518123071a15021c7c3491faa0f141eb8729071e124c45941d583f6075411286b08f9b17f445a409f823607ec04f411b8f9a046a454c5a31151014604b805090731b2441c8a04916b0e3453b409f914e027c5ad8cfe8df70d2c37d450d8a1a121a17fc1e105fe2402378c6f109bd0c1e237842e809b0804026830690d323fc468481b8bca3a9458a4445914e04741e284448237046c23bc3e911050e6616d8c1708ee085a1a1c5ef0c0a1d9c32888e11c46117c59e411b903617f418a886906860e4c31d8763116a1fbc165839901ba21a408d82e308fa0c541a185fd047a137c5db87889037007c40d48d19d4a047240dc47d0bfa229c0908497078a047423e8121092e0ed41a58bc9114e182c3b087270d9a206c29081e1162a33fa40dc121092e229c58a8121114e33fc1d584df10361bc40a9907117660b6c4684bb3967a133c59a4b1585c2014c6c0872895cf0b8417182f91b023a9401448d1864e0c8c58a47ff86d60da43ff43e9914e0fa208dc5fd062a39447ad820102351f7e3ef80528d37086c5d9464985aa11ec5604647895a2b9c2f6907108fe0f242238ebb092e042c08c8e9100520b543ef45018bde18243af8a9b11a223545fc8bc505ae3c142c5803908eb043410b428d9f4e295210bc6c3025e39e418981c7051a085c34d86470a0211d432444478a1a0efc2458446976f0e4c1b3862b21091b9e16d86e687d3048447f808a8417162c782810b03c20fa20fcc121013e125c10581f8976709340ef4ba7974e1eaa5d8c2db064d2ebe31d83631bbd27fe42889fe975711342278c22975317b42f78ae6974f09345d941f7824207dc1e883c103f61c425d2c1a7034a18c23b6c4eb0ed92e5e2f785eb16052e567678f7d1581199e3338e1f04f526e60928a61149e26e482c8a3a96c30b6c7e548518bd621425aec5e12196226a5adc3d107821ca208ec11d040207cc5ad4ac3824a07ac7828ecf15850f3604b83cc823b0d2c78f8307023a1ca25adc34b00a61ca41814b59939207ac56645898a560f642c44b578406423a428c5ed0bde2ba21c3c34d02be14940c18e4f02fe023c1c3871b10a107e60fc87aa9653049459489c2965b162c2eb8125165329b44708a5a9457302c5838a2b168e23845c34b27863600fc11e4b1593e62e141218b1a96270aa42bf890891c3090c4704ae18232226a56ec0b7213d011e023804b03092b6e1218a5a93ff345c4ff86f8958f0f5438e43c38df204641e14abb840a07d4014429b84b60a4c14d446788da119c05e458d859a163215ec2bd10f129fe22685c089c7121427141dd83ba159253bc7ab0bcd242630a890894eb0d3413f47af8f5e170252fc04f21c10af62bf854d08060af244ec47f113929360d480bc93ff078483646f182c21bc24f5c5a50b4602f24edc119005122768178e9a821f1124267810b021e2dca3e0c11900051e4e085810e85e7078408582f28313050c0c4466f882a15822e3c8a711fd09e61a68e12842306ac6bd414d805e09e202dc05b0bee37542e3821100b605342ecc6d5003d171e0a68c2d042329d40a6805b0bee12bc3e082111a923c0420282cf093715d42e3445d86a219ba1bbc3510bb1084687f86d5095e0ddc24d821116a62d5452f8b5b158e27ac23982d908ba3ed2108c4af0f26133c1088b95077225ca3c9c9ff17622e8c5cb84fb08e61e4a24dc7f3113a1b221bbcb15149a2c9455d8b211652254c4ed81eb05ae13f40da812f1f6a351c1bb86bf076a11c424d4a75887205322e3c5f70c7216542e385ca880b139c75181a107ed0b462768770827b0b4473a405b80b623040a6405b80b610144bf405b827a053431c805b185a05322e3c46d0b8d28162ba843e92ef13ec719413d940a10140a68953027a10e448c413d92621e5c4bb814d027a3b3c80a86b712f23b04364843f069e15ac75b824312f52816501814c8d7716442e046a3896a13be2ff84e10c6110160a68639140613bc53a840500b70d0402d44058c7213bc2028b61140a29fc5db8b2d05b206d435186ba936f090c89044058c7213bc25a89b714ee1a247f4840494ef18e43448210936f17fc4f589b713fe276c0da84cf14ee27f253cc403099929d60a686390bf629d456e4a7789c219ec632863089773b3c12186bd18ea1cec25d8f3a94eb2d645dc8baf164e28e60da8eb8940718e461b4a018afe1eee3dd84b491e71a3c31744918bfa240a08dc491023623ca4e5c5fd11e70e342f348a384863cea084c1091b0200a244ec1a9040f427c1b641f78692125c05184830902081c0fb802890370bdc10081f30f56000c08488a28e470ad416080bc8d8f029c1518071046d1a8e5968b6106a22b820ccc199028101766f68cb51be637c4695805d1bcd08860e081bf1c821d0c0b1881a829b053411084ab8c7617ea24fc4e9017908860a690270441107e16c911c830f339c6748cc719ca12f424f8186870718ec1c186c68443053420f84910d461c8c0a684ab0cba107c08c863b096a088427080ff1fb912ae35184aa8fdf20e444744ab829a107c0b484b50cf6048439183470c76185c2b78495095613a471e842f1c8620146754723829a107c24883470c7602440ba816f00fa12d42ff84ab09d6) (q (ReplayFast.packedGroup 6 0x26d45328a4b099e090c5318f3b08060c3a011c02303ee00241a685ef0c0a1dac37287690e3e1d8435c810f027e082c02d8fbb042e082449c4217869a3eec1048aa91536117c0da887d1d7213441469072841715f41a682c310ca10fa09fc10f069a17bc302876b0dca1d8435c8603063604fc7dd8209154a09ec55442099cf6042c086413f8bde18143b086cd058604fc1e981e1047e3c14710906f14a9043e2f7810e83ef12b4004415189d6127a011c009095a11f42f786050ec21ae43938ebb004607840f88fc714ce22040a84023869a18143b087370c061c4c0f782a900b6008c5c382dd08be2df20f7c2c30aee2c9c14041519ca62e5408581e50fa904fe1618577046504a6104857b0b1100e658389d309622c0a011caff09fa085c7d440098012008c01c888316ae27fc0944039804604fc5828009161600e442886050ed61b943b087270366054409241b3848219820a8cafd129a06d4582831506f60aa424e8f86827f11dc01c80231106002442886050ec21ae43af81b3027e007c0a8812883672144520894b16062bec7fa8f2f069e133c57881b31b9e0de4324413f80122144087c3130c0900e6011800910a218143b08727159e2b445668f2f1fbe25a430287610e4e2b347e381e11fbe1cdc51b821d16b1008e441800910a218143b586e50ebe1b0c3b086cd0c0600e41e78b571d5a0c6c00f820b024a26e40118501025a2ca2011c125125e26d4525812f048634ac0118dca8073220c1f48039027e002444181ef003e214430287610e6e1d7c41c88ff03ee299c5be810f163507de27f8227136a292c6e082bd14d907be428834d1f7607dc1e4860503de299c3a78b8283df18143b087370e4e07ba09fc0391106002442886050ec21ae45c2813f003e27d41e48661158504fe44485830c060d340fb8399063634aa01cc8830012214430287610d9a1c9c301864d0072007c26d83e90636224c1e484ff003e1d7c36187610d9a096c2498c1d14a62404267813f0ba619c452844db89b63f7c4688969876a198226dca0b20b22cc201cc64d11060024428834d1f7607dc1e4803909b524060978d2a8e9f13fc12d40398c0a1d8439b8727007213fc12d8901127241cc54d8f6b036a1d3a01cc6050ec21cdc393875f007207be7e384fd03dd136e1e486050ec21cdc39384db09fe096c4808a848c9b220c00488510c0a1dac37287610d9a1ae44b4801f0792198409283151efa193451446618b8e19824b4c88300122144302876b0dca1d8435c834d1f761fbc0fbc34d03ed24060f78fc6843b0ed410e450787aa15ec0ff8d0b201a4344283811f13b523fe27f87610d9a2984468825b07aa2d9a468c01f044e26e245acf7d0f2639ea449c6050ebe1b0c3b086cd09b600e400f82270926307452b40398fa2268401c8aa490731f44534896d00722da226dca87044e2f3a13dc1cd09b6209a119c27b0502387c11947ef90e604923f2c8a702420e94051885a8f2707843cc425b8ec21ae43af8e87201d00e678280390b15008e09f8141004602dc12d474f82163c62385c58118a23442358c5e5162904f62ba813c8cb70d8c3f7464788a2312a1adc5e106b507e645381f88a6b0a5c556452381ca25a223ac07717250ec60488cc4871b15e4291435b876232320abc5eb0a6904b6469874e801f42dc449400b8be2002a004c8831b5a027c44180090252182c3af8761001e04b400f81511082191a0a8c7270ef213f47ef89cd138e0ed42f68308825b0d347dd838f0c8d003e04f8883001204a4301831b07d6182c3b586e515a225345828aeb026a2bf40da83bd099e078400784748253180c18d83eb024a431451b8a3b125628fc0da84cf147a11fc0078497076a0f3c7d48a40801f360c30587690ca6042c0ba81691a7e054465a8d5f025204b434a865b02ad00264418dad00120e3404f86030636182c3b387610e4e220c004835b069a162c782810b03c2003a1adc12506b60e3600f883886b70d341cc8d2b00b224e40978a8480b30b0c2bb8fc706b607842bf823d07fe1712004c38d0bde220c305876b0dca1d84366875f0a5a162c782810b03c21ac41138059079230fc7b5801f001241645d946b19e0a07842c5810b013e180c18d860b0ed61b943b086cd08ea007c18a8a29170a193643b8b44862b182c3af86c30ef20c544fa4475869a0e646958c3f0b050e6626e8bc8871b027c09285ef0c161dac372875f0d861d8439b86cd0e4e14b41c684fd1fbe3f1c7a28475007a007c4dc8b290a021f944978399149514062498c1d13664394529449392264164496438d813e220c53390730f260e3223ac125071f182c189c7610e6e1c9c27e8fdf1f8e085e1da81ef83c2087209acb050ef22752086c34d187e026c0f081fd03e2060c5ca815f113d016643f896b16ce00e601c86c305ae016423a40099242282c01c875f0d860b5c02c87610e6e04340978217062600247ab870b026a07ba10ec21d06150e3604f852d148224e45428f19036a140218ac925003e27545078c1d13c9089e30587610d721c9c27e864d1fbd064e09088a7062a21a2091c57d012630ea08dc2a90325027e08d81fb013e0e9c16f881506923f540918ba71395076e7018e0f07de320a0eacdf918e60fbc6fb40a38bca2b9a04fc11b03f6027c65d860300b615f446c80a310b6) (ReplayFast.packedGroup 6 0x171c45383e9179207941da8049096a0de43d08edd03c207cc27c81090c16054c3b0876b0e4e1b34372851d0dbe41c4191906a8c9b17f42ce864c8dbf256c58d8b47167a43944f043c182420e9c10081f305be20540c986610faa0f043d284b48d3718640bb46898446049a325c64b1851199e2ba84691a51017e22b805e8a1f143c34d451b94f2094a1fec3fd0a3501b603680508c9b142c73b8f948c930ccc0d08338862b2054029850b0629183e07f817e893b15c43df404985c60b842f1834b0fc6127420880488b5730640a28808862b086c70b430f8086125a12fc315061e30a2024c34b04be0124030458991ee24222c1c04300e1146e1ff84348a0f235c169450181fe12a41fb44f79692090c51644e39db610ca26dc1fb04bd12c627d85331f0a146a24fcc731bf60fc46fc4295847a0a5411c449d8ade3c5c17f85608927029c10f425f85be1ca412f83da88ef02dc05282d287b7178c1ed872887c714441edc40f1e2d0e6620783b2871f133c48e430788be13da057c07d010602840578306850b38441428c8486f3125405183048687364c1f88d8e862f108413e855f1ccd0c568038810862715ac2e543118a1623ba187c3e318710bfe14f82588593158c2b2808301ed0af67b78fc6852700b40158c86851b31fc62f854b19090a161f88e18838f071c01a8284851331bc6f883f11bd909ee267899284b70a642d34241825e34b469385ab1a3908ce2fc83170c1d08b61ed811f1ed5089e46983d516b9085e389830b05263132109cf3b22420e7c22186ea84230c3c33d840d02c200a2105cd351ed5013e38983d3209a03f40e78081009e0ea418885250ce2399a104c5970a7d07de612868883df078413841b3854618ba09ac289211504a60f087e682373a443c98f04821f17fc31c8630821b18143b086b9116903d67be81e11a2d027e20684cc8073047c5704023a09a200c07e40098046002401c809f16162d5c30587610e4e2c144b4904080b308b438940398046002401c8b0f15a22534305876b0dca01644ea8549036a2bf202cc0230012253407a8ad10c161dac37281ff00b103d656881250c161dac3728b05026a0ef40f08059821e2bf201cc12d004600245828439026a049404f81b3161500260118059013e2d5c33083b500121f9430587610ece1c9c3288fdf00722b32004c02300b210e400f8b570cc20ed4004860b120e046a02cc10d00b2008c00f800908fa0824305876b0dca04a407a8a2b12962bec87289d281eb182c3b586e50ec21c9c7e380f5133224ac4d890e5148d04a651b80f515990436096800908fa016400f810d0c161d8439b87270046046c7e380f5133224ac4d88a351fea090c1a791210afe36e208dc20b20e103d630587610e4e053c7ef89c7076a03d2086c059004628dc4e4801f15721de41a28acd02161be202cc34d1f76141c1a68fbb00460164305876b0dca1d8435c838f1482252c57d81b520e20dec154809b0e2604343e1811910bd0166004802300b22b4c30587610e4e09ec2568acf059232ec5664059869a180c0948acd09fa180c18d860b0ce61d843b381e10e4e01640f740238236008c2f786050ec21c9c00481f7051a07dc08d80230bde18143b586e50ec21b3435c8009024a3df473d810b046507de08d80230bde18143b086cd03ee027c5ab8121044e0c8c75c8153042107de08d80230bde18143b586e50ec21ae43f741239cd23b7208dc0230012046c0918b85048217bc30287610d72085c092412393ea17bc30287610d72007c1208ac2823707dc0118b8f0bde048c08d8b571709046e04f8b8b03f618143b0872720820ed4389811b2099048e0118125004600241a685ef0c0a1d8435c8b7f04262c7476784cf03c22ddc389830b0246138c79686f484272dfc2f786050ec21ae42678e7b1d3e2dda0fbc009004617bc30287610e4e07dc109825b051b11f45ab801f051a268c5fc8a3916890a3633088a702420d2c75d8869078a0bfc388425b8426008c120c09f17162d5c33082411709084e0fb85ef004618143b586e50ec21b3435c8009024a0b5c73d82ef0216084c119c01f04663ed443b8f65168908ce5128925127a2792109c12513ea3ed40968b8483ef084c0fb42278cc21b7c1da8b4502222d2a0fbc34d058621942bb85ef004618143b086b90c0604947be81e1087e07da10bc8c51cf5082600f82168047008c5ab8208843b117c68842098412008c00f8009042f11f446985791eca3aec1ea811921a2226c1748edc8413008c1a68fbb0a0d04a60ff8cbb02520d340fbc2c30aee199a087c1b50ef60dea011c023021e389c3b086cd0e4e1f940048661076a007c7ef8217027e2ecc47083511fea288209fc5ff0f3e03fc33d410f801217bc30287610e4e0484330834b17920ed47ef8b7d099e17fc3cf8b728047008c004810f03ee17bc302876b0dca1d84366813f003e016c1048217924241644ad4209841227845d983431456082e31c8688841323841a88e81144104fe23e85ef0c0a1d8436687271fbe089c00f83b50926125c085813f137a4164529413f8bde18143b586e50ec21ae40da84cf1d720dec52889b3055a1a2431c8b2c821f17bc30287610d9a043c53389f316fa007c2678b1b16e61e1437b410f8bde18143b087271fbe0ed423e87370d72007c24b810b1cf6))) (q (q (ReplayFast.packedGroup 6 0x68c85f822502fe3724085816d0c1608043b082d50d721cdc12282f10bae2b6c890402f8c7617ec1a3875d01a60e5c47b8395063e3c3417b860310a204ec05b80b911e6169c85f8225046217742ef85db0c66174c75d81df0346182c08481810ec2042c08c842908461c9c1228029096a0a3446f8fdf07360fac01783bb0dde198c0348c330192364a09dc3470c760e5c1ca82f7112e08c40f984090856100425a40d38c7617ec1a3851701a6147c256805b08fa12b417b83470a3a04ec1588ed882770d1c0c0842b085200fc23040d381a617f431d85fb01a6180c1b3831f05ee04ec6d582b10812196c25a83a380de13e2158c42b20ed04ee1b38365068e05fc3f5816d0b4614ea069c3471e1a182c3b087270c7617ec1b3834f0eba0dbc29f90411f0e034c085817f1b56418a069c03d09f621443b386510e661d8412283a30b02209c0e6870b1a2204ec299828301a608ec15886b50dd90e8e3af86c30ec21ae42eb814f0a1e291c1d18a8a8a7f1d7c36187610a7e24ec5218a871d16295a29fc6cd0d72053c1c289e288130d1c0c2865d023236ac0b3826589ca3c82122c125029e3a4c4f2413b8e6e053c13291210249048e05d840911560914319410182760404091452189ca168c7f1451f9dbe183a287c737029e0494496893f1b8224ea091c763024503860708e968a1b02f442e90dc8a0305dc7ca8257005113e604882cb08d603a2030c60b11be1d8409287270a86148408583b51ed601821c2ced31c8a0e12252c4a50a4913ae3a7801289bf15bc08e87b682731214004409983ca11fc6c08138812715bc19f82511b4e026404983e300fa215400786490ffe047420585648753369c1d4809910a90f961f290c4894b095c00744858b2221e2222cacb1e750f962f685ef07ca27321f4cc9b00b50e9e51189d114120e9c50a43e583d60f921e0c63906250ea67a48e8d026d0e9e27d8856874b15ac05b829d0b2507260e4900e87473a2c52d42b985960ae441980bc850f0d3414343878a16203a09ec64102790dfe2f0864686b7114c1ad437986fe20b2110c455044104260f28108837b01040de434b8bfa22a21a4c2990d8d0cf60208e9a862b3d8c6eb430d8e2e26f2182c825207d0bee40285c88073178401c849685f3005c08f806085ef18ec71b42df90aa00a424a83868527095c3ea428589c2438a0d7c591035d055e3af870f0ece1ccc1f08157061a1292119c1a30179088e2e48ed684071184200805a8403179c0ef87aa83f7029485741f3889e1134319405d9076017208ec5a10b3e02f208ac63b06ca3fb2075c5ef05b6195205fc5e31025028e20888fd0996178430f879a8113022457685f1161902262f985f517a9014e2c8856b1e2615842ed874e809318ec1c08e410c61010602480eb00820b7c40a80490eda143404481fb0a1e014c1d340898092010416f876d0a1a02241d38315003d02260208815023a0b7c19e804909be1a248674041822a12bc2228049022a01042428fbd01120be428687de8113045402084e11f7a3dac44285010752028c05f40418242064c024811500821fcc36484eb06da15d42ca4041809204543008193008207ec1a48fd5114e2f24030808f012a07cc2d2808883e707ec0248789116501060c9811508fa0124020823303c207cc101820105f61a2411182f7074623bc27c88a70cc212b45e487cd076a016c084815902a60a1428f872d0e5e1c7c372853f11de13e4300857f0b4a168c05e8c1b012213440c281ab052627e456a8b1f16c22e42149c37506f62acc18382ad144d0a166078a2d09ee2e245a488e5161108ce1a588a706f2198208ac0490eda03ae31b8232817f0d2c3788304809343fc024408982a2306a024c04905be0e94024801f07820122032c091086501261a5804103260bac09083e9114e171c5ab866103ca016c40d88691b02280c38884df045e08ac07581590eda17fc0918bc921461d7460d84e90c46187c032816b084e097c024849e80cb2f240c28d970386192c24f8285017e2acc5538293022a19f433f86690cbe022403286df19791db61f484b48e9f18e41e8878f0dd51ca63a685a68df7028403846f98512016a258c3e109611bae31c85910dd6166a27bc4f718191ac6229862c8913159c2b085a11f55048e24481228d371db4167449d89521dc20d9c21f054206ca1edc35113d10f4633a8e9d0c5d0e861b688f2809301244b8430196860d4458042e187a23daa13bc5d30c6101264b18351129d01060c9804903f60d24004857111b201042ce849d0d620c02020c049069207ec24e830105c2178c2ef885b032600242b888d90d360a5402083a107b6103c1e2827708651a6e37c849d8092064c0048571069223640fd8fd501461ddc07b849d044a296434d449d8092064c004857111b2028c3bb81fb093a093c34dc3491c563f5405180f700521a6c80d46f98326012400481fb046a387c24e46f589ce1f62375cf0f0c5906ee0dd8cc91882051467b404996ae012236fc14519623242337c87119a5164e2c9856289b70b2404080f70cde00a2181c3b5208108467de8210809b344473e8db08093064c00480490696048437d8661114e0c0c02684da8d6305dc35840498326002402486390f1914762ff879e809301240c980090c060f02024c1930012180c1a581210cc2) (ReplayFast.packedGroup 6 0x279a12ec5f70c6e12a41768ea284b3007c12e421582da125a106c02f001102060e7834b0ad602042ca825881030d2c1578341039e020414d8467042a056c6e1820c8697007c45d4215a136085405a429b8aea073c0ab829a841b073c020820c848b067c2088ed704890c4e45885e319c507e61e781f885f307ac17c430d83d60b6427e81531b561bdc83286ce85f3010452442f39252090c4b142ed834a12720cdc19b033a3a8a170c7ed1bc23f5a164c5bb07590ace56b86811641096e0c2825b03050a9e54a8c990ee10a8614b87ec852720341d641978c2624340c181970a5d014608f8050851b27cc8828a2085131e0c494426b8e523f5a12dc1971e3509162bc850518f21044244423d8c0a1d9c328804c84730ed41fa42359eca0bcc421421f8a0a1e6a074cc8710e209ac66d4005800a14c2046c11f18e2125a035c06b011a03a210ec11f05c1086e285840f03e508060f584b083e70f141d941df9d761f5206dc4fb1a09002e005821c80bb311c02e80db1cb5002e875800a80a30f5c02841dd8e4e14e482a903e83930b242b384530549045e31c85910626166c31681a908cd01b608b843900d9045e0368639210601b408b802f001215bc23485910c06014c20c81871d7612d424b8dbd0bfe046432182c8830f17742f084ea82eb15bc1e2840f0859045e301802f001201b408b80d381a612d20abc6390d75045e036802f0271040635c86cd0709034e31c83130b221bfc2df869a8183093c185406d808201b2051c40f005100de060803680db00bc036800901a610442b78e39197e22140518c8b0c3e058412784da81a700bc036834d1f76026c004856f01a6142c67980f30b3a17f420782f9153e00a43d581190d19034e301802f00da034c18d84b508fa3aec08081e1202a0ef465b41018616387c06f40d3805e01b41a68fbb0c060c6c00483c91dae103c070871901a503860f881fd0f82217a069c09b0ade0c2c12783fd052901b6017800900da3524091406d805e00242b7860301a60d047dd80e100da04046798387081e0a4c08f83d71869040628b805b005e180c00483410636045c23e85ff1d760cf406f8e1f03ae0a841f1800e80db00bc0048719005e180c00483411f760c6c03681e1202a32da036c3c90202047c03641018ade3fe41a081010bc2120c24085010c421292080c56f0792027c7fc8341092e046407b85070a0216843108619213a0b9410f823481c300bc30180090ade034c1a08fbb0c161de41de81e101c204046798387081e0a4c83d804902772a5475f410186823eec18d810108fa17fc75d80df1c3e075c1f187d481c312b438c810081a700bc30580090c9a145c09d805b005e00242b78fbf0c060c6c070847d1d7617fc19e80d2827700bc00484ad027505062ce83e681a7037c2ff80d303ae124c038413b8c9a0382091c56f08fe067c2088ebb11fa219c0b080f70f36189432c4117805e182c3b586e50ece19440808779022e2a3c6818a62822f214401784cf14ca2a8451f8a9d15063cfc27d847302ad040618687610d721c9c3af83a7099e273c50c84fb03924102070c76b0dca1d9c328875f005e03843bc8101202a29a454e8bff155d04063b586e50ec21b3408084cf147a294443b8a6282031dac37287610d9a2994078ca3f10ee294a070c30d074e133c50c897713b9034e11e829504720a2423b80e70a26137c775402f808200ba04fc46b1d2d01a62b782f680c311fc132405d8ade02ec205805d03b9015e1cf805680bb15bc205844f085900be28c802e80ab03840384049823e425201ec7ab022d00be31d85fb063e145c01781c1007a012425685ff08fa1a743188ebb067a0d240a84049807a00bc31d85fb063e0f9402485fd0c7617ec18f802f007a0f9402485dd1d76176c2ef83471e1a1d7430587610e6e07040df86031a6a125c085811902d205d4122806103c2017405e806900aa100c1298f3b0afe08fc87982a7081a086401440558c760d1c3ae81bf0382017424b816900aa13343aa90f3054608da034c8f71dd6096c0ef90f3013e00a202ec1f3024601562178175092d01261a3863b0eba17ec30587610e6e180c318862f072615fc22a8049041611fc08581690a36091201ec02f038206fc31d85fb063e0d1c3ae851706ca223c01e85ff02a2040460d403d805e070431d85fb063e223c1a3838106ca06fc17b8603028200f42fe834b1756015402e8d35085d01762fe809702ea05ac21580bf0006086c2a2403d868e3c3431d875d0bf600bc0df8141063e3a7429a838106ca180c25a83c910ba00f42ee8629092e05d402e403d805e06fc1b2863b0bf60c7c30184b510ba0f240e0888f00aa10bc017816b0079015645586b0807b18ec2fd83470eba00bc0e0831f111e442c428860b0ed2194c3af8761037e05041c081ab05ee180c04b81750856108c24b800308e212d40e283eb01a618ac078806909fa237c01e82b300aa0bb43c340f1830e3302069c02f05ee18ec2fd8423068e1d74305875f0ec23a741c0858f00d304940a79127074d00f630587610e6e1c9c27e88df1fbe3d14159803d01e21ba41cf839d1bd100be1a3863b0eba3c340698397005e17fc34e86a105321a3c2d182b8805f18ec2fd83470eba034c1cb88f705520e5418f8f0d005e17f46ef862f0afe168c1f28e6f0572)) (q (ReplayFast.packedGroup 6 0x7841e484b30082013403380b5095a04dc0ee898712ba112426784da83bb0134020813700ce1d840a78977122a091c3b341378082019c3b0814f005e04dc0498916826f01040338761029e04dc1e3838e826f04dc1548010816b1c64026c4ad009a02d44c38dad041a261205ac4ad009a010403389890bd63a546d887610ece100c39386511a22115c05a83c91dee261489c891a809b12cc11e85ed0c0a1d9c32881dd0082019c26785ad08ae135c3b086b9095a0f2425c84dd003e18143b386510ec2257402685790951137616c8e870892373c26dc10b0416263a26bc4ad096626441e4820b209a0f9c085844912bd12e61e4904c873b010403341dd896612b42f686050ec208f426781dd06130dbc00441dd8082019c35c81dd0b02263c4b6820b0a320d0c08583e7005e3b520eec04100ce1ae44c8896f061211fc10585190686077408583e71da90c264b78519124908f66d683c90bda18143b0804100ce0c244d1814f047a2492184c04100ce17b430287670ca21d7c3b0839d0952112418484cf021613f47b5898c8953019c393895b1f8e053c0f0805912290e7600f823d8a32002205ac3cf095a26242bc8dad047a261a033c067042624e2033c0b50952250481384b90952250431b875d00ce0d0449640678972135c49d893712560b6c27d84a912821e2c25984af126224cc033839c89af12a44a0837d8c6e1acc2ce837d191212bc2768c590fd912e62548941125e04944958937096624c4452801f122624b485290591d821d12254c20d09520df449d8111076a0f1c254c935099e24da1e3cc4708fe3dac0b788fc873b24d445281228197032c62280cf18c1032e06580c91aed0d961f083d886bf02e405280b7033a243c1c542f986be2a2215fc2f9161107c628b82bf06160f4c0fe81f10b72008a15fc39d04ef092c011424589ae09da109c6f307aa234c01c41ed807e1b640be41579542055c40c82bf1c76048c861415782ae2a5c1228aa9024a0afc71d89c30bf6296c12184fd0c06182c339876103da1c9c39b8fdf136e084c2bf83eb0f7509161228aa107aa182c3b086a7103200e447681e105fa270c092801f14b6090c2678a9704e23dac0428119078e2aea15fc63b001201b4554824587aa091454b8157899e2a8205ac93f016a25040368939068602d40ab8940816b24ac15f85750f1617dc21f893b016a04946ea892f0f4e22947bd892d08ce244a15fc2cd02ae12a44a041578aea01b4004893902ae0d9415f44a9926e15d43c58639059217042cc82cf080a2702215c34d013610ac1854103983a3f0482c40ff81fe174c08184c88227342462781471ad903be089869101dd127625b8416892718f4425443780f610dc38444898dde198c34a446b8c6e17dc7eb8f0f0c5d119e16d824309fe1a045898376888b19d42c4443b84da3f44354442d9156199407e442b830608fc72f440b85b2182c1a287731b11004634284f50021102676986b71d820b641a6830b0e2608fc154832718f6054c0d58e1288030d441fa43fd8f423cb4270826a87cf067c00f43398336070a0efc00917222c441a88b4e80bf017c5a681df0672007a0efc3e71802017c0ef8b4c8673300402f8b4d099e067c5f741df8682241404d84cf17de058c23f84790f860ce412681de80bf017c1f38b8d161a0d440208ab107eb0fd40858ed30d6e1ae476086dd0ad23ada1fac09b069a3e240c181ab1489017e0208ab107ce2e34517805f181212e41fa8c13055a0e2458643f580822ac402f8c0909723b3c35b8ec1145e0c741f38b8d161a388482c823f1822004c2b585db0b2a1baa02fc05f025a304a02fca2f07ce2e3415683d500822ac4482803911da078476786bd0d5619441398e23010a017a011c57d10ba0f3401143e78a320f9a09ec43b0b2204f21f3cc01120a133c5f78123032630042678bef161a304400f8b4d07ce0d0c60443e7945e090c55882d708fe13f425c90650d9e1ce422286e687cb113452643d9825e0eee1f58d37033213742788d8f19da052463e43ad879e00e429343a7803e0db2074c5ab01d219ba159c01b05650e7e08f87aa872b17fc6eb40878696016c0438bbb072a1a4c004439d84ae093400f4395810e010453e8bbb03c23c1456f434b80b60d0e31d875280370f6463c801a856715e444d8eff0a490a3e6e28ed2810f021c59586370237424c02d4087976a17dc56f8dd512fa2d7c1dc84af06862b5c1478b53010e409c5d04087810e2e6c2f982d70696046c5cc428f85660a3c4fd438584862f2c76942b3870a2e74131834b17320acc0438b9b09fe0dbc44a8ad700120b5c5d086d70afe0ddc00f8b2085670e145ce834b1732021c5cd8b9f051e27ec1568827174218dc849828f13f60e145ce8b2104860aca147c08717360a3c360876b072a3a545d0428f86962e642bd838506de0e745908009051e2e821cec34b173207fc3cc8ed2872b0d2c5cc857b0c6e38e2159cb9f055a0aca1c2c34b158e2e621b2c4190e3905960a7816486870104538408780b60d945d08cbb13f61c0c5cf8ad7010e15fc0208ecd14e22d4c87687470d720d0c7be436595ae0104421887514e10d0e0f08842810f0104538808717420d0c7828ad68697145c02d434383c2210c02d4087810e016a180c3011701005600a86fa85db0d0c624429b8772) (ReplayFast.packedGroup 6 0xaf4392872f0afe12cc44e870f0e621cd43608fd702363cec26884c507c2129c2508d4b1f6a1a1a15fc52d0a8e01342fb87910052229448a821312b614542468943223e0b8c033429d8966046a145c041063501364b1804d00da256a143c5ef1ea101364b1804100ce250c16b85ef21220132116c137096907fe26789568237046c02d413583c223b208dc11b12f614143cb8975099e23b44b981ff0245046e09a85470f2e0104033805b045a25944a282d70236021c36b86cb05fa15fc4bc891909fe0ddc00f8952823708b44b2813500b618dc4a2804100ce0a1c0f081ff12320ab41c4811b12a50a1e847805a845b409c09ac39d00b625fc09a8973099e25d209ac22d044e0f5409a88ec809b0f540268c34822f0a7408b4247983e0f9a10dc86b05f104f62df813c841b11f410d41cd83820e8a056c0ad074902ee05c80ba81132144044415782ae2ada0d8c57d062d02ee05d8baa826b078409a4111828a34ea078c111153603c40368aa2835f0b8409341178b363a3408b40f1914a03c2088c2fd01e303c455189f1035e044454e8a8307c2019c1ec8a3e822303c4551837d022106be07884af15450446088801f0169044609280f1154626f451f902714ca019c08184af150503c60d78a9b041a091c54e81af15363a543b586e50ec21b3480a802f14ca26f40888639210603c2088ca9d15363a543b586e50ece194408883b50bd61ff44008aa11e7e06c48768e230a92161c22b867901a21c342b7907b08c60fac02a8460835f091c54e85eb137a0734282856d11da0bdc0f08a6501022a84066c6070ec21d9c35386511c3a03348764081810206ba0e6c247153a26f4092801f016a090c0e68aa10fe20022123c50300da2a6a0fcc3470c7613541cb819d13d507c61f083ba831f07ac27e82d904863b3c63a8d470d7a1adc01d86ab0e763b0439f826d0a9e154c75b80c50522110c0c78698829717fc60d4131900a1e9207ac9b70efe22fa079c5ef0c0e1d8435c80f4816b03cc5a180b50082294c55f85ef021903ce05a850301e502d605a8b4300da2cf205acb3d0082294c05a80f392b212bc2598b2f167e2afc1b28b24816b2afc72b80b503c21a248928b40816b3b344ac8abf0c6e09742578b2f008204bc5298d0d03d638ec4ef403193b20f6c4fc402b805600c465c40499b1e362c1f78c48806f12cc020813700922f8454c8037036a2dec31d834705ee15f41a185fb0eba287c0988be8806f12cc0248041153200dc50f80b517ea03cc35c86dd0a922dec31d8343068e17ec5f4875d02632cec20f8bf281e712cc0208a99143e03cc7be8af881e707840f58d1717d100de2598049095a2f0c09b83c90a322dec0798131067e2f0c467804107d60bf4826809b14d62fa41ff8025073607c4709819915f20c6c0978c8f1a4600dc6184131896612b45e18be1026204da079c51916f62f840798131848e2cea079c041153203cc0498af900be078416b90230c362fa2024c1310a32133c098828b016a12cc0208aa3095a2f3409b80490792413475f80b7050e042c0fc86bf0ca6052c0978b0083f301045518e7b160104c614580b5096601047038131099e301c5138b810a921b7435c81f9160104c631d84b30082381c26785fb02610a2e25980411c0e133c0d580b500910a2608e8794809312cc474804100920d3428c82fd1f12384c5c08bfd023207c45a1830107e907c60ad81f0809312cc1e488e9180e289c0988341003e17ec024863b17020ab413d8bfd03d60a2425284810a220e62144c34f1d4e2c0213dc781003d04c62598131042641f2098c4b316860b6451384ad179a11cc0f5813100be09ec3268c0484f707ac25d40b5896612b413d828905162f3423980b516010a2e267827a85130104703427b896618e48418137095a2f845e188af16762dec123c3b915f108f615f89d883f312cc4748f7d1f6a07841d68bfc816b12b42598bcd0aea11a47748f0d087e30041a680b5144e0a2c5fe4137826e10e402684b3133e434c259804d026e01043d880b5134e11fc786861506821bd40fc83c908d239644d64137809a12cc3d883c9026e269c01c8f98826f12cc09b83c9008201344cf90d3078e26b4273823d003e07e211ec4e7069a3b5c82685190136131475f818083f3019c4b182d909fa11fc28b892905e60a241869065099a1ce436d4137809a12cc09b89ad03f23d644ca41f9896601340eec4cf133d04de259804d133e04dc201888521a504de25984ad009a267c09b84cf132a1ab4105810b03b904de259804d135e3c8c02f85fd0082019c09b8dad069e269c1298f3b0afe375c4b881f912c60fd417941f9896601344cf86ad21a5077602080671186258a09bcf2300be17f46d6863509a6269a026c1dd009a04dc03689a5079e1eb40fc803900ce23b40f088dd1ed609ea0eec39d118201b4004860b03ba1d843b5894b12d61b343728f050c7210e4841892110ee256a09bc04d133a04dc0ee806d132d07762828898826f01344ce820d132e1e8c05ac57307850136256804d130638a43b38651016a266c3ce8db11a22115c09b820d132d04de2018e5c816b01342568781132e1e744c18e290ec240540f0804100ce053c4bb891f01262562026c04d016a1e040208067077a3c144a540b58c16078405a804d0d260f241e38ec4816b)))) (q (q (q (ReplayFast.packedGroup 6 0x22d442741738ec21b3435c807700f201040b9874b17621f720b9c04100f601e443687e1104615cc7be81e10a5616342ca869319de10646e940998ec20014000802f013205cc31d82630e7a392a0b9c73700f601e42a990c71eae17543e8857f000200bc366807700f218ec2fe862f069e0d8c19485af10c50266000802f0ec21cdc366807700f202648638f570fa215fc0b9883f0f9e1b9c31d85fd0e0e218a0b9c73700f2431c3e885790326232c0b5c6b90d4e035409ac1350f71035603a807904e10266000802f0ec21ae4353807500f2026442488f10fa601040928e7b0f2609c204cc001005e02643e7850511da03543e384cf0f9504d67be87b481ab141410f8cd9053e3eac31d80d48133026402081348133000401787610d4e01d403c827103c205ac0b987610d4e01e403a827103c21b343a58001005e1ae40398693107e218c73d810b013105ce34988bc82d7133c34988d4826b000401787610d4e01d403c880703de1a4a002c22310520004004807500f205ac3de800510fe141414386a9026a09c20b5c09d05fa21fa04ec06d000100361a0909a800b01d403c8d9a800300044298001044200044738073000a1f5c006886f099e233404d8c1f0f86058c08f8119019d0036000800d08022242002c00d0002224403b8079000a21bc3408c75055a07840f5891111f2439c34987d11216119c84d400584c60004473801f099e067c4664001801a1e9c452807300ee01e402085f70c6e00048648005013a3a8c7eb835b02d6356475a82fb054a35040b98efb071505ce2e8807700f215542c8841d035a355c6a884f310f61f2c15688e282d715741e8409d800a000445286370bee02740b987ed02d601e403b8d530ba215542cd855902f210740d68d411aae35441b884f510f505ae2e88c2b02d505ce00288a5000202742e8862b06fe18dc0b5c4230842185c0bd8496813b432431b85f700ee01d43ad83d10abe15743f681a90c8620ac260809109da325c6518ec71016327a002c001000a12bc1d740059d461d340d0836c800317dc452809d000201ec03c825b039e0afc0b9816f02d606842578dab092e001432184271a3633740c48d74857f01dc03d8d66839f229412d86370bee010403b807b00f21fb415f8d551ac20f4417f8e350ab6166c0e78179035a35346a18d5b06e21ef43f481eb1b7e21fa15fc7ed1d46229412d8637013a000403d807902e605bc0b581a308b2185c71a8cdd1aea12bc24b8005084e346c0c4cdd109ea062212dc6370bee01ec03a8079195a11d41e8825b1d461fb422c8e350ab6196212dc07500f601e46568f8d08e9093e458825105ce0cdc1b58288844701043f441d386461f72006c1d3001a088c26788cc8447010426782228473236c3a542238ff201dc03c822310b21d2c63a86cf0da20784735873b1da6042c1a3835d0fce231c7a288bc844718fc2fd422180822072006d02700822074006886f0e961b44355807500f20d0c47c873f0a321f5a006c63b06760d8c261828502c6136400688450dea0cdc31787430442157416241d3a04e239a0c7c04114c104f609e84b482b3063c1c2414b80ce3b4c0584131847203c2082c09b09c64132060c34d042215c417b81050182026c12d40c181820d34108857105ee3eec11181310bfe11f408f811902de0afc1a9824f14e903061a682110ae20bdc7dd8223026217fc23e808d0296046415f83530181052e5e486e1029504161a682110ae20bdc7dd8223026217fc23e87a10e263aec04d81d301c200a424a8183020a056476e4131808204c2111c2110ae20bdc10882510ae217fc256834d08fa024c1f18a7b03a640b47df87d4842317fc23e8223184a3aec10b81d30421088e21c84ad0a32088c38d813b0afa026c2188cb32099088e16582d105c610e42ff84ad08fa2a547c4827907a61c4c08c835302ce0f14198822285c710e425682d101ce15f404d8f89092a138a168cf89092a4132165c34d0a323eea140c5771e1506c67708280819f00a442a8740819303240678c628147020c051415988fa125c1a6809b0d063e2444f81591d7e3c6c0d88430857f3eec01442bd8c760b2c26a42a1814e3b8a14ec3051f690a660208a8681bb392406e830f00e108e676980b483ff0a6415041b7833614ba0d7c5f70c6e0b420c6c63d0aee3cd20b8c7810011003e0af83e31b4603dc2b7800f0c42158a08dc14f0dba1d1c5ff40b1816a01340b8895f0daa02c40c6804d07fa07fa058c17112be013431b80b112aa06bc0c6895d02e2257c4b089150236117c026839112a24294267874912ae1bf411c805c835f25840c6895d02e2257c02683910f0222944a8804112b6245403382ad03d606da058c34d016106360b8895f009a167476681ae82e306340b8895c831b0634109895a831b01340c68961114a245415f87270e8e0af414e42bf9f8e01040f58066857b01348528ecd12a106363c88a0482e307fc0268171031a25520b8c2bf057a122c0128027009a1e4420684cd113e12cc0b8811b1ef60b8a15fc47f1d750af615f82bd0a1201342fb847f0966074c08d877505c7002c4b042bd809a18dc15e8e3b12290af64ad804d0bee18dc2f8854704c60f4415e804100ce07ac44e84b3023612c41f08daf0a96367215ec0410806098c4ad85f1009a17dc03381eb1f8e) (ReplayFast.packedGroup 6 0x2b2203bcd0d1a26324c68f81f1038d01ce6808ca51ade35cc6bc812f0eb1018631b84af0bee00441f58bbd16c6117c0da87511b260ab41538f4b140d016e18c801100b20fac2578ae5187201840978bbd00b62d8a030c3eb15de2b2402dc45f036a320409d8c4880b3264c2578bc115ee010454b8bdf05ae18dc71d87a7143a2ce488e83b917e20e445bc401180220164109803700b5016603080590fe20fa2030c059010e010454b802f15ee03cc5f3405980c20164020812d152e2ce404382d91b5a2fb42f58e910c0e042c3b086b902523b3a02cc059067e0a0402c80610796021a02cc05900c3016c09c806d17cd0166837827b010d004600882fd0022018428c807300b22dcc03b80c1177d01de71487610ed61ae4372887315e1016602d8073077a078430587670ca20f2402c40758856195c61f406180c200dc5d6401180c201d403b8011175a09ec03d408b9a2a387203dc061143e2dec15688c900ee01cc5f481eb15f20b5c7da90791c361af435c834f06ae0d5402f86ab0e76194436e8e1d04e6152411f80c300f615fc2ce85b117e613f42a684f5086d01ee2fe862f0c22031c00f401180ea01dc039807b00221de4004854702e22dcc040caf1000217bc156877911720c74782864f0b16181c73782dd03c60a441ab810b0ec21dac21e86a70dca15240d580d10cee1a941248f4d010a309a008cb55055a00445d1407b80e627f40368a171a2e08140fa81e100f6181c3b086b905ea042c3e483cf000501ee2f789ce80ef01840398077010201ec50f8be916762dec0f582ad07122be2040c06100e601dc03d80810ef22dcc1568b7300222f62040c06d142d01ee68b81e100f6287c59d8b7b055a10ec3c08bf280f70784040807b13b902060408b19055a004405a408183c201ee7478ece80ef01cc4fe8b5516460ab403b81e107122b6203cc0cd002235fa03bc01b00b501d6039806106960d0c03a8be900ee263457882d70bde18ec2c5860702161d7c361870f095a2efc0978e79069e18c426884a308e2022a03bc5dd0bd22bc416b81cb1d2101d60178af905ae287c0f588cf0c763ed481186bd0d6e017c39d8ec10bfa01d45f980f516760d8c2488ff707f218bc22a81a306f207e203ac5fd0c761674093862f18860d8c3ad407380c2010454c8075068601ca03ac04100c22a645398a6300ea0ab44dd83cb00da2a4203ac06100822a6403a85ef147901d6000804100c22a64303876b0dca0b74737843d14c61fd41bd837301a2062c14884f50e1101ce0178a9080c312cc028c21300b5013622f81b50ea1006e00d822711d9004e31d81150a4202f2006c44d0465001600281dd1329001600680050099003600689a70082019c7b3810b1da61adc760804100ce0f541e3822d135a19ec06081530dee24a2006c04100ce0014058806108fe1ec475d86f5001a221443383f70ce210344d6830d005224a41a6857d01361c8c0d8400d89c208b2002c6ad08f217ec311847a800300043b080988003010400681e1000200140498178800b1b34002807700e601ea006c00d02f2000435c861b0025003636686b9000a01dc028400180820274040800d0d4e00040b580750c0e17bc3dc4075800a01d403c8f4d102e07ac47a409d8d4e05e428288ed03c2010406a86b90269014602883230e9605ca028c0510fc1020604086cd02f202740cf834114f502060bc8505010223b2009c00100da064a006c041025603e400986a7000a01d403c87b51e9a205c000806d001a201a095c0f9002605e402080f102561c1207cc0130d9a001403b804100f7074c3f0401380260bac039c6cd02f201cc0f0809d0d260622039c6cd0e961ae4028cf7d1045004e35c801303c23df410981ac802705e42b7800506de004c7fc811f012e065c028401382f2004c240840f0a2207ca009c01305ae073c039817900f6095c4ed407b85ae05e403981ef00f6087c2e880f901ee23b40d6407b82f201cc03b807b00f2355478b80f901ed087e0bc842118f206b60d6800083df0b5c0e7c0010fce06b6036883e802706b435c86a702f201cc178810b0fce073c2f087ab04ae05e4002800100ea01e403687cf1e9a004c47a41cf8d72001400082f1021601cc0bc836f0c06125c0e78257005207bc210828b00ee01ec0af8d5c83df01cc0bc8257005201dc03a81ef02be32720f7c00506de0004301828a839f1ae4178810b092e01cc0bc81cf0ba20d0400741cf82f201cc03b807b00f210846aa8f1702be03da0d6c0050ed61b9435c817900e609441f183a902f200140f082f505de042c16a8f49069e35f41ba419f808206220bcc0010612001204cc60b0001001600080990c0e00042f7800502e701043ee4005800217ac3e885ed0bde173c0b9800500ee01ec03c8179106a20bc4118baf06c6134434e84bf0afe167438a884882f31d2c3678e6b000217ac3e885ed0bde0014017882f046a20fa0b9c001013205cc74a87d082e705cc00282850002001401780990a0638a44564173800a01040b9832505ed05ce0008005005e02640bc8001033e17bc04c8172833f01dc03c882304721e4c63a4179907e17bc0b9c607000102660028761013205cc0bc80410d9a067c0178000833f419c0c44193907e3df440341898eae201a0bcc001005e23d20b9c04102e61d8435c8847102e)) (q (ReplayFast.packedGroup 6 0x104008806d15e23c14548401b808201a4008807914c6006c0f08f05159101e60668af7019a0bf400d81e1139e00441568078819b004417e80410bde006c0f08111019a3c144dd41118022006c0f08f05152d01a6017801080330d040df8e04802300441f58019143e030425a4019802201a48378bf50bf62f8422f863b16f601043088a99119e0ab40888be907aa00e485290fb0ea214a43a3834f0356078435386b90da60062088c77d0b6501a60208a9916760b640348bf50c7204b421c857517d2287c17b81eb16f63b3c35e86b70d721cac39d8ec10dba3e1c02f85fd022203d45f9406980822a6459d8069143e14645bd840115f101d603a840880d3045c5f48be100822a6459d82d9023644745bd806917e5045e5f08b3b00822a6400888cf05fa0f542bc83430072287c2948b7b03c242942ab8ece822b084c5784111870e17f42b78ee7022e1b22042c57d013610341df843280330d040c2817f1ffe02140af8f4d04e608fc0f080190565043647683d5040a07d43e08aba806b00d4155905a80cb15bc08e855d00c902561728ca0811f03e403ec251068215c403e827f0cd60b040fe808f0626020c127408f84a20d042b8807d04fe07f433582c100fe043203ec34100fa023c04a824f021b057c0ad8288820f0fac008408b85ae022a07cc02f001103ce27d84ff181903765768a1322022f4206dcc0f02ae2d440f380da81570444640406b88a602ca017c34300d618ec0208347005e037405b80b906ce06fc05585fd0eba3c342d380f90c66042c0d1817e8157010401780dd037e01ac1a380b9014a02ac33681a301e605fa06ec041005e01ac30180dd0bba17fc83890730b16042c77240dd808200bc03580dd01e7042c07c40dd8c761464034801f063e041c1c1806b01e6043405e888f0c5e098415184ad11d611f406e83d7067a08da086c5190c7601a4083806b003e03cc01780d5069e0e0405d810d07920f5c03886f8821b180c02088eb186a2ea411683eb0c0a00443af907120e6133c36182d71cf22f12083c06b0a3201a400f83471fe204340bf8167020e0ac417b410d82160104017806b01f341c42c5907281e70d1c0e08fd31cc9035631884550c5d02ce02082fb082d01ae03584e109560d0c020802f175218143b086b9016606ac06a810b02963b545208f19150902ce03584e709ca0ae431d826900d6139432d84e10c06073425a406b8c7602cc28c863b1c6e12ac017847f098e1034132831f01e605743388603083615d4211889701f2223c0e6806b072a12d207cc63b09de09a40b480d480d712ac33a8343008218ec1328347014e13540e085a70c4e0614035810b06a6182c4e5876105aa099c35c82f1137d03ce31d84c9062a132c2ee84530c62399444740d58c06082a068c3c9085d030e6b58d4509e635a204ec6390b8618bc3d7862c8113022404e4075821601d2044c06d00be22944c38a0d00822a1c0448b69178e030c5744089a04e017c0688bcf15d20224086829881a301b402f40c385ae030c17782f11f6a078408587e7179d030e0da82630d821ae43b586dd1c4e3a042a4805f06a22f4c2ec8b32813b084c5e7409988b205f2049c341094901ee31c85bb01ce18bc31681a9052e0f946a484ec80e718e42cc8a7f1e3901662e483ab086500062578059114a01cc81386d5057600047518093074d00060088059204e01cc04e86370082229436a884d059215d42e090830afe01ec27d8001013102762498225041101ce020809d0ff601cc24d8058813b004404e88a5018607ac25780988187229402c86d50186286c89289ce8187027402c84fb00e6021c41b849a813b02740208a93114a28640f580590daa2bcc8928bea813b01cc02c87f30b2e17142578c9880e7016403b86d5114a01040398a9317d6286488f8af280e7024c3f6857f0c6e1a844528011008202640398a3d15c617c410040738022229431b80930d42026427d804100e6021c03340738022229402c80770c6e024c350809909f63a8c0d3819b204e01040398ab5010e04bc5404099923a273c1b28a068127016436a807700c2066c0529027114a00441f5804103520dac0d28fd70afe01ec27d8001123a273c4ee8093021607b412f4093914a01044dd902713de112c50a40018002024c531911f16ed00060008a3d10622bd40ac8abc8127021c0928a5105b60dda043c1eb192a3df203dca9316ea2cdc5f58a1915e60b6422e40779b6a1fca030c1a103463a8a02dc05917ce264c57b863717be12bc1a1909317822de41dc8b3880b32294030805b00b2247403b8967055a053c0b286dd18b501de00884af13162604766898f00160e444c84061873a016e31b804100b601842578a811df201044dd8319068e01042fb890314a21fec31b8393069e28f474582db0d8a1b343ae88bf0249018602d80590082298c008863701e201341568e3b1375016e72b8319095e016c02c86370bee01dc5de8b6315c60b5c03d8061028a09841a7911080ef016c02c80770022117c03d8147025e2b243a882ad114a273a03dc01108be18dc2fb824507d634ec3d382a680ef00445b88aef00ee1e9c452864d016a28540818bdc80ef2bbc09781f117b501ce5b18ac906ca2dd202dc05900220fac18c805b007e06dc1178231045212bc572806100e601dc0978aef036a) (ReplayFast.packedGroup 6 0x3b600d87c481d7006c0f340e78036207a070c01b1119037e00d8b8081bb006c53740db80362972068c01b1491033600d8a32816b006c51340a3803627e204fc01b180d024e00d8b008123006c4f4408f80362d42044c01b1589021600d89c4809b006c0448b91010a0132044c01b0c760d1c6028085169e010409283431c763c340058a31182a07ac76786bd099e1944001800100a2117c50085ac810b006c8108163003e09e400d801f185a30542fd8c2517ae058c123801b162218ec78183f709ce187c002852305163c6c120404d810a006c602812d182a000c17e805114620ab40268004810b006c5a78041024a002c6028085099e0d3c0008003011218e460a811b1462084425a408980061a8a042c01b180a01040928079802601be00d84cf0002001433d81b5148901b6264800080cb19c4000401b8006006a031c47f000101767b58000808b08542f340378e2615f47a1833f06160934011904d01ce16f40824023878a008a019c15b02be026c1a6857d07a606c413b402f898e0002015c3f70001009e1ee83df0111002e83e801300162e240208aab096e3094270867b17fa2d240a9802b069e043c60780c1145a001401390e4805700ac0194013800612d2005c0410a32002c1f38b4880172ff400180511182303c18e847f068e2aac47d81230c761bd413282b9181a13dc00581c109aa02441a7818502160a3a005c63b11f6004c447805f09de002c5e8402797fa0004013802b836a269a013c02700822aaa013c6e30e3e1b743668bfd1692098c16c847f0006014418384d107ee219c0a984f7064d008e1eb82de8033297c11b848f067900460c28341185d003e0c7801116da084c5b3800f0046000400c81eb0fee27b2011c4cf16c900660088b6d04262d9c8378b1705b216146d283b5078e2daa008c21316ce16a40208a6100062d9400889ed03d6133c00083e7162e0b642c28da5076a01745b54011914a003e5b7806d16ce05c400d40038966000a004c4cf01e1000e10981370006004400084ad001200bc0368ba90c121d7c36184cf016a2df45e28c1d15f5002600880368007004400181210011000e1e48cc3013e39b42fd849703ca1784241800f0006006404d801f0126188428040199cda0d040c28ebd0126095c0e4400f8792125c2f281e51986027c1a083cd012e42542328ebd0306056c48781c304aa086a004c3c9198639b40088119023e003c1cf80290012026c00f840f01ee0eca004c3c9198639b4008800f023e046421980a3071a007c01380230032002401b402799860d04157830b0b7209f2007c11f0792330c7368341004e00ac75e8257001e0252015c341013605bc04a801e80230044015847f07923dac6a4821d023211e44e5402b819a00446d680f9026e01042fe844707923dac085847f1a9212b410e81190dea05b401483531396075c10b82d50a7a15fc2d289eb10ba0244217840300560bc44e28aab14ba1f145248125151a13f41908103069e0af4537402b81f21af435b873b0d8600ac12984f70aa100ae07c8bd7162239e41a782bd03bd004610980cd01f211fc1e48011005615f479487c31c9a34a4022834d04f2058c03c404586be3afa015c137095a033402080f900be004402283c91ed6042c032812f01fe0fac031840301a20ffc6498d371a6630e4015808480cb08f45848deb1491018e0668041026e004433383c91ed6042c07c805f003e03cc06d8063024a303451881eb1bd5018e2c08f2306561ce422b8e6b0d16080c0318064808b0374546401188fe03341e48f6b02de1334211840d07ee139c047804501f2017c6a4820300de143408c817b05ee00a430b828b04320042066c3c9078d023e23f83c91ed610740b784cc810b122411d40798792027c736809b209a00dc232847f010a1bd407087da80cb40dc098403987aa234c01c810d02ea05dc1f18a9500c9006e109806d005e01e45be888716ce04fc00d4079808201e4520805115f6023c4e99019160e18e4066908315810336028802f0012010403c8a41011e0c7457d89d320322c1c0c380530ad6210430583450ed6042c3728497087e10845cb80cd055210641e040cd8b220dcc718834f035636f477983af02f9023e047840b158101e6017860300f203341a884b501820a347cd40cd80f2220c0608a2113c2309400d4081899e048c0004079805e180c1318009110611f42ff80691d7617fc23e828b04c6016c06f81d71c3e0a5401f8c0280eb16442034069a05a0cf202dc56f0bfe3b9c106831110aa050200dc4cf0001004630f82c68003084c008805b003600045b9405b802212bc08380510722084c76684990002016c5ec8bbf17ca002c5f1401b842601d42a3806900220004578801b142e2f6400f8b3506a2416432b8e8080eb00440008115002200041098be5095e01a400880010c6e2efc5ec83b91b462cd2034c0110002084c4c6401b914a0046008806d00d2006c0968af080d30044036801b002201a40048a7b068217bc21c812d00822a445b98a17166a0b64782835101d63a440f486451ea6050c07680ee8037006c00880690011006e03a801b00f22f9a03ac07500f301b4008407580f2004400d804100d22dcc5488081166a01d450b82ad15e217bc1a8864e81030104548806916e6151c008807d0102285a03cc1e10036))) (q (q (ReplayFast.packedGroup 6 0x1417b8003084a10a420d88eb023200746cb8e3d089e0e5200ec003152a12bc004847d003900162578003004a11f40038009000a1094214841b11d62a5409d8119003b007403b80ef005d001623e8ebb004a000c00283fb00a90016257828b0006005c01280c1000e0014004800b152a04ec0138d6d189e044c0a4869f19ad009601884af1be2010400b800b08fa03040048ebb068e001c2ff82f70c7615bc1e88033004a03ac04280b5012200dc1a7838102021d1c2d6857f072a133c07740378c7617fc2578009063e000c34e82bd0d4203541a480bc806701346cf80ed01e63692018c4af00820a2c6d48009095e005c00580c1004f009404280b50122028c018806e804b001c0f5803a804703c401380b4803f34ec24a8cf10156050c71f8d92802f3d9446984af211e012c0908227001204344028486801b020c0004009801200342b7801e8013003400f800700820bdc01180c70bfa16746cc800d003e0094004800d001608fc00f8025002e07ac267809f01be022c0494017801a007c00b80248047003400f82f7004a005c006801f05ee008c003803300161e0401c403380be003400f8025099e4404049402586823eec02980630002025404680710fa9008e006804105ee001c042815701e203741568013000a06d4256807b0ea10036006857d013638ec30e802300fe057c197832d00c9008e1a0809b030609e42be800d06d60da41b180231f7600dc08c80bd03a20ec2011c279001a0d8c38d400d801a008c13a8821006d008e006824d0496208403685470afa026c3898049006617fc023802309d200940a84047813615f41268821068209e4023833100b21492012c665076210c4012849c80671c4c024824b104201b42a38033004610b40ce80a908b5008e011804e806709e401984b4804738ec2be824d0496208400380e500fa00cc011810480fb001c1a083350bbe18d44458003152901262be824d049620841a08053066a09e46e182e7076210b4024400d87a60d0419985df066e056c41082b50e460b04006863508a6228407e400d801a114407e406d80fa0132032c30b00b2217a024c06500da012406740b7819a16dc0ab40b39b26363c04b8c48815b006c01440738bc2150202bc59f00e6015c636405187da014204ec3ef00a1025e1f8805081030fcc028407b88be014203bc4b702cd0006266800080eb1044000407388260002038c415000101ae273800080af1394000405382c60002024c48b000100ce03f8032806f000c01b403d800e09aa006c07f001900ee01d826301e2039c040403b82ae03c4026803b0afe160402f85fd007a375c2678003208e000201ec0dd02ae098c07680db01e2000c028803d214900ee13180ed009a055c06d803b01ba43b401ec74718a6034201dc0f10686000c005805119be4482013c29d0125001e8378006802f133c05a4007807a12bc04e8053007a17dc31c800704c2066c1038770800f00f42fb8e85002e01dc01e85f70966014404e80530002084c31c80071d46035489484d103f601845d2803b092a123c2c18079004e063424f825f016201cc2398070804f17dc259858300f6009a01dc09d007a01dc2fb84b300a218e40298017000e44a45d280611d4607ec26887ed00d6035400082130b52015c03d85b51ef610cc01d803f02f611c402481d5114a01cc0dd84cf026501ce02080b100ce0b640388073134240d44d140738082019c16c8ffd124602244d44071801e0d444a3405780a207b4230403b8aea3dec24b817b0865005e04e8053007a17dc03a4007807a027412e80770bee12cc75a80170b0618e424780790daa014402980010aea1654039836d016601840d4802700f608ac17687b3000e12f46a78cf50186053461e4027842617dc13c8018802f00f404e8eb50966014c0138071002e22dc0f64027807a1b5404e825d00ee17dc259805100a600041098203009202ec03d81af016615d47bd8e6d086602dc03081a902f6125c12f88a5012e09643d581c50076009c0ed820f07de317c3908c3918c630f414180c91f6500ee06581db041e33b46ed80c51a6e382c6b2844100760a0c02b409da04e00f203cc1d70365014e6a4805308da00f403c840510c101e62ba803d0bee0272029c5750c72172c01e85751dd217dc7808405059d00f603c804d090a04f403c804d090a034c0708079009a014c0c384850b7e11b420c84b50bfe36f437580ad0bc6144c24b8ebb023200f203ac6eb15ba01d2070c079056e0132062c4451b9901e64608078811307ac76786bd0d6e1cec76082d901e901e631c80790126133c000800303ee12d203cc08901f2084c07b807700be16a406280b5014600c403c40c5801603fc070800b09fe040c000902b01fe07ac12182d90d521b3c39c873f04da1b9c45f9121114603140aa83590d5d040e0f582d908fe419436787390dce2b2c45140ff83b2416207cc0410426002c04480f700ee017c2a380f101a2021407680dd1c421b3c36887010e76133c4518f0d0002100c1818bf6811303dc020807700be036c04880890426002a044c08909fe021a07bc639058603dc3b2805081ef030482540f385b20b5c04440ef89c2000203bc6c900ee03bc14b82cd20de0db2077c5750b2e20f200dc1610001002e00d800a800b006c0024031803600c202fc01b00bd) (ReplayFast.packedGroup 5 0x601380030082013c2e680010086004c0298005048a00542c18017091e1254052826f0d2e0024014801b02110006020804f004e17340098003000e014c002848f04de003454a842508320f5c0048fbf015a0002006c005009e014c122800300261c640138495091e0064003825f01620084022800d005601547f6805700d602f401189a51356308404489268047097c059807b19e232046fd802d006e06e40118ddc80570d8403b804b0c5601840154045802600640138495000a013c029824504be133c01040278026000c003804f00a600140228203152a0024013806300ba01940de853701f5009e0038003002602bc0278026808b004c001804f002a005c013c69700e60112009c00300150046027849701320042005c007009e014c002803b1c76123c24a83d7007a0cf403c805f046e004c013804d00b60364005403d800e013c0298005007e0fec2c180a7014a002a01dc02f003a00fc0198041009e014c217843518ae0bec2b7803d032a0602017c007009e014c0028031152a0a8401785a700ed00e624b804502320ba200bc229002d008e1128016803f08bc00b4019800a001c00b80390bf60664001871901020104281805100e200cc03e806d00de0f4403b80d701c600242bf80250406006403183b7076a125429b81bd1ce200042018023003e099c4928f771241007e24a819901d2007c4eb803b0536284200fc071033201ec00f4023804203a45128f771441007600e8022805f0024017400b80d200242b7800a805f001c029856f00ea00ba01ec059017200f2012c05104dd008e0118e0080130094004401383fe004a008c02500210186030801281030094666407f8f4e004a03ec013004a0ce203bc02508d6004a038c025027501be4528012807b00f4009406d8336004a034c0250741019601282e10025017e012868280b7009423b4059804a1dc202bd10f00250156751801280a718dc00940518bf2004a027c5f70025003e012800e809b0094169404b804a0db2024c02514d9011e0128a36807700944fb40398c1a004a01bcdc71b2634ec0c88dfa8067004c01281b68063004c2fb80bb221d00be02b90a0804f0a4c0094025a04e004a00ec01d18ee014463e40239c1a0274640401d8102025c6fe40179cae004a004c77100121dbc22d400d80fe0032009c0050025002e03a84308013035422d40058182005c002847d0bfe01a2002c041018212bc00b8007003a001400580030012008c03d80eb02ae1614047401d800e001425780170016000c23e83b511d6042c75d80c1003a13f427d804d00b6017a00ec0b700f602d40788087012500160208025000e)) (q (ReplayFast.packedGroup 3 0x11c0978011129234ea009c041001600cc0008067000a013c0298245002a004c0079005008d005652790051469004e0028041000e0004033800d0016005c00f803f0066004c5238751194a35cc01a8d6e802701040008009001600cc0788351099e3614015803a801b03c403d87a9148e01241dc8a5a801301040058017002a00140278053048a17340218583092a029401e8009004a1504014801b017d002e02080050002019c0278053048a002c03e800d003a125412f400d800e00c4237400b8082013c02980050142029400480630016007401780250071002e24a804f00820014029800100ce091412f80190015) (ReplayFast.packedGroup 1 0x1fc1098003008200040788007009e014c002824500ce002c019803f0012003400981b5001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26985 : (runProg 6 (evenMask 217) (s26985,get4 s26985 0) p26985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h78 h84 h91 h99 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4287 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z5252,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5845 u112 112),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u121 Z3058 121),(R (R Z7810 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4448,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z5382,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6876 u52 52) u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u122 122),(R (R Z5492 u91 91) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2524 57),(R (R Z7200 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3661⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4868 u76 76),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1638,(R Z5636 u112 112),Z1638,Z1638⟩,⟨Z2826,(R Z7450 u28 28),Z2826,Z2826⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4314 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R Z5292 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1957 102),Z6737,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z318 71),Z4502,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5400 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),Z6926,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4778 u76 76),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5523,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7248 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),(R Z4889 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),Z5678,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u127 Z2866 127),(R (R Z7510 u52 52) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4348 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z5321 u91 91),Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z6782,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z335 7),Z4630,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R Z5425 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2332,(R Z7043 u28 28),Z2332,Z2332⟩,Z3570⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4797 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5568 u112 112),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7295,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3824⟩,⟨⟨(R u78 Z798 78),Z5204,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u106 Z1740 106),Z5793,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2925 u116 116),(R Z7612 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4208⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4398,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z5343,Z1075,Z1075⟩,⟨Z2048,(R Z6832 u99 99),Z2048,Z2048⟩,Z3357⟩,⟨⟨(R u71 Z367 71),(R Z4662 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R Z5452 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u127 Z2439 127),(R (R Z7126 u52 52) u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3617⟩,⟨⟨(R u78 Z632 78),(R Z4823 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1582,Z5596,Z1582,Z1582⟩,⟨(R Z2766 u125 125),Z7364,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3859⟩,⟨⟨Z864,Z5229,Z864,Z864⟩,⟨Z1773,(R Z5821 u112 112),Z1773,Z1773⟩,⟨(R u121 Z2961 121),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4294,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z5278 u112 112),Z908,Z908⟩,⟨(R u102 Z1899 102),Z5855,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7820 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4456,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),Z5386,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6903,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428⟩,⟨⟨Z436,Z4714,Z436,Z436⟩,⟨Z1352,(R Z5497 u91 91),Z1352,Z1352⟩,⟨(R u121 Z2542 121),(R Z7205 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R Z4872 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,Z5641,Z1643,Z1643⟩,⟨Z2832,Z7463,Z2832,Z2832⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4319 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),Z5299,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1966 102),(R (R Z6746 u52 52) u116 116),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z322 71),(R Z4594 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨(R u108 Z2222 108),Z6950,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3530⟩,⟨⟨Z497,(R Z4782 u76 76),Z497,Z497⟩,⟨(R Z1473 u61 61),Z5528,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2611 u122 122),(R Z7254 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3778⟩,⟨⟨(R u71 Z751 71),(R Z4894 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5683,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,(R Z7526 u28 28),Z2878,Z2878⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4355 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5325 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R (R Z6791 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨(R u7 Z339 7),Z4641,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,(R Z5435 u91 91),Z1224,Z1224⟩,⟨(R (R Z2344 u110 110) u125 125),Z7071,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3579⟩,⟨⟨Z557,(R (R (R Z4806 u76 76) u91 91) u112 112),Z557,Z557⟩,⟨(R u126 Z1544 126),Z5575,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2731,Z7309,Z2731,Z2731⟩,Z3828⟩,⟨⟨(R u1 Z823 1),(R Z5209 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5798 u112 112),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2929 u116 116),(R (R Z7641 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4224⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4406,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,Z5347,Z1082,Z1082⟩,⟨(R u102 Z2068 102),(R (R Z6841 u28 28) u99 99),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3375⟩,⟨⟨Z386,(R Z4668 u112 112),Z386,Z386⟩,⟨(R Z1282 u91 91),(R Z5476 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u127 Z2444 127),(R Z7134 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3632⟩,⟨⟨(R u78 Z679 78),(R (R Z4831 u76 76) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u127 Z1594 127),Z5620,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2771 u125 125),(R (R Z7390 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3863⟩,⟨⟨Z881,Z5233,Z881,Z881⟩,⟨Z1791,Z5826,Z1791,Z1791⟩,⟨Z3018,(R (R Z7748 u28 28) u99 99),Z3018,Z3018⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4299,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5282,Z932,Z932⟩,⟨(R u102 Z1905 102),Z5864,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z3201 126),(R (R (R Z7832 u52 52) u99 99) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4463,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1149 7),Z5391,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6910 u99 99),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3445⟩,⟨⟨(R Z461 u14 14),Z4723,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1364 u28 28),(R Z5504 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2550 121),(R Z7220 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z4879 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5648,Z1652,Z1652⟩,⟨(R u127 Z2853 127),(R (R Z7477 u52 52) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4337 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5308,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6754 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u71 Z327 71),Z4603,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),Z5410,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2276 108),Z6983,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3546⟩,⟨⟨Z509,(R Z4787 u76 76),Z509,Z509⟩,⟨Z1490,Z5553,Z1490,Z1490⟩,⟨Z2632,(R Z7265 u99 99),Z2632,Z2632⟩,Z3784⟩,⟨⟨Z775,(R Z5193 u91 91),Z775,Z775⟩,⟨(R u65 Z1704 65),(R Z5688 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7571 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4362 u91 91),Z87,Z87⟩,⟨Z1058,Z5332,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z6799 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335⟩,⟨⟨(R u7 Z343 7),(R Z4649 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R Z5439 u91 91),Z1228,Z1228⟩,⟨Z2401,(R (R Z7080 u52 52) u116 116),Z2401,Z2401⟩,Z3594⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4813 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1554,Z5584,Z1554,Z1554⟩,⟨(R (R Z2743 u54 54) u61 61),Z7332,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3832⟩,⟨⟨(R u65 Z845 65),(R (R Z5215 u91 91) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1753 106),Z5805,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z2941 57),Z7673,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4235⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4422,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5354,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,(R Z6849 u99 99),Z2083,Z2083⟩,Z3384⟩,⟨⟨(R u1 Z395 1),Z4679,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5482 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2458 46),(R (R Z7165 u52 52) u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3642⟩,⟨⟨(R u78 Z684 78),(R Z4836 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1614,(R Z5625 u112 112),Z1614,Z1614⟩,⟨(R u126 Z2807 126),(R Z7413 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3875⟩,⟨⟨(R u84 Z891 84),(R Z5240 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z5832,Z1825,Z1825⟩,⟨(R u57 Z3032 57),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),Z5287,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1951 102),Z6719,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3242 127),(R (R Z7848 u52 52) u116 116),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4486 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1165 71),Z5395,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,Z3498⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4772 u76 76),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u84 Z1438 84),Z5513,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7231 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R u71 Z736 71),(R (R Z4884 u76 76) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,Z5674,Z1658,Z1658⟩,⟨(R u127 Z2859 127),(R Z7494 u99 99),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4342 u91 91) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5315 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),(R (R Z6762 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z331 71),Z4625,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R Z5418 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2300 46),(R (R Z7014 u52 52) u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3564⟩,⟨⟨Z519,(R Z4793 u76 76),Z519,Z519⟩,⟨(R Z1498 u125 125),Z5563,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2657,(R (R Z7281 u52 52) u116 116),Z2657,Z2657⟩,Z3805⟩,⟨⟨(R Z779 u14 14),Z5199,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1728,Z5696,Z1728,Z1728⟩,⟨Z2912,(R Z7594 u28 28),Z2912,Z2912⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z5336,Z1070,Z1070⟩,⟨Z2035,(R (R Z6816 u52 52) u116 116),Z2035,Z2035⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z4654 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5446 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2412,(R (R Z7105 u52 52) u116 116),Z2412,Z2412⟩,Z3613⟩,⟨⟨(R u78 Z626 78),(R (R Z4819 u76 76) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1564,Z5592,Z1564,Z1564⟩,⟨Z2757,Z7340,Z2757,Z2757⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R Z5220 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1757 102),(R Z5817 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7710 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4442 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5358,Z1119,Z1119⟩,⟨(R u57 Z2100 57),(R Z6863 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R Z5486 u91 91),Z1317,Z1317⟩,⟨Z2507,(R Z7192 u28 28),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u78 Z692 78),(R Z4844 u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5629,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7442 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3919⟩,⟨⟨Z899,Z5245,Z899,Z899⟩,⟨(R u108 Z1855 108),(R Z5839 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z3046 121),(R (R (R Z7780 u52 52) u99 99) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4288 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z5255,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R Z5847 u112 112),Z1871,Z1871⟩,⟨Z3071,(R (R Z7815 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5383 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6881 u52 52) u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3424⟩,⟨⟨(R u65 Z428 65),Z4703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u122 122),(R Z5494 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2535 121),Z7202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4869 u76 76) u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1640,Z5638,Z1640,Z1640⟩,⟨Z2828,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2828,Z2828⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4315 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R Z5293 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1960 102),(R Z6738 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5401 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),Z6931,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3519⟩,⟨⟨(R u106 Z486 106),(R Z4779 u76 76),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5524,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7249 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3764⟩,⟨⟨(R u71 Z746 71),(R Z4890 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5680 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2868 127),(R Z7512 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4350 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5322 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z5427 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2334,Z7050,Z2334,Z2334⟩,Z3572⟩,⟨⟨Z547,(R (R Z4799 u76 76) u91 91),Z547,Z547⟩,⟨(R u126 Z1539 126),(R Z5570 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7301,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3825⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5205,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1741,Z5794,Z1741,Z1741⟩,⟨(R Z2926 u116 116),(R (R (R Z7616 u52 52) u99 99) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4218⟩⟩,⟨⟨⟨Z141,Z4399,Z141,Z141⟩,⟨Z1076,Z5344,Z1076,Z1076⟩,⟨(R Z2052 u38 38),(R (R Z6837 u52 52) u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3359⟩,⟨⟨(R u71 Z368 71),(R Z4663 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),(R Z5473 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2440,(R Z7128 u28 28),Z2440,Z2440⟩,Z3618⟩,⟨⟨(R u78 Z635 78),(R Z4824 u76 76),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u127 Z1583 127),Z5617,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2767 u125 125),(R (R Z7375 u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3860⟩,⟨⟨Z869,Z5230,Z869,Z869⟩,⟨Z1779,Z5823,Z1779,Z1779⟩,⟨(R u121 Z2962 121),(R Z7740 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4295,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5279,Z910,Z910⟩,⟨(R u102 Z1900 102),Z5857,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z7821 u52 52) u99 99) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4458,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),Z5387,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6905,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3434⟩,⟨⟨Z440,Z4715,Z440,Z440⟩,⟨Z1355,(R Z5499 u91 91),Z1355,Z1355⟩,⟨(R u121 Z2544 121),(R Z7208 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨(R u7 Z713 7),(R (R Z4876 u76 76) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z5643,Z1649,Z1649⟩,⟨Z2848,(R (R Z7466 u52 52) u116 116),Z2848,Z2848⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4322 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5300,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1969 102),Z6749,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z324 71),Z4598,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,Z5406,Z1191,Z1191⟩,⟨(R Z2241 u99 99),(R (R Z6957 u52 52) u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3531⟩,⟨⟨Z499,(R (R Z4784 u76 76) u91 91),Z499,Z499⟩,⟨Z1484,Z5529,Z1484,Z1484⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R (R Z7255 u28 28) u52 52) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3780⟩,⟨⟨Z758,(R Z4898 u76 76),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5684,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2888,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2888,Z2888⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5327,Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6794,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨(R u7 Z340 7),Z4642,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R (R Z5436 u91 91) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4807 u76 76) u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5577,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2735,(R Z7313 u99 99),Z2735,Z2735⟩,Z3829⟩,⟨⟨(R u1 Z825 1),(R Z5210 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1750 102),(R Z5799 u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2930 u116 116),(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4410,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1088,Z5348,Z1088,Z1088⟩,⟨(R u102 Z2069 102),(R Z6843 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3378⟩,⟨⟨Z387,Z4674,Z387,Z387⟩,⟨Z1288,(R Z5477 u91 91),Z1288,Z1288⟩,⟨(R u127 Z2446 127),(R (R Z7150 u52 52) u116 116),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3635⟩,⟨⟨(R u78 Z680 78),(R Z4832 u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u127 Z1595 127),Z5621,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2800 126),(R (R Z7395 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3864⟩,⟨⟨Z882,Z5235,Z882,Z882⟩,⟨Z1818,Z5828,Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R (R Z7751 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5283,Z935,Z935⟩,⟨Z1911,Z5866,Z1911,Z1911⟩,⟨(R u126 Z3203 126),Z7834,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4478,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),Z5392,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2171 106),(R (R Z6915 u52 52) u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3471⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4768 u76 76),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1365 u28 28),(R Z5506 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2551 121),(R (R Z7225 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3722⟩,⟨⟨(R u7 Z723 7),(R Z4880 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,Z5650,Z1654,Z1654⟩,⟨Z2854,(R (R Z7481 u52 52) u116 116),Z2854,Z2854⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4338 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z5310,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6757 u99 99),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u71 Z328 71),Z4610,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z5412,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6990 u52 52) u116 116),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3548⟩,⟨⟨Z514,(R Z4790 u76 76),Z514,Z514⟩,⟨(R Z1495 u125 125),Z5554,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2634 u52 52),(R (R Z7270 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩,⟨⟨Z776,Z5194,Z776,Z776⟩,⟨(R Z1706 u99 99),(R Z5689 u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7588 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4190⟩⟩,⟨⟨⟨Z88,(R Z4363 u91 91),Z88,Z88⟩,⟨Z1060,(R Z5333 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z6804 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337⟩,⟨⟨(R u7 Z344 7),(R Z4650 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,(R Z5440 u91 91),Z1232,Z1232⟩,⟨Z2402,Z7083,Z2402,Z2402⟩,Z3596⟩,⟨⟨Z599,(R Z4814 u76 76),Z599,Z599⟩,⟨Z1555,Z5589,Z1555,Z1555⟩,⟨(R (R Z2744 u54 54) u61 61),Z7334,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R u65 Z847 65),(R Z5216 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5808,Z1754,Z1754⟩,⟨(R u57 Z2945 57),(R (R Z7676 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4239⟩⟩,⟨⟨⟨Z194,Z4424,Z194,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),Z5355,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R (R Z6854 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),Z4682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5483 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2463,(R (R Z7172 u52 52) u116 116),Z2463,Z2463⟩,Z3644⟩,⟨⟨(R u78 Z686 78),(R Z4841 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R (R Z7421 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩,⟨⟨(R u84 Z892 84),Z5241,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,Z5833,Z1831,Z1831⟩,⟨(R u57 Z3033 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5288,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1953 102),Z6720,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z3243 127),(R (R Z7852 u52 52) u116 116),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4490,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1167 71),(R Z5397 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z6921,Z2200,Z2200⟩,Z3500⟩,⟨⟨(R u106 Z476 106),(R Z4775 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5515,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7232,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u71 Z739 71),(R (R Z4885 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5675,Z1659,Z1659⟩,⟨(R u127 Z2860 127),(R Z7502 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4344 u91 91) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5318 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6772 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z332 71),Z4626,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R Z5419 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2304 46),(R (R (R Z7020 u52 52) u99 99) u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3566⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4794 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1530 126),Z5564,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7285 u52 52) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3806⟩,⟨⟨(R Z780 u14 14),Z5200,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5705,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2914,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2914,Z2914⟩,Z4198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5337,Z1072,Z1072⟩,⟨Z2036,Z6818,Z2036,Z2036⟩,Z3352⟩,⟨⟨(R u71 Z364 71),(R Z4655 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R (R Z5447 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2414,Z7107,Z2414,Z2414⟩,Z3614⟩,⟨⟨(R u78 Z628 78),(R Z4820 u76 76),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1577 u63 63),Z5593,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2758,Z7347,Z2758,Z2758⟩,Z3841⟩,⟨⟨(R u65 Z854 65),Z5223,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R Z5818 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2955 121),(R (R (R Z7716 u52 52) u99 99) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4443 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5359,Z1124,Z1124⟩,⟨(R u57 Z2102 57),(R Z6864 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3413⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R (R Z5488 u91 91) u112 112),Z1325,Z1325⟩,⟨(R u57 Z2509 57),Z7194,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u78 Z695 78),(R Z4845 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),(R Z7445 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3923⟩,⟨⟨(R u84 Z901 84),Z5249,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,(R Z5840 u112 112),Z1857,Z1857⟩,⟨(R u121 Z3047 121),(R (R Z7789 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z5256,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1893 u38 38),(R Z5848 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7817 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4451,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5384,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R (R Z6883 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u122 122),(R Z5495 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2538 121),Z7203,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4870 u76 76),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1641,Z5639,Z1641,Z1641⟩,⟨Z2829,(R (R Z7459 u52 52) u116 116),Z2829,Z2829⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4316 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z5294 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1962 102),(R Z6741 u99 99),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z320 71),Z4508,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5403,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2213 u44 44),(R (R Z6944 u52 52) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3524⟩,⟨⟨Z493,(R Z4780 u76 76),Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5525 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7250 u28 28) u99 99),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3775⟩,⟨⟨(R u71 Z748 71),(R Z4891 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5681,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2869 127),Z7513,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4351 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5323 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6786 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3318⟩,⟨⟨(R u7 Z337 7),Z4634,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5429 u91 91),Z1222,Z1222⟩,⟨Z2336,(R (R Z7051 u52 52) u116 116),Z2336,Z2336⟩,Z3574⟩,⟨⟨Z548,(R (R Z4801 u76 76) u91 91),Z548,Z548⟩,⟨(R u126 Z1541 126),Z5573,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2665 u99 99),(R (R Z7305 u52 52) u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3826⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5796 u112 112),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R Z2927 u116 116),(R Z7617 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4222⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4402,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R Z5345 u112 112),Z1077,Z1077⟩,⟨(R u102 Z2057 102),(R Z6839 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R Z4666 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R (R Z5474 u91 91) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2441 127),(R (R Z7130 u28 28) u99 99),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3619⟩,⟨⟨Z644,(R Z4826 u76 76),Z644,Z644⟩,⟨(R u127 Z1588 127),(R Z5618 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2769 u125 125),(R (R (R Z7381 u52 52) u99 99) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3861⟩,⟨⟨Z871,Z5231,Z871,Z871⟩,⟨Z1787,Z5824,Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4297,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,Z5280,Z915,Z915⟩,⟨(R u102 Z1902 102),Z5858,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u108 Z3116 108),(R (R (R Z7825 u52 52) u99 99) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u102 Z286 102),Z4461,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1146 7),Z5388,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6906,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨Z443,Z4716,Z443,Z443⟩,⟨Z1358,(R Z5501 u91 91),Z1358,Z1358⟩,⟨(R u121 Z2547 121),(R (R Z7213 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R Z4877 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,Z5645,Z1650,Z1650⟩,⟨(R Z2851 u63 63),(R Z7469 u99 99),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4334 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5301,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6751,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z325 71),Z4599,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5408,Z1197,Z1197⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6976,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3534⟩,⟨⟨Z500,(R Z4785 u76 76),Z500,Z500⟩,⟨Z1485,Z5530,Z1485,Z1485⟩,⟨Z2613,(R Z7256 u28 28),Z2613,Z2613⟩,Z3782⟩,⟨⟨Z764,(R Z4899 u76 76),Z764,Z764⟩,⟨(R u65 Z1695 65),Z5685,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7541,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4358 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z5328,Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6795,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3328⟩,⟨⟨(R u7 Z341 7),Z4643,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R Z5437 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7073,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4809 u76 76) u91 91),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5579,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7314,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u1 Z827 1),(R Z5213 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1751 102),(R Z5800 u112 112),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z2939 57),(R (R (R Z7671 u52 52) u99 99) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4411,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5349,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2072 102),(R Z6845 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3380⟩,⟨⟨(R u1 Z389 1),Z4675,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5479 u91 91),Z1296,Z1296⟩,⟨(R Z2449 u112 112),(R (R (R Z7156 u52 52) u99 99) u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3639⟩,⟨⟨(R u78 Z681 78),(R Z4833 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1600 u91 91),Z5622,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2803 126),(R Z7401 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩,⟨⟨Z883,Z5238,Z883,Z883⟩,⟨Z1819,Z5829,Z1819,Z1819⟩,⟨(R u57 Z3021 57),(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5285 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z5869,Z1914,Z1914⟩,⟨(R u126 Z3208 126),(R (R Z7835 u52 52) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4480,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),Z5393,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6918,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3472⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4770 u76 76),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u84 Z1431 84),Z5509,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2556,Z7226,Z2556,Z2556⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R Z4881 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z5672,Z1655,Z1655⟩,⟨Z2855,(R (R Z7486 u52 52) u116 116),Z2855,Z2855⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4339 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5313 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6759,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z329 71),Z4614,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5413,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3550⟩,⟨⟨Z515,(R Z4791 u76 76),Z515,Z515⟩,⟨(R Z1496 u125 125),Z5560,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2637 u52 52),(R Z7273 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3801⟩,⟨⟨Z777,Z5195,Z777,Z777⟩,⟨Z1712,(R Z5690 u112 112),Z1712,Z1712⟩,⟨Z2907,(R (R Z7590 u28 28) u99 99),Z2907,Z2907⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4374,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,Z5334,Z1064,Z1064⟩,⟨(R u71 Z2023 71),(R Z6808 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨(R u71 Z361 71),(R Z4651 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5441 u91 91),Z1235,Z1235⟩,⟨Z2406,Z7084,Z2406,Z2406⟩,Z3609⟩,⟨⟨Z615,(R Z4817 u76 76),Z615,Z615⟩,⟨Z1558,Z5590,Z1558,Z1558⟩,⟨Z2748,Z7337,Z2748,Z2748⟩,Z3835⟩,⟨⟨(R u65 Z849 65),(R Z5218 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5809,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u57 Z2946 57),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4434,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5356 u112 112),Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z6856 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3386⟩,⟨⟨(R u1 Z405 1),Z4683,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5484 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2469 46),(R (R Z7186 u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3645⟩,⟨⟨(R u78 Z689 78),(R (R Z4842 u76 76) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7428,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u84 Z894 84),Z5243,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5835,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3034 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4307,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5289,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1954 102),(R Z6724 u99 99),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u7 Z302 7),Z4492,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5398 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z6922 u28 28),Z2204,Z2204⟩,Z3501⟩,⟨⟨(R u78 Z483 78),(R Z4776 u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1447,Z5517,Z1447,Z1447⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7238 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3760⟩,⟨⟨(R u71 Z740 71),(R (R Z4886 u76 76) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5676,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2862 127),(R Z7505 u99 99),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4021 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4346 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5319 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),(R (R Z6777 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z333 71),Z4627,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,(R Z5423 u91 91),Z1217,Z1217⟩,⟨Z2310,(R (R Z7029 u52 52) u116 116),Z2310,Z2310⟩,Z3568⟩,⟨⟨(R Z541 u76 76),(R Z4795 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u126 Z1533 126),(R Z5566 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2661 u116 116),(R (R Z7290 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3809⟩,⟨⟨(R Z782 u14 14),(R Z5201 u112 112),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1736 u42 42),(R Z5789 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2920,Z7607,Z2920,Z2920⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4394 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,Z5338,Z1073,Z1073⟩,⟨Z2038,(R Z6822 u99 99),Z2038,Z2038⟩,Z3353⟩,⟨⟨(R u71 Z365 71),(R Z4658 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),(R Z5448 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2427 u63 63),Z7112,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3615⟩,⟨⟨(R u78 Z629 78),(R Z4821 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1579 u63 63),Z5594,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2761,(R Z7356 u28 28),Z2761,Z2761⟩,Z3854⟩,⟨⟨(R u65 Z856 65),Z5227,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5819 u112 112),Z1770,Z1770⟩,⟨(R u121 Z2956 121),(R (R Z7725 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4446,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,Z5360,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z6867 u52 52) u99 99) u116 116),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3415⟩,⟨⟨(R u65 Z422 65),Z4695,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z5490 u91 91) u112 112),Z1326,Z1326⟩,⟨(R u57 Z2512 57),Z7197,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3654⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4846 u76 76),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1634,(R Z5632 u112 112),Z1634,Z1634⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7446 u28 28) u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3927⟩,⟨⟨(R u84 Z902 84),Z5250,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1859 108),(R Z5841 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R (R Z7801 u52 52) u99 99) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4285 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z5277,Z907,Z907⟩,⟨(R Z1894 u38 38),(R Z5850 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7818 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4454,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),Z5385,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z4710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u122 122),(R Z5496 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2541 121),Z7204,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨(R u7 Z707 7),(R Z4871 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,Z5640,Z1642,Z1642⟩,⟨Z2831,(R Z7461 u99 99),Z2831,Z2831⟩,(R Z3985 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4318 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z5296 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1963 102),Z6745,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z5404,Z1177,Z1177⟩,⟨(R Z2214 u44 44),(R Z6949 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3528⟩,⟨⟨Z496,(R Z4781 u76 76),Z496,Z496⟩,⟨(R (R Z1472 u30 30) u61 61),Z5526,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7252 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3776⟩,⟨⟨(R u71 Z749 71),(R Z4892 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z5682,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2874,(R (R Z7520 u52 52) u116 116),Z2874,Z2874⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4354 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5324 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6790,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319⟩,⟨⟨(R u7 Z338 7),Z4635,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,(R Z5431 u91 91),Z1223,Z1223⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7058 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z551,(R (R Z4804 u76 76) u91 91),Z551,Z551⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5574,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2719,Z7308,Z2719,Z2719⟩,Z3827⟩,⟨⟨(R u1 Z814 1),(R Z5208 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),(R Z5797 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2928,(R (R Z7625 u52 52) u116 116),Z2928,Z2928⟩,Z4223⟩⟩,⟨⟨⟨Z163,Z4403,Z163,Z163⟩,⟨Z1079,Z5346,Z1079,Z1079⟩,⟨(R u102 Z2059 102),(R Z6840 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3373⟩,⟨⟨(R u71 Z370 71),(R Z4667 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R Z5475 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),(R Z7131 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3620⟩,⟨⟨Z651,(R Z4830 u76 76),Z651,Z651⟩,⟨(R u127 Z1589 127),Z5619,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2770 u125 125),(R (R Z7386 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3862⟩,⟨⟨Z873,Z5232,Z873,Z873⟩,⟨Z1788,Z5825,Z1788,Z1788⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4298,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5281,Z917,Z917⟩,⟨(R u102 Z1903 102),Z5860,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R Z7830 u52 52) u99 99) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u78 Z287 78),Z4462,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1148 7),(R Z5390 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6907 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3443⟩,⟨⟨Z454,Z4722,Z454,Z454⟩,⟨(R Z1363 u28 28),(R Z5503 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7217 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u7 Z719 7),(R Z4878 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,Z5647,Z1651,Z1651⟩,⟨Z2852,(R (R (R Z7472 u52 52) u99 99) u116 116),Z2852,Z2852⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4335 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5305,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6753,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z326 71),Z4602,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,Z5409,Z1202,Z1202⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6980 u52 52) u116 116),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3545⟩,⟨⟨Z503,(R Z4786 u76 76),Z503,Z503⟩,⟨Z1487,(R Z5552 u112 112),Z1487,Z1487⟩,⟨Z2629,(R (R Z7263 u52 52) u116 116),Z2629,Z2629⟩,Z3783⟩,⟨⟨Z765,(R Z4901 u76 76),Z765,Z765⟩,⟨(R u65 Z1703 65),(R Z5687 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7546 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4359 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z5331,Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R Z6796 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3333⟩,⟨⟨(R u7 Z342 7),Z4644,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5438 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7079,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3593⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4811 u76 76) u91 91),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1553,Z5582,Z1553,Z1553⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7318 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3831⟩,⟨⟨(R u65 Z843 65),(R Z5214 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),Z5802,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2940 57),(R Z7672 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4415,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5350,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2081 u112 112),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),Z4678,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5481 u91 91) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),(R (R Z7161 u52 52) u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3641⟩,⟨⟨(R u78 Z683 78),(R Z4834 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7409 u52 52) u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3868⟩,⟨⟨(R Z887 u20 20),Z5239,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,⟨(R u57 Z3022 57),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5286,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,Z6717,Z1923,Z1923⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7846 u52 52) u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4482,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1163 71),Z5394,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6919,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3489⟩,⟨⟨(R u78 Z472 78),(R Z4771 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1435 84),Z5512,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,Z7227,Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u71 Z733 71),(R (R Z4883 u76 76) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R Z5673 u112 112),Z1656,Z1656⟩,⟨(R u127 Z2856 127),(R (R Z7488 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5314 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z330 71),(R Z4622 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1212,Z5415,Z1212,Z1212⟩,⟨Z2295,Z7011,Z2295,Z2295⟩,Z3563⟩,⟨⟨Z518,(R (R Z4792 u76 76) u112 112),Z518,Z518⟩,⟨(R Z1497 u125 125),Z5561,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2652,(R (R (R Z7276 u52 52) u99 99) u116 116),Z2652,Z2652⟩,Z3803⟩,⟨⟨Z778,Z5196,Z778,Z778⟩,⟨Z1715,(R Z5691 u112 112),Z1715,Z1715⟩,⟨Z2908,(R Z7592 u28 28),Z2908,Z2908⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z5335,Z1067,Z1067⟩,⟨Z2030,(R Z6811 u99 99),Z2030,Z2030⟩,Z3341⟩,⟨⟨(R u71 Z362 71),(R Z4652 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z5445 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2408,(R Z7085 u28 28),Z2408,Z2408⟩,Z3610⟩,⟨⟨(R Z621 u14 14),(R Z4818 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1559,(R Z5591 u112 112),Z1559,Z1559⟩,⟨Z2749,Z7338,Z2749,Z2749⟩,Z3837⟩,⟨⟨(R u65 Z851 65),(R Z5219 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5812,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u57 Z2947 57),Z7707,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4438,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨(R u57 Z2099 57),(R (R Z6861 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5485 u91 91),Z1316,Z1316⟩,⟨(R (R Z2479 u44 44) u64 64),Z7191,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3647⟩,⟨⟨(R u78 Z690 78),(R Z4843 u76 76),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5628,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2813 126),(R Z7437 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z3915 u91 91)⟩,⟨⟨Z895,Z5244,Z895,Z895⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5838 u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7774 u52 52) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),Z5290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1956 102),(R (R Z6729 u52 52) u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5399 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z6925 u99 99),Z2207,Z2207⟩,Z3503⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R (R Z4777 u76 76) u112 112),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7246 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R u71 Z742 71),(R (R Z4887 u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5677,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2865 127),Z7507,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4347 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5320 u91 91) u112 112),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z334,Z4628,Z334,Z334⟩,⟨(R u84 Z1219 84),(R (R Z5424 u91 91) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),Z7042,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3569⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4796 u76 76),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u126 Z1535 126),(R Z5567 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7292 u52 52) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3823⟩,⟨⟨(R u78 Z787 78),Z5202,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u102 Z1739 102),Z5790,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2924,(R (R Z7610 u52 52) u116 116),Z2924,Z2924⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4396 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,Z5340,Z1074,Z1074⟩,⟨Z2047,(R (R Z6827 u52 52) u116 116),Z2047,Z2047⟩,Z3355⟩,⟨⟨(R u71 Z366 71),(R Z4660 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R Z5451 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2438,(R (R Z7116 u52 52) u116 116),Z2438,Z2438⟩,Z3616⟩,⟨⟨(R u78 Z631 78),(R Z4822 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1581,Z5595,Z1581,Z1581⟩,⟨Z2764,(R (R (R Z7360 u28 28) u52 52) u116 116),Z2764,Z2764⟩,Z3858⟩,⟨⟨Z859,(R Z5228 u112 112),Z859,Z859⟩,⟨Z1771,(R Z5820 u112 112),Z1771,Z1771⟩,⟨(R u121 Z2957 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4258⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4447,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z5361,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6872 u52 52) u116 116),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3417⟩,⟨⟨(R u65 Z424 65),Z4699,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5491 u91 91) u112 112),Z1328,Z1328⟩,⟨(R u57 Z2518 57),Z7199,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4847 u76 76),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1637,(R Z5634 u112 112),Z1637,Z1637⟩,⟨Z2825,(R Z7448 u28 28),Z2825,Z2825⟩,Z3939⟩,⟨⟨(R u84 Z903 84),(R Z5251 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1862 108),(R Z5843 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7806 u52 52) u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R Z4286 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26985 ok26985)
