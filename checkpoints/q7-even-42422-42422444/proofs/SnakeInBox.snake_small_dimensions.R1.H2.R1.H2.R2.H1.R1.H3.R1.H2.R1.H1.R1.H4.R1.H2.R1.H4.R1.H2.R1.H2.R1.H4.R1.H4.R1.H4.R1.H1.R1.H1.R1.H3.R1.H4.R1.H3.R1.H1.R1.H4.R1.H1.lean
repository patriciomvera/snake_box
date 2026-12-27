import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s30744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7895909108658213191704) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 117660629778496) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 1130507970812559392) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800631) (lf 936849889374634032) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887652990688889487364) (lf 8412697165899917639704) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 963875880487796800) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 1130525565414785092) (lf 14094467220) (lf 14094467220)) (lf 3162383)) (node (node (lf 14429642899) (lf 9150566931048665137180) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 1026938371241181270) (lf 12416639157) (lf 12416639157)) (node (lf 6510338081) (lf 6051207673089068548108) (lf 6510338081) (lf 6510338081)) (lf 3440961)) (node (node (lf 846763051944411276) (lf 8486403092794760036404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1130484879725854732) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 7305658335394219212826) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3187075))) (node (node (node (lf 1597573) (lf 9150359763266782461976) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 136352864600136) (lf 12416589991) (lf 12416589991)) (node (lf 14027415749) (lf 1130517866685792292) (lf 14027415749) (lf 14027415749)) (node (lf 16712122552) (lf 114361558040656) (lf 16712122552) (lf 16712122552))) (node (node (lf 3288473609) (lf 83571340296216) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 8486529200181396406336) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 6051162634893771505672) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490073)) (node (node (lf 10330573011789929414664) (lf 100067101294636) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058221) (lf 1035947769519194202) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 8781415867995595816972) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 53330676293661) (lf 1026919679543509044) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369576645) (lf 1130485979774369812) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324327) (lf 747685504979615776) (lf 69826438324327) (lf 69826438324327)) (lf 83571339624459))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783114616842) (lf 14630764634) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6375989323) (lf 1130507971483648042) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 999903577189843006) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 8265123239698251857992) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 828750301493461000) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 828750302635262088) (lf 8486403088396713525292) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738356162593) (lf 1080987064327864416) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062975421309026468) (lf 7305604288900155785236) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178845)) (node (node (lf 123705863938201) (lf 8043645207327418089526) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007083520195) (lf 1130493676490096662) (lf 127007083520195) (lf 127007083520195)) (node (lf 141303419363505) (lf 765702102512386084) (lf 141303419363505) (lf 141303419363505)) (lf 1080962874132037643))) (node (node (node (lf 40133852274697) (lf 7896107267041817853976) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 16107044970) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 138001461477438) (lf 131956429430984) (lf 131956429430984)) (lf 3350935)) (node (node (lf 10537312389) (lf 864776898818342940) (lf 10537312389) (lf 10537312389)) (node (lf 65425170161687) (lf 9150666034429723279432) (lf 65425170161687) (lf 65425170161687)) (node (lf 191321466421276) (lf 101164197281800) (lf 191321466421276) (lf 191321466421276)) (lf 3309873)) (node (node (lf 18143888187405) (lf 1116987274044571692) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 1130485978969063432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108012517094375590) (lf 6494019608349008805910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506539)) (node (node (lf 15235113123) (lf 981884781439172662) (lf 15235113123) (lf 15235113123)) (node (lf 5973286983) (lf 1130496975293464602) (lf 5973286983) (lf 5973286983)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635)) (lf 16643981323)))) (node (node (node (node (lf 155655) (lf 8486204919017992585240) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 126456722931776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 1130517866417356832) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130791) (lf 1071953475720118320) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 8412724187497681911832) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 8412697187890150195264) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1130525565549002822) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 1253401) (lf 1008892085552283676) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 8412724223781565628506) (lf 16711622839) (lf 16711622839)) (node (lf 53332287299617) (lf 7453160222693544607756) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 1564833) (lf 8855401024664405458996) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7674611231267590848538) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 106663500726404) (lf 7896017195049270280216) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879620745) (lf 125358687682646) (lf 11879620745) (lf 11879620745)) (node (lf 14027366541) (lf 1130500274633703462) (lf 14027366541) (lf 14027366541)) (node (lf 2056429) (lf 130854232637528) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8855473088855513284672) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 5682263782215928414216) (lf 66526963769431) (lf 66526963769431)) (lf 3277083)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 9150666044325327929434) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 891813890684928012) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 10625612834976674545680) (lf 105565330604086) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15369543813) (lf 1130494775867523092) (lf 15369543813) (lf 15369543813)) (node (lf 16108085478) (lf 891813892027105312) (lf 16108085478) (lf 16108085478)) (lf 810742494416699403))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (node (lf 11544125602) (lf 131956428636256) (lf 11544125602) (lf 11544125602)) (node (lf 7449862223) (lf 1130517867088445482) (lf 7449862223) (lf 7449862223)) (node (lf 1157561459784024256) (lf 936856480538820676) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 29138736029701) (lf 10469851164) (lf 29138736029701) (lf 29138736029701)) (node (lf 103916265447573) (lf 8486511190180933402696) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107521051) (lf 720650713075810312) (lf 6107521051) (lf 6107521051)) (lf 3162411)) (node (node (lf 10404368996933625331722) (lf 8265105209906579554348) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1441187619047604256) (lf 1035953267077333092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449927719) (lf 936849887495585812) (lf 7449927719) (lf 7449927719)) (lf 3375457)) (node (node (lf 1335331) (lf 8486403093894271664182) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 138001058545686) (lf 126457260597442) (lf 126457260597442)) (node (lf 1153054011731837136) (lf 909828290805055524) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026920777309929483))) (node (node (node (lf 9740205143287027277830) (lf 900803495471939608) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6936768500368374268044) (lf 16107159664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 16845832280) (lf 1761491) (lf 1761491)) (lf 3383707)) (node (node (lf 1237015) (lf 8486403079600620503068) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8412697199984778100822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 7674701293364533772296) (lf 53332690001999) (lf 53332690001999)) (lf 3473717)) (node (node (lf 10477894764999764770828) (lf 109963242962996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 8121016421) (lf 936849887629803542) (lf 8121016421) (lf 8121016421)) (lf 3482023)) (node (node (lf 55528894275619) (lf 8486511180285328752694) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416069) (lf 1130511268944838682) (lf 5436416069) (lf 5436416069)) (node (lf 2056371) (lf 891803991590617126) (lf 2056371) (lf 2056371)) (lf 105561572507659)))) (node (node (node (node (lf 286731) (lf 6715389545532692463640) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 12885934144) (lf 12282290339) (lf 12282290339)) (node (lf 58829979639883) (lf 1130494776941264932) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 104465953390654) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 9150593950447406153752) (lf 647179) (lf 647179)) (node (lf 11215908654132681342992) (lf 9150566950839874437184) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1130525565817438282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277077)) (node (node (lf 18143619768329) (lf 8486529180390187106332) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 1008926171754922074) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 7453178237092054122508) (lf 141302345375905) (lf 141302345375905)) (lf 3342661)) (node (node (lf 1826971) (lf 9150566944242804670516) (lf 1826971) (lf 1826971)) (node (lf 13490495683) (lf 138001058463756) (lf 13490495683) (lf 13490495683)) (node (lf 1957999) (lf 909828290133966874) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 8855247886883911794712) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 136353804124246) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756332376204) (lf 1130512369261789222) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941693) (lf 7674737351848366751806) (lf 1941693) (lf 1941693))) (node (node (lf 5570207763) (lf 8855247889082935050268) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 1116998269160849472) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 7453151213295266594824) (lf 66526426882073) (lf 66526426882073)) (lf 3522845)) (node (node (lf 88520954912905) (lf 125355869110316) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216672815) (lf 1026943867457142880) (lf 69823216672815) (lf 69823216672815)) (node (lf 1035953273856082082) (lf 8191210129628363997196) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408215)) (node (node (lf 87046201075363972785569808) (lf 123157516910646) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 47834058006599) (lf 1130511268542185492) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958118) (lf 7231979448788838760480) (lf 1958118) (lf 1958118)) (lf 900814488306286599))) (node (node (node (lf 13221666949) (lf 10201579544) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 15301689444) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 138001058758704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3219847) (lf 1071971067906162768) (lf 3219847) (lf 3219847))) (node (node (lf 10268876947) (lf 7379562406379015110684) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571348) (lf 8486529204579442917448) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610245066955) (lf 828753600028393480) (lf 122610245066955) (lf 122610245066955)) (lf 3375405)) (node (node (lf 14698127515) (lf 981879283881033772) (lf 14698127515) (lf 14698127515)) (node (lf 106115691389089) (lf 9150666050922397696102) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 828750302432985110) (lf 131407143526567) (lf 131407143526567)) (lf 3539297)) (node (node (lf 11208532131) (lf 8265105215404137693238) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1130514567211335702) (lf 1646665) (lf 1646665)) (node (lf 1153054011731607728) (lf 828755801064947750) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 14362001419))) (node (node (node (lf 109961364447364) (lf 8265105198911463276568) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709974640019669132) (lf 8265042170506912530496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1130512370872401982) (lf 14698602707) (lf 14698602707)) (lf 3260681)) (node (node (lf 10256777027746147745798) (lf 8265105201110486532124) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135801968320663) (lf 9150566962934502342742) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393756520526) (lf 7305793433487435923464) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3424567)) (node (node (lf 103914386186389) (lf 12080463924) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570650179) (lf 1130507969201946632) (lf 5570650179) (lf 5570650179)) (node (lf 8121016393) (lf 8191210135125922136086) (lf 8121016393) (lf 8121016393)) (lf 3506547)) (node (node (lf 11611185315) (lf 8855464076158700388406) (lf 11611185315) (lf 11611185315)) (node (lf 4899512329) (lf 137999044771866) (lf 4899512329) (lf 4899512329)) (node (lf 1126035161941164210) (lf 792726998811541546) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1026940568519524363)))) (node (node (node (node (lf 548899) (lf 7895981166252251250712) (lf 548899) (lf 548899)) (node (lf 126456052375714) (lf 125357748158536) (lf 126456052375714) (lf 126456052375714)) (node (lf 12175328519692063694858) (lf 1130507971080994852) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 141303956299961) (lf 107764488273988) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214731789) (lf 9150611964845915668504) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 1008911876761583680) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976533143) (lf 1130534362313244752) (lf 122609976533143) (lf 122609976533143)) (lf 3227927)) (node (node (lf 48930482233365) (lf 8855473069064303984668) (lf 48930482233365) (lf 48930482233365)) (node (lf 9150449853405433594008) (lf 9150612001129799385178) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1153045214564843680) (lf 828755799320117260) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 999903581619568790) (lf 8855446060660679245876) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15369543875) (lf 1130514566540247052) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929839) (lf 891797394520850458) (lf 62129856929839) (lf 62129856929839)) (lf 10200743947))) (node (node (node (lf 4630618117) (lf 8412535036313332006936) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1130525563401519142) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 909831584239665214) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 8855256896282189807644) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 963880278534307912) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426767385) (lf 6051207670890045292552) (lf 66526426767385) (lf 66526426767385)) (lf 3277089)) (node (node (lf 720660063086346376) (lf 11543756844) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1432213954964668462) (lf 1035951068054077536) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1603336999258325028) (lf 999876089399148556) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227993)) (node (node (lf 12953329817) (lf 131953610063926) (lf 12953329817) (lf 12953329817)) (node (lf 98531217785703672605851654) (lf 1130525562193559572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 8191210140623480274976) (lf 62129856716849) (lf 62129856716849)) (lf 981883680853491723))) (node (node (node (lf 319495) (lf 8486367048604578218008) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 15435907174) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206729) (lf 1130514568956166192) (lf 15101206729) (lf 15101206729)) (lf 3285391)) (node (node (lf 99516339658901) (lf 8486367050803601473564) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8855473093253559795784) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 855785093397463048) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178801)) (node (node (lf 18143888236565) (lf 1035922479409578028) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 136347898544234) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 828752501456273430) (lf 135805189808295) (lf 135805189808295)) (lf 3539301)) (node (node (lf 11476983971) (lf 963870384271835190) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1130534358420930582) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987)) (lf 15435874315))) (node (node (node (lf 614411) (lf 8855401009271242670104) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 900825487046672448) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130525565012131902) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 100615582834835) (lf 8265123215508996046876) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8855446079352376918102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 891787498916200456) (lf 15101321431) (lf 15101321431)) (lf 3309887)) (node (node (lf 103914386137229) (lf 8486367063997741006900) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 1130517864806744072) (lf 14161584323) (lf 14161584323)) (node (lf 8121098313) (lf 999881586957287446) (lf 8121098313) (lf 8121098313)) (lf 3424633)) (node (node (lf 11611185285) (lf 1035927978309894198) (lf 11611185285) (lf 11611185285)) (node (lf 5973286921) (lf 1130494776672829472) (lf 5973286921) (lf 5973286921)) (node (lf 8121147479) (lf 855777393594843178) (lf 8121147479) (lf 8121147479)) (lf 1080987063388209163))))) (node (node (node (node (node (lf 155653) (lf 8043483061248158040088) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 119859653066816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792580) (lf 1130511269347491872) (lf 114362699792580) (lf 114362699792580)) (node (lf 7986798679) (lf 101166881636400) (lf 7986798679) (lf 7986798679))) (node (node (lf 11610988677) (lf 8855419023669752184856) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 9150548936441364922432) (lf 4228243495) (lf 4228243495)) (node (lf 14094467220) (lf 1130534361507938372) (lf 14094467220) (lf 14094467220)) (lf 3211535)) (node (node (lf 118209782145171) (lf 981870489130188828) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1035945570495938646) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018385) (lf 6272568601973985820684) (lf 53332690018385) (lf 53332690018385)) (lf 3473729)) (node (node (lf 846764701413179532) (lf 900818889976905780) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 1130485979237498892) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 747682206444732442) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 1335443) (lf 774702707247513624) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 13422805064) (lf 11879637129) (lf 11879637129)) (node (lf 14027415693) (lf 1130525563267301412) (lf 14027415693) (lf 14027415693)) (node (lf 17181909176) (lf 999913478834339920) (lf 17181909176) (lf 17181909176))) (node (node (lf 5435957257) (lf 9150666008041444212760) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 8855464081656258527296) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553853078) (lf 6272523563778688778248) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162395)) (node (node (lf 10330573015638421454856) (lf 7379517379178834346028) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685058205) (lf 1080983764853407834) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 828759097855049740) (lf 7181459523) (lf 7181459523)) (lf 3260747)) (node (node (lf 35736342700049) (lf 8855473082258443518004) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495621) (lf 1130488178797658132) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833871) (lf 765699903489130528) (lf 61030076833871) (lf 61030076833871)) (lf 810733698323546123))) (node (node (node (lf 10000343173) (lf 119856968712216) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 125359358771296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 1130511270018580522) (lf 7449731147) (lf 7449731147)) (node (lf 17248952545) (lf 1071961172301512766) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 8412697192288196706376) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 7010483398720960593928) (lf 6376087627) (lf 6376087627)) (lf 3227943)) (node (node (lf 1269787) (lf 900814490588217388) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 1117015861346893920) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741613220) (lf 693635712381304852) (lf 129757741613220) (lf 129757741613220)) (lf 3211615)) (node (node (lf 123708011454621) (lf 8486367065097252634678) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023060679) (lf 1130494776001740822) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507191877809) (lf 828759099465662500) (lf 132507191877809) (lf 132507191877809)) (lf 12214255627))) (node (node (node (lf 9739988966106397196292) (lf 8043681219631762702360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 16643981418) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 138001998348358) (lf 1728595) (lf 1728595)) (lf 3449251)) (node (node (lf 12147990677) (lf 7896107269240841109532) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 1080973870188331080) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1071957875511640072) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 2214830101) (lf 8412535051706494795828) (lf 2214830101) (lf 2214830101)) (node (lf 9445602264933595480224) (lf 1130488177992351752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720617126) (lf 792716003695263766) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539307)) (node (node (lf 8338730055520019054755) (lf 8855419040162426601526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 1130500273828397082) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603)) (lf 1032203)))) (node (node (node (node (lf 286727) (lf 702645111867277336) (lf 286727) (lf 286727)) (node (lf 10847144912192639614982) (lf 12885770304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362699792520) (lf 137999447425056) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712130775) (lf 891817192172601406) (lf 16712130775) (lf 16712130775))) (node (node (lf 139271) (lf 8486511163792654336024) (lf 139271) (lf 139271)) (node (lf 35737416622125) (lf 8486484164185122619456) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 1130534361642156102) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 18143619768341) (lf 8855446047466539712540) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297241) (lf 8486511200076538052698) (lf 136901614297241) (lf 136901614297241)) (node (lf 12986944728738332016672) (lf 6125012663782550487052) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195205)) (node (node (lf 1826977) (lf 8412697181293080428596) (lf 1826977) (lf 1826977)) (node (lf 1459205866317692932) (lf 1130494775330652172) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941733) (lf 765696604954247194) (lf 1941733) (lf 1941733)) (lf 3408255))) (node (node (node (lf 1089541) (lf 8264952076524132401176) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 126458199326806) (lf 12416491657) (lf 12416491657)) (node (lf 15906513037) (lf 138001058676774) (lf 15906513037) (lf 15906513037)) (node (lf 2056381) (lf 7305793463174249873470) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 8855211860285916020764) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 1080969471202246720) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348761) (lf 5903624711100845686792) (lf 53332287348761) (lf 53332287348761)) (lf 3293467)) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356211759) (lf 1080983765792981082) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 936849886958714892) (lf 15369789603) (lf 15369789603)) (lf 3260753)) (node (node (lf 10625756950164750401552) (lf 109963377180726) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369543813) (lf 1130496974890811412) (lf 15369543813) (lf 15369543813)) (node (lf 16108085478) (lf 936849888300892192) (lf 16108085478) (lf 16108085478)) (lf 819749693805658123))) (node (node (node (lf 11074117765) (lf 10201415704) (lf 11074117765) (lf 11074117765)) (node (lf 1400994) (lf 136354475212896) (lf 1400994) (lf 1400994)) (node (lf 1712209) (lf 138000118513706) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 936857580050448454) (lf 3162371) (lf 3162371))) (node (node (lf 83417800140907063963435012) (lf 131951865233436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 8855446071655795523656) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905995) (lf 6272631650169745866760) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 1270064574820999178) (lf 9150548925446248644652) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 175926222913568) (lf 9150666049822886068324) (lf 175926222913568) (lf 175926222913568)) (node (lf 6912794663) (lf 101165002588180) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 2617548835) (lf 9150485880549023481910) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789314) (lf 1130507970141470742) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153054011731837104) (lf 936849888569327652) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080963973643681803))) (node (node (node (lf 10268778629) (lf 9150485864056349065240) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486564) (lf 16644030584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 138003608961118) (lf 1794259) (lf 1794259)) (lf 3178761)) (node (node (lf 47832447000599) (lf 8855337961075482624028) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 8486484176279750525014) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701911) (lf 855758701897170952) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 88521223397525) (lf 119858847760436) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 6913040457) (lf 101165136805910) (lf 6913040457) (lf 6913040457)) (lf 3359091)) (node (node (lf 55528894341157) (lf 1008906379203444790) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1130512368456482842) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 8191246172719034187814) (lf 1859795) (lf 1859795)) (lf 1008923970718318603)))) (node (node (node (node (lf 548875) (lf 94568200896536) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 117661166649416) (lf 15503515811) (lf 15503515811)) (node (lf 58829979607107) (lf 1130496975964553252) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577650871) (lf 1071961177267748926) (lf 16577650871) (lf 16577650871))) (node (node (lf 647175) (lf 1008889887871205400) (lf 647175) (lf 647175)) (node (lf 11216124835161333678124) (lf 981890280339488832) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 1130534361910591562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326229)) (node (node (lf 48930482233367) (lf 1026906484061798428) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526425) (lf 8486529214475047567450) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 828752500785184780) (lf 140752589668560) (lf 140752589668560)) (lf 3162439)) (node (node (lf 1564823) (lf 981883683269722164) (lf 1564823) (lf 1564823)) (node (lf 13490495683) (lf 1130507969470382092) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929895) (lf 101165405241370) (lf 62129856929895) (lf 62129856929895)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 14362329174) (lf 101166211170440) (lf 101166211170440)) (node (lf 129755929673868) (lf 1130514568285077542) (lf 129755929673868) (lf 129755929673868)) (node (lf 140754267504828) (lf 891817185730150462) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1812127763) (lf 810733703289798684) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8043744296414825070664) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 666607517547266056) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 101715094446217) (lf 126455380754476) (lf 101715094446217) (lf 101715094446217)) (node (lf 1432179870104207406) (lf 8855464099248444571744) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1876069) (lf 7453376395475658784780) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 10805813401) (lf 125356540198966) (lf 10805813401) (lf 10805813401)) (node (lf 56630151028807) (lf 1130512368053829652) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 7453340377673756033056) (lf 1974385) (lf 1974385)) (lf 1008900880973791243))) (node (node (node (lf 13221798021) (lf 7896071238244798824472) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 131956697071716) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 1130507971886301232) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227907)) (node (node (lf 10537312403) (lf 7896071240443822080028) (lf 10537312403) (lf 10537312403)) (node (lf 828761849185206420) (lf 8855464086054305038408) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126021967331868874) (lf 6494019600652427411464) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3391789)) (node (node (lf 120407060603027) (lf 9150566939844758159404) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 1080990362862747750) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 720658409657204758) (lf 135805726941383) (lf 135805726941383)) (lf 3391845)) (node (node (lf 11476967587) (lf 8412679167994082541622) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1130517865746268182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011597390000) (lf 828759099599880230) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 15301640199))) (node (node (node (lf 106507) (lf 8412679151501408124952) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8486403099391829803072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 1130514569895690302) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 10256777044238889312274) (lf 8412679153700431380508) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 7010591510958326464662) (lf 981902374967394390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932669026382) (lf 7674728314962298044424) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3522871)) (node (node (lf 103914386186381) (lf 136351522422836) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644392003) (lf 1130511267736879112) (lf 6644392003) (lf 6644392003)) (node (lf 8121098341) (lf 891795195497594902) (lf 8121098341) (lf 8121098341)) (lf 3252619)) (node (node (lf 12148056227) (lf 9150611981338590085174) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 1130525562596212762) (lf 5973352521) (lf 5973352521)) (node (lf 2023543) (lf 909828291207708714) (lf 2023543) (lf 2023543)) (lf 119855223881739)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043555118842196099096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 126457259802696) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1130511269615927332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181909238) (lf 936857586492899398) (lf 17181909238) (lf 17181909238))) (node (node (lf 3288473613) (lf 1026904286380720152) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333661712) (lf 8855446067257749012544) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568553951430) (lf 138003608223832) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277079)) (node (node (lf 48929945329673) (lf 1116978477548781596) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 1026940570264436826) (lf 12953559221) (lf 12953559221)) (node (lf 140752589553824) (lf 7010528436916257636364) (lf 140752589553824) (lf 140752589553824)) (lf 3293511)) (node (node (lf 1318945) (lf 1008905281033994292) (lf 1318945) (lf 1318945)) (node (lf 1646789) (lf 1130517865075179532) (lf 1646789) (lf 1646789)) (node (lf 69826572574823) (lf 8781559990880253329434) (lf 69826572574823) (lf 69826572574823)) (lf 1008889885857349643))) (node (node (node (lf 2483200005) (lf 8486322012608304431128) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 14630600794) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 1130534359494672422) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 936853182003937342) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8855401035659521736776) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 6493929528659879837704) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326241)) (node (node (lf 828750302635278484) (lf 7379562415175108132908) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575607) (lf 1080987063388291168) (lf 12953575607) (lf 12953575607)) (node (lf 129757741859012) (lf 5903633724897170210836) (lf 129757741859012) (lf 129757741859012)) (lf 3277145)) (node (node (lf 15100813465) (lf 136351656640566) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1130534358286712852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7583965233) (lf 7674737335355692335136) (lf 7583965233) (lf 7583965233)) (lf 1008905279020367883))) (node (node (node (lf 581639) (lf 864774698452910104) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 131956831289446) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948553) (lf 1130517867491098672) (lf 16174948553) (lf 16174948553)) (lf 3293443)) (node (node (lf 10537345173) (lf 864776897476165660) (lf 10537345173) (lf 10537345173)) (node (lf 34638307680279) (lf 9150620998433449492552) (lf 34638307680279) (lf 34638307680279)) (node (lf 794715) (lf 882806691161735176) (lf 794715) (lf 794715)) (lf 3211569)) (node (node (lf 18143888236557) (lf 1080958476085968940) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 1117024657439916144) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 738672808166719510) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342697)) (node (node (lf 12013854883) (lf 8265123229802647207990) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1130491477735243802) (lf 48933703852103) (lf 48933703852103)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 868359))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 8043744292016778559552) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 1130534361105285182) (lf 14161584277) (lf 14161584277)) (lf 3244301)) (node (node (lf 12282175639) (lf 8412697168098940895260) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 9150593984532266614870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070935) (lf 936823495189987336) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 9150449850652492824628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 137997836812296) (lf 15235326147) (lf 15235326147)) (node (lf 1621357445350457416) (lf 1071939182068957206) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3449251)) (node (node (lf 15369347237) (lf 100064014712886) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 1130496975696117792) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147447) (lf 8191210146121038413866) (lf 8121147447) (lf 8121147447)) (lf 123153758814219))))) (node (node (node (node (node (lf 286725) (lf 8264843990133075312664) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1130512368859136032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798647) (lf 7453340386469849055280) (lf 7986798647) (lf 7986798647))) (node (node (lf 11611119757) (lf 9150566928849641881624) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 963875881829974080) (lf 7449468967) (lf 7449468967)) (node (lf 1605780) (lf 1130514570432561222) (lf 1605780) (lf 1605780)) (lf 3244303)) (node (node (lf 14429905047) (lf 8412724189696705167388) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 1080981566769725526) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690018337) (lf 6493929530858903093260) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 1319067) (lf 8265105214304626065460) (lf 1319067) (lf 1319067)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 828755800259641370) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 119861129461846) (lf 12416508041) (lf 12416508041)) (node (lf 13624713357) (lf 1130534359360454692) (lf 13624713357) (lf 13624713357)) (node (lf 2056411) (lf 1071971072872398928) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 7379472334386467536924) (lf 3288604689) (lf 3288604689)) (node (lf 131954281685164) (lf 1026926276613275712) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798001593970114710) (lf 6493884492663606050824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195163)) (node (node (lf 10330573015638421438472) (lf 8043600165833586163756) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12684992669) (lf 1117012562409242714) (lf 12684992669) (lf 12684992669)) (node (lf 7181459491) (lf 792710506137124876) (lf 7181459491) (lf 7181459491)) (lf 3178833)) (node (node (lf 53328528744465) (lf 9150666023434607001652) (lf 53328528744465) (lf 53328528744465)) (node (lf 1876165) (lf 1130491477332590612) (lf 1876165) (lf 1876165)) (node (lf 69826438324303) (lf 8191120068630932701216) (lf 69826438324303) (lf 69826438324303)) (lf 10469212171))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (node (lf 11544125602) (lf 126458870415456) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 1130512369530224682) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 7674737355146901635140) (lf 17248952513) (lf 17248952513))) (node (node (lf 29138736029715) (lf 125354795368476) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740181) (lf 8486484168583169130568) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 7305631303900850290696) (lf 6376087579) (lf 6376087579)) (lf 3260711)) (node (node (lf 50029725442067) (lf 900814491930394668) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 8855473108646722584676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 720657310145576980) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 123708011454617) (lf 7896107283534492270646) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044291) (lf 1130496975025029142) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507057660081) (lf 792723700276658212) (lf 132507057660081) (lf 132507057660081)) (lf 864791188308672523))) (node (node (node (lf 79791760533807327459983364) (lf 8265042148516679974936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511117) (lf 1032298) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 138002266783818) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 12147925125) (lf 8265042150715703230492) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 1117002667207360584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 7231979435594699227144) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 2214830093) (lf 9150404814656219037748) (lf 2214830093) (lf 2214830093)) (node (lf 9445602264933327044768) (lf 1130491476527284232) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 855785094336987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 1351717) (lf 981884782781349942) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 138001058578458) (lf 4899528713) (lf 4899528713)) (node (lf 2056419) (lf 7305766428382346068006) (lf 2056419) (lf 2056419)) (lf 105560230330375)))) (node (node (node (node (lf 548871) (lf 8855139800492854706200) (lf 548871) (lf 548871)) (node (lf 10847144912193109417990) (lf 131954281152576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362699776136) (lf 1130525562998865952) (lf 114362699776136) (lf 114362699776136)) (node (lf 16712130743) (lf 909831590682116158) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 1008889886529028120) (lf 385041) (lf 385041)) (node (lf 35737416605713) (lf 981890278997311552) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 1130517869235929162) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 13745439023113) (lf 9150593952646429409308) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8855446081551400173658) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490641) (lf 6272586616372495335436) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 1269911) (lf 8486484157588052852788) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 1130496974353940492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 8191120065332397817882) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 872488965) (lf 8412526029114077249560) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 14362165334) (lf 12416589961) (lf 12416589961)) (node (lf 129756332376260) (lf 1130507971215212582) (lf 129756332376260) (lf 129756332376260)) (node (lf 2105581) (lf 7674728344649111994430) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 7896017197248293535772) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 105561572851776) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882121) (lf 828743704423596040) (lf 66526426882121) (lf 66526426882121)) (lf 3391773)) (node (node (lf 88520954929289) (lf 119858310889516) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 1117012562812010586) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 101164465717260) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 10625756967207516209168) (lf 117659958689846) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (node (lf 1966319) (lf 101165807894560) (lf 1966319) (lf 1966319)) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 15033417824) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1130525563669954602) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 1071965570348023878) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 136349911810076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 9150593976835685220424) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909840411) (lf 6493992579054663139336) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 1270064574753816586) (lf 963864886713696300) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 106115691421857) (lf 1080989263351119972) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 891794095985967124) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 2885984291) (lf 900819989488533558) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129735) (lf 1130511268676403222) (lf 126458200129735) (lf 126458200129735)) (node (lf 1085498367919390896) (lf 101166076330020) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 12885426187))) (node (node (node (lf 13490004101) (lf 900803496814116888) (lf 13490004101) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 7896107289032050409536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 138004682702958) (lf 1728707) (lf 1728707)) (lf 3211529)) (node (node (lf 47832446984211) (lf 9150485866255372320796) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 981902373625217110) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 8191210127429340741640) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 8121098343) (lf 7305766419586253045782) (lf 8121098343) (lf 8121098343)) (lf 3391859)) (node (node (lf 55528894275589) (lf 8855446061760190873654) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973286981) (lf 1130514567479771162) (lf 5973286981) (lf 5973286981)) (node (lf 1859763) (lf 8781650069469870669862) (lf 1859763) (lf 1859763)) (lf 1008926169741606919)))) (node (node (node (node (lf 286739) (lf 7084324427007554584600) (lf 286739) (lf 286739)) (node (lf 15503646887) (lf 119860189937736) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1130500274499485732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 891820490707484740) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105863934033926) (lf 8486529178191163850776) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124826914795126800) (lf 8412724209487914467392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 138002668650576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 48929945346057) (lf 8855464061865049227292) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711688377) (lf 1026940568922259546) (lf 16711688377) (lf 16711688377)) (node (lf 123709957996704) (lf 738667310608580620) (lf 123709957996704) (lf 123709957996704)) (lf 3211591)) (node (node (lf 1826967) (lf 8412724202890844700724) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 1130511268005314572) (lf 1614019) (lf 1614019)) (node (lf 69826572574827) (lf 7453340374375221149722) (lf 69826572574827) (lf 69826572574827)) (lf 774702701744422923))) (node (node (node (lf 1409392645) (lf 7379517368183718068248) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 123159932829786) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756332327052) (lf 1130517866820010022) (lf 129756332327052) (lf 129756332327052)) (node (lf 69826438225983) (lf 8191246185913173721150) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8265105225299742343240) (lf 12282388643) (lf 12282388643)) (node (lf 53332287234073) (lf 8191020976244990836744) (lf 53332287234073) (lf 53332287234073)) (lf 3211553)) (node (node (lf 101715631349897) (lf 11543593004) (lf 101715631349897) (lf 101715631349897)) (node (lf 1432213955031851054) (lf 1026943868799320160) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 6778806309) (lf 891789697939456012) (lf 6778806309) (lf 6778806309)) (lf 3490135)) (node (node (lf 12953329821) (lf 126456051843126) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 1130514567077117972) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211025) (lf 7674701306558673305632) (lf 7584211025) (lf 7584211025)) (lf 12080021515))) (node (node (node (lf 73735) (lf 8043645190834743672856) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 136354743648356) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 1130511270421233712) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3252619)) (node (node (lf 12147925139) (lf 8043645193033766928412) (lf 12147925139) (lf 12147925139)) (node (lf 846776247694688404) (lf 9150611991234194735176) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126021967331868826) (lf 828755799051681800) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3440941)) (node (node (lf 119857237680274) (lf 8855446056262632734764) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115557171361) (lf 1117019159881777254) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941351) (lf 6272631657866327261206) (lf 135805726941351) (lf 135805726941351)) (lf 3424613)) (node (node (lf 12013838499) (lf 8855401025763917086774) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 137998776336406) (lf 48933166964805) (lf 48933166964805)) (node (lf 974899) (lf 855785095410728998) (lf 974899) (lf 974899)) (lf 15301640203))) (node (node (node (lf 221195) (lf 8486466127796380549144) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 900825485704495168) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1130517868430622782) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 10256777044238889312262) (lf 8855401011470265925660) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925158) (lf 8412724221582542372950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577635406) (lf 882780299661443080) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3244351)) (node (node (lf 88521223348365) (lf 7379562419573154644020) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1130512367248523272) (lf 13356277955) (lf 13356277955)) (node (lf 7584129097) (lf 8781541974282720559126) (lf 7584129097) (lf 7584129097)) (lf 3375481)) (node (node (lf 15369281699) (lf 1026920779055136822) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 1130534358689366042) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523817079) (lf 101166478983210) (lf 8523817079) (lf 8523817079)) (lf 1026943867054456839)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 13422641224) (lf 12416508069) (lf 12416508069)) (node (lf 14698504387) (lf 1130512369127571492) (lf 14698504387) (lf 14698504387)) (node (lf 140754200477880) (lf 108863999901766) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957261) (lf 8855473066865280729112) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 9150593972437638709312) (lf 12953460909) (lf 12953460909)) (node (lf 999917328870719638) (lf 138004682096728) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293463)) (node (node (lf 48930482233353) (lf 9150666010240467468316) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 1035947768177016922) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 765688908372852748) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 35736342732825) (lf 8486529193584326639668) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576645) (lf 1130525561656688652) (lf 15369576645) (lf 15369576645)) (node (lf 62129856897103) (lf 999883785980543002) (lf 62129856897103) (lf 62129856897103)) (lf 1026904284635267083))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 131956025983066) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 1130500274902138922) (lf 7449747535) (lf 7449747535)) (node (lf 17249018097) (lf 8191291221909447508030) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 9150548940839411433544) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691900403601495359512) (lf 828744803935240200) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227941)) (node (node (lf 828746454143238280) (lf 8043645201829859950636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12886466742) (lf 123153758896224) (lf 12886466742) (lf 12886466742)) (node (lf 129757741858980) (lf 828744804740546580) (lf 129757741858980) (lf 129757741858980)) (lf 3342681)) (node (node (lf 15101075617) (lf 12214845494) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 1130488178931875862) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192107217) (lf 828753601907441700) (lf 132507192107217) (lf 132507192107217)) (lf 1026919677798285323))) (node (node (node (lf 1122313) (lf 8855301930079440338968) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 136354877866086) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079633) (lf 1130525564072607792) (lf 16175079633) (lf 16175079633)) (lf 3318163)) (node (node (lf 10268876933) (lf 8855301932278463594524) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 1035937873914544200) (lf 30239992635415) (lf 30239992635415)) (node (lf 745501) (lf 891813890416492552) (lf 745501) (lf 745501)) (lf 3244337)) (node (node (lf 2214830107) (lf 94566456573996) (lf 2214830107) (lf 2214830107)) (node (lf 7121298999747529801888) (lf 1130480481410842632) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846502) (lf 828753600967917590) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391851)) (node (node (lf 15235080355) (lf 8412697182392592056374) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 1130493676758532122) (lf 5436416071) (lf 5436416071)) (node (lf 2056439) (lf 936849888703545382) (lf 2056439) (lf 2056439)) (lf 868363))) (node (node (node (lf 80999653353768227677749252) (lf 963853891597418520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 8265105220901695832128) (lf 3154468903) (lf 3154468903)) (node (lf 1720516) (lf 1130512371275055172) (lf 1720516) (lf 1720516)) (lf 3260685)) (node (node (lf 14429659287) (lf 8486484144393913319452) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 1008923972731666518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373654) (lf 999873890375893000) (lf 123160269373654) (lf 123160269373654)) (lf 3375425)) (node (node (lf 846764701413228692) (lf 7896107282434980642868) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 1130525561388253192) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 12148056197) (lf 1116992771602710582) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 1130500274231050272) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800679) (lf 8781541985277836836906) (lf 8523800679) (lf 8523800679)) (lf 85772107743256))))) (node (node (node (node (node (lf 548869) (lf 8412417942723020161048) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 125357211287616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 1130514567882424352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986667575) (lf 936845485422542896) (lf 7986667575) (lf 7986667575))) (node (node (lf 94568470126724) (lf 981868290106933272) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449600047) (lf 8265123235300205346880) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1130517868967493702) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 963870386017198226) (lf 8486511165991677591580) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639129) (lf 1117010363788755030) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 828744804203675660) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 1319063) (lf 8412679166894570913844) (lf 1319063) (lf 1319063)) (node (lf 8338874188302428700867) (lf 1130491476795719692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974509) (lf 7010528444612839030810) (lf 1974509) (lf 1974509)) (lf 3359103))) (node (node (node (lf 1597603) (lf 7379508360984463310872) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 123159664394326) (lf 12416589989) (lf 12416589989)) (node (lf 15906513093) (lf 1130496976098770982) (lf 15906513093) (lf 15906513093)) (node (lf 2105595) (lf 122058139484248) (lf 2105595) (lf 2105595))) (node (node (lf 5436088337) (lf 7895981168451274506268) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1035933474525855808) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 5534689829625983565832) (lf 53332287348809) (lf 53332287348809)) (lf 3244315)) (node (node (lf 88520954929301) (lf 9150404810258172526636) (lf 88520954929301) (lf 88520954929301)) (node (lf 864795044384964764) (lf 119855224012890) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504023779) (lf 855785093665898508) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 53330676293657) (lf 1116991672091082804) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613957) (lf 1130493676355878932) (lf 1613957) (lf 1613957)) (node (lf 110621361578709332299202606) (lf 855785095008075808) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1026906483658555403))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (node (lf 1409195) (lf 15033253984) (lf 1409195) (lf 1409195)) (node (lf 7449731143) (lf 1130514568553513002) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 891820484265033796) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004497941) (lf 126454307012636) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 8412724213885960978504) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586635) (lf 7674566185375712411656) (lf 6107586635) (lf 6107586635)) (lf 3309863)) (node (node (lf 1270030489893355530) (lf 8043744281021662281772) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 175926223028256) (lf 9150621013826612281444) (lf 175926223028256) (lf 175926223028256)) (node (lf 7449927751) (lf 828753600833699860) (lf 7449927751) (lf 7449927751)) (lf 3318163)) (node (node (lf 1008911880453062808) (lf 8265042165009354391606) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 117661167575234) (lf 1130500273559961622) (lf 117661167575234) (lf 117661167575234)) (node (lf 141303419117745) (lf 855785095276511268) (lf 141303419117745) (lf 141303419117745)) (lf 1008906378532012043))) (node (node (node (lf 9740205138888510980100) (lf 8412616101106624823320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 138002669437008) (lf 5839151171) (lf 5839151171)) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 8412616103305648078876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578646) (lf 8265123247394833252438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 7305766411889671651336) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 1946329101) (lf 105565196386356) (lf 1946329101) (lf 1946329101)) (node (lf 9445602263833815416992) (lf 1130493675550572552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584145509) (lf 909828289865531414) (lf 7584145509) (lf 7584145509)) (lf 3309935)) (node (node (lf 29140078338083) (lf 8412724203990356328502) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 1130507970409906202) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056403) (lf 8781505954281794551846) (lf 2056403) (lf 2056403)) (lf 1080969471201902599)))) (node (node (node (node (lf 155659) (lf 702645113209454616) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130534359092019232) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 936853188446388286) (lf 16577781975) (lf 16577781975))) (node (node (lf 385035) (lf 8855446045267516456984) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 8855419045659984740416) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 138002265997386) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 48929945346069) (lf 1008892086894460956) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 9150593986731289870426) (lf 12416622745) (lf 12416622745)) (node (lf 123710025113761) (lf 7010456379322219577356) (lf 123710025113761) (lf 123710025113761)) (lf 3260741)) (node (node (lf 1564827) (lf 8855419039062914973748) (lf 1564827) (lf 1564827)) (node (lf 1459221259681832964) (lf 1130500272888872972) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1941677) (lf 855785094605422618) (lf 1941677) (lf 1941677)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 8486313005409049673752) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 131955757547606) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362766885004) (lf 1130511269750145062) (lf 114362766885004) (lf 114362766885004)) (node (lf 2105533) (lf 882809986475393086) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 8412526031313100505116) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1080969472141819968) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 7305577260705321746440) (lf 48934106505241) (lf 48934106505241)) (lf 3440925)) (node (node (lf 101715094462601) (lf 123156845821996) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956079) (lf 8486529217773582450784) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007331) (lf 7453340366678639755276) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 10625756967207516176400) (lf 119858981978166) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 47833655337027) (lf 1130507970007253012) (lf 47833655337027) (lf 47833655337027)) (node (lf 16108085478) (lf 1071957877122252832) (lf 16108085478) (lf 16108085478)) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 126459138850916) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 1130534359763107882) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195139) (lf 8781650087062056714310) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657363) (lf 10470015004) (lf 86321931657363) (lf 86321931657363)) (node (lf 846777897163571364) (lf 1008916276150272072) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12765570287405265141786) (lf 738665111585325064) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 10537361555) (lf 8412697176895033917484) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389105) (lf 1117019159479009382) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 828747003898052630) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 2886000675) (lf 8043744286519220420662) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 1130512368188047382) (lf 126458200121538) (lf 126458200121538)) (node (lf 9445818464107209818288) (lf 1071957877390688292) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 13422362635))) (node (node (node (lf 13490135177) (lf 8043744270026546003992) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 8043681241621995257920) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 1130511271360757822) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 10256632912558071889926) (lf 900805695837372444) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 8855419057754612645974) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 8781505937789120135176) (lf 69825364418639) (lf 69825364418639)) (lf 3408183)) (node (node (lf 86322065875085) (lf 125356405981236) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 138001058430984) (lf 5033746499) (lf 5033746499)) (node (lf 7584145481) (lf 855766398478565398) (lf 7584145481) (lf 7584145481)) (lf 3424627)) (node (node (lf 10773348923200854310916) (lf 8486529194683838267446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 1130517866014703642) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 828759099868315690) (lf 1728691) (lf 1728691)) (lf 1026940568519524359)))) (node (node (node (node (lf 548883) (lf 7379472332187444281368) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 123158724870216) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 138001058660388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 206716307161176) (lf 936856486981271620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 8855464059666025971736) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 8486511185782886891584) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215052822) (lf 1130525566220091472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211543)) (node (node (lf 18143619751945) (lf 1026906485403975708) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 8855464095949909688410) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 828753600296828940) (lf 140752589668512) (lf 140752589668512)) (lf 3227975)) (node (node (lf 1827007) (lf 8486511179185817124916) (lf 1827007) (lf 1827007)) (node (lf 15369543875) (lf 1130512367516958732) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 8191210137324945391642) (lf 62129856929871) (lf 62129856929871)) (lf 819738698689216523))) (node (node (node (lf 2483134469) (lf 8043600154838469885976) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 125358956118106) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 137999850078246) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 8781541996272953114686) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 8412535038512355262492) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8412679177889687191624) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 5903633718300100444168) (lf 66526963769369) (lf 66526963769369)) (lf 3244321)) (node (node (lf 6789122479188201341064) (lf 136350985551916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732696719620923899950) (lf 8855473106447699329120) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6778560549) (lf 8191264172823892541452) (lf 6778560549) (lf 6778560549)) (lf 3178841)) (node (node (lf 15100813469) (lf 12214681654) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 1130517865612050452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210993) (lf 855771896036704288) (lf 7584210993) (lf 7584210993)) (lf 900818886352863243))) (node (node (node (lf 188423) (lf 8412580072309605793816) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 15301853284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 1130512369932877872) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260675)) (node (node (lf 86321931657349) (lf 8412580074508629049372) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163456660) (lf 1026930674659786824) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1126021967331803290) (lf 792708307113869320) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457325)) (node (node (lf 1286173) (lf 9150593961442522431532) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 1117024657037197418) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 6493992586751244533782) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 15235063971) (lf 9150548930943806783542) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 1130525562327777302) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059)) (lf 15435874311))) (node (node (node (lf 352267) (lf 963853890255241240) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9150485886046581620800) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 138001460691006) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 963856090620674076) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 8486511197877514797142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 7674737322161552801800) (lf 123710025195735) (lf 123710025195735)) (lf 3277119)) (node (node (lf 103914654638229) (lf 8412580087702768582708) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 8121000009) (lf 936831191771381782) (lf 8121000009) (lf 8121000009)) (lf 3408249)) (node (node (lf 12148121765) (lf 8855473083357955145782) (lf 12148121765) (lf 12148121765)) (node (lf 5436416009) (lf 1130493677161185312) (lf 5436416009) (lf 5436416009)) (node (lf 8121147495) (lf 999900283755282474) (lf 8121147495) (lf 8121147495)) (lf 1026943867054456843)))) (node (node (node (node (lf 1335429) (lf 8486276976612030644248) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 131954818023496) (lf 11208532105) (lf 11208532105)) (node (lf 14631395522) (lf 1130514568150859812) (lf 14631395522) (lf 14631395522)) (node (lf 140754200477880) (lf 1071965575314260038) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214731785) (lf 1035911485635477528) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 1008911878103760960) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951382) (lf 1130534363252768862) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326231)) (node (node (lf 10330573015638421454868) (lf 9150395803058917769260) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953559197) (lf 8855473103149164445786) (lf 12953559197) (lf 12953559197)) (node (lf 7181475939) (lf 8191120057635816423436) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 53328528777241) (lf 8855464075059188760628) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 1130534357749841932) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574799) (lf 828753601639006240) (lf 69826572574799) (lf 69826572574799)) (lf 1080947480969019403))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 136354072559706) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 138001058709546) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 8781587032269226901566) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 963880279876485192) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900407449987383320) (lf 675614716802023432) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3162407)) (node (node (lf 828750302635278472) (lf 9150449846254446313516) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 675621313871790100) (lf 125909249589412) (lf 125909249589412)) (lf 3490139)) (node (node (lf 106113677893785) (lf 7379562420672666271798) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768159698950) (lf 1130491477466808342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141303419363537) (lf 828755800930730020) (lf 141303419363537) (lf 141303419363537)) (lf 98963160465419))) (node (node (node (lf 40133852209157) (lf 864774699795087384) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 15436071014) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 1130534360165761072) (lf 132506252353737) (lf 132506252353737)) (lf 3326211)) (node (node (lf 12147957909) (lf 9150449837458353291292) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 1117002666804592712) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 936849886690279432) (lf 794653) (lf 794653)) (lf 3260721)) (node (node (lf 15944730714125) (lf 9150666019036560490540) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 1130484879457419272) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071983720075411622) (lf 7305658333195195957270) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457387)) (node (node (lf 12013887651) (lf 8486484158687564480566) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1130494776270176282) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 101166210547750) (lf 2023651) (lf 2023651)) (lf 16107044875))) (node (node (node (lf 9887580933094851559428) (lf 8265123213309972791320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 8412679173491640680512) (lf 4228243499) (lf 4228243499)) (node (lf 1720468) (lf 1130517868833275972) (lf 1720468) (lf 1720468)) (lf 3293453)) (node (node (lf 118209782161559) (lf 8855419025868775440412) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 8855464093750886432854) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 5682272791614206427148) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 846764701413228684) (lf 8265042163909842763828) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 1130534357481406472) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 828753601236353050) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321)) (node (node (lf 15369412773) (lf 109964048269376) (lf 15369412773) (lf 15369412773)) (node (lf 114912455614601) (lf 138001058627616) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800663) (lf 855785096081817648) (lf 8523800663) (lf 8523800663)) (lf 7379400274593406222360))))))
set_option maxRecDepth 524288 in
private def p30744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256e140807712b61b64326868112bb2f246358057089202524adc281052a16e45e48c6700ae25442118c6492b306240c78193032e30f45f08bc5189a2fec13d807500ae112405280950d02193436c8c3f04f60bac19e833f0b6e0a62354c7650d51254614080770c4a110c2be8951047e1b2c3288683012a02945ed84cd181900360c78027003e18ac3148f2b04d6229c31386250422084c19e833f010e065c0c9818902ae107c1b382250b9600344ac8bc717822ef45e88bd7049e15f4266895092b3015c76d857d1e0625744ad859b12b13c0e2be84430c4a3c0c1278bdd184613342db8b229e072ff45f18b6d18ba044404f8f10801b00345e24c1b98362d9c1ec8c1c9db70a0403b8c59183e301c648824f014a112477a400d97f630f45f08c4d188e029413d807501661124266800c914f18ac31488a71db63c0c794826b1e5707641254f299e063c8c6364f27839a01dc21484231906324c01f836d00353c962a283be9e470d3c78dc2eb06793c0e61d8f2318be3c944538f1b04be313c13e807700b2065c64f8ee5012a1a1432a86c31dee0b647814f259e46317c0c48c0f013e2dfc0c98f251e073c0c19e4f258bd2177411682f89e473b6c6128c3b0396229c126818f17ea01d47928f23014a06246074f259dca065c64f4f2384ee016404a8ef50d0a0cfc32a833d0d860b641034edb9e36229c126826104c6313c62f807704ea065c0c98189193e2f646078ee500ae029404a86850caa1b0c76d8c3b1dea3bdc790c33f05b20cf276dcf1b114e0984627807704c6317c13a8197193e3b940c98bd900ae062460780a5012a1a0432686d9049a0a4419f8edb06793c7e3c086be9e372e7c4538f190312303c04c80730c5618a478d8c4f04e2065c0c9818f193e2f645fa815b1e42044478f4f2180ae3b94227809504fa086c61d4f1f84522dfa78ec7830d493c6e5cf88a71e320624607809900e60934312825d049630940138037031e2fd40ad807d0cee193435181970326107c64f8bd9192602cc26681489e3318ac3148f1784de3c561398f1383a6092a391c7810e25196621c805b012a1a04342864d0caa1c9438b845109ca0eda006c1490d4a1aa432886590d061c8c04a800d0829229e4538c6c9e2302cc02b80770c4a113c04a823b14ca051c51d86a309ce1934787c6b30355113e0598057089d229e1238c4f0312303c4538c5f069e0cf416c82ed05d62f6461d8057039e09f4113822d040e30945bf86bf0062027c0888f0d8c9a19ac03148a7848e313c453824f184a09445cf804b181e08ac5bf8f0d02ae021a786c055014a09d403b81970326063c64f8bd917ea3b940888f0b81660254227c6810d061a1432686510caa1acc35286990356052427280f08767029402c81a90d661adc35c864d0caa196434086bf0cde1b7c04a820900d2018c14c85450766113c0198c8b193239e46414f09840e3c1e34d87650d893c1607780631dd71a543c0866a929b1ad43c1868c914f229c31285e70bba065c0c9818f193e2f647758c931d3e322c252848f128d229e45386250bce17740cb8193031e327c5ec8bf5099a324c74f894d19153c0e1a78c6c929b1294247894c9e0332642118b9e914f18ac31386250bce17740cb8193031e062464f8bf5181e13b427384cd1dd2324c74f84a5114e25240bf84230a313bfe74f84a49dfb1e2c3aec7850eb93bee3638ef9812a19743444ef7839e081a77ac2911de70254778c6d91ddf1e043404eed8c4a02a414886d90c9a1a0404a843708723b8a775cbf50c4a13344964ee982ae05640ad8bbb173e3b9e02480869dcb189422284411dc7322c74f8c929dc30c2430e4edf874a14ea76ec3a108f93b6e1758c6c8de716c42e546678cce1bca76cc1db03ba17c2766cecd0f0d3b5e07f82f89dab17d431d4ed38c2e0afc768c7770dcb1e143724ecf88d63b12766c6690eea185a765c603076a1242764c2af05a13b1e235847e9d8b0e6c23e4ec381860afa760c63d0c353afe2fa86169d7b075c0144eb788d23ada75dc6010c753ae60d383469d6f038c23f4eb58dfa1bb63c486ec9d67036c0be4eb188d21b9e06d847e8cc71b9c1a386630e013abe3c387890dc53ab615482be8edf03ac17346a18ede176a332c6650d413aae0e1851a9d53198c37882e68e5f1e243974ea78d5e3a963bd86e69d4718fc30d4ea18c020cb41724e9f86fa107a74ec30d06360b3a74dc0b501cd3a5e74b8cfb07ba33e274cc63f0c453a5e1f983e119ed3a5614a8e938d7e1e0436c4e91863a18ca747c3c90c1e0f1a746c13100e13a2e38c8e898eca1a6a0ebc1d503ae17c224ec60f07921272743c60b09f939fe73f84529d0b19043114e838c12188222ac43708a93a060c58e7c9cff1c4c3c08724945b177424f8a2c8947128c2f0849c8a231444319450d8a1a18ca73ecb77099a2df273dc49f093a183c73cc3fb1cef0dd41e44e7587fe0f22739c40100e139c61ff83c69cdf0ffc2304e6d864a18ca735c5e71cd30c7c3194e6783b209123a9c7850ea539962c786329cc718e4730c7751cbf1e243c34e5d8bf212c430b4e5b8c7e0c2c30f4e598bf6185a72bc46d08de00a272ac6170baa0af22ccc5970b320252729ce53095212b45384e5394da12cc53e49c59ca6271425989d09ca712a425689c695072a0c54e84a714ed) (ReplayFast.packedGroup 6 0x4347be8fb301953f061238be09f7f061c5ed4fbb8c56189c7dd4fbd830a0d8a7ddc18506c13ee6116822b17c6093c5ee4fb7814e0252065c6251daa2ebc065815702aa00740434ed58c4a3b527dac625005a00bc5c98baf1dab02dc0b781548f0f1e243c38ed49f671a343c1866c9f632f842be8bec9cfb39f45b14f8d8ba616b214dc29b051218ac3138fb11f1a0cf27d8c29b1eca17a42ee8faf83260be27d6c5e50bba3eae2b085b09f4b09d413b8c269ecb0a2401f862b0c4e3d947c6c18906cd3d9619e82150b610a6e12382890c4e18a47b2803f0312064c0c781970b6216b479785b30ba6112c7c68225042a155c554833d067e0a6c36e87730cde3eac5e28b61177e2f5c13a80551f4a3bca7d5caa900ae3e9c5fd8c0d180a09d42228ef29f4f015c7d482751de63e946448fa716f93ea602b8b6b188a3e9e08883e500d13e96222844116ea3e8c6424f8d8c4a17942ee8bc3184e2fe461c856100ae09d40528e9f1de611046194ba3888a11047c64b819f4a2e8c5c0815917092e8e0b0815b17453e965d28bdb02be2e1a7b2cf831ec93e5e0528b869ecb3e9c7cb8189040a091c2f285dd1f4a026c05480a50b622e1c6048f650ac12e9e5d3810b17813e9e7cb8189048e2aa47d2c277040a01642f285dd032e16c42d685b3031e158479783ad1f4a3bcc7cf844118993e9613b80590b6216b42a285b31d2a3d227cbc289007d3dfe7cb8f7f17193e8e3128e9f1eea2f3c0168fa18222018a7cfc625188e3a7c6224f9d9eea3e6e016807e9f331dcc3614f9784aa09446094f958d6e3e4e3b9866e9f2318945bb8e9f16e93df602c8f7c9f0b01d47c24f8f8c4a110c2238f8d98663a7c6184f8180ae025479b80f69ef702cc7c2403f801a229c31285e50bba00fc7bd8f8118663a7c2b28c310c52189c2e585b70a8e296a7c5c6251f13092c013841e9f0f01cc12a80809f0b063c5ef4f758c4a3a7c7ba4aa9814a02845b24aa7954e2aa42cd8aac9f070c4c183833c9ef73dec7c0c8a7007e003431486270bca17742e5855d0b6e152452d4f7f849e2e22746c0431d193df601780629ef7229c006803f03263dec613857d0c52189c2e585b714c13dee5e18057088601e413d8247049a06245fc82eb814a0baa7bccc330a9a32127bbc7830cf13bce77982949eeb321c2118b969ee718945ef8bed0a9a3a7c5f54f71814a062c5fc4f6f8a8e30c27b6ce7908f919a633487870c753dae1c4847c9ed3012c0434f6780ee01640e78f49047e1b043c186ca9ecb01041ff80709e6b3cd43614f6382b6025403f8f618d021e0433b4f5f8082021a7aeca5f0b2a2962096c62b1eba01c4096812902f93d763158f5b8082010c0c046618886111c642465d8e3a0254330868a8c9b1afc363864d0cba19ac38d86c89eb31a1404a4655812a1a04342864d0caa19ac38b86c98d92019a7abc09507721a147aac7730e2d3d4e02c805b18613d3e0e4824a9e93073c104403f832600fa044c57d099a106201fcbc71e9e02247a488a71db6003461482850bca17740cb818f031231745f18bfd0166029c04f8c5b16da1944115855d0a9200fa328c62b0c4e17a42ee82f906ce0cf201fc059182a072c10486c10d8e194432e864f0e363d4c1b4801b007e10a462a4f538c4a107c73a8c5918ae3d461b7848f077d3d3e4538edb001a30a41428059031e2f8c03a80950d0a19543618549041207240e7824b18793d362a683b89e93229c76d800d18520a1402c8f19171e091c61e8f49039e0a1402c86850caa1b0c7a5c54904113d260398189012a02645fe4edb8c4a110c2238c591d3e315a4acc57d06de133420d40938afa0dbc20b400d914e256400681890c56189c0498367067a0bbc0cb8c51050201dc5c88251013631ac5e4844900ae0bae04a86810c9a1b642db829481270a0403b8f19048e08741758225067a0cfc0cb819301263b6c0058b8717062e244ad8b5c9db72ff460a8b6d12b62f1a005c07704a2026c00540938c4a024c2218449088e3b6c7a3ce9f191125660068f19048e25644534f458d3203ba7a1c449031631327a0c0b3031e2f8279fcbeb1d3e2fb279ec063000603ba799cf3301293cee2be8c6492bb19e43c186da801b003410e800d1e56229c3158627032e064c0c7818906ce0cf416c821f179225746284aaf9e6e02524aecf2f12b92aae3b9869895532abc55585a115513ce631486270b953cde34c8f358ee61a124aecb6f00ae09ec0508bff17ca257408880b30d0e3a240774f338d120a5c32e86e08d93001c1dc400b84f618941488ef50db2002c02b805b0c9a2f145e786c91d3e08fc798c57d17a13cbe03a807717c13cb61cb853a9e233c4460b4f2982ea3b9a788c24f187d3c2e3c08694801b18ac3148f2b04d6229c0cb8193031e06244ac80770502003460a8bc117ba2fdc61180a508923bbc7818111182e08945b34eef82ae05640438049174d00364538f2b12b20a0403b81890326065c0068bfd178e3174224895b1dde2db2781c0571e153bbe1128c5092b7015c018809f02222546031808b812a3bbc335400d914e3cac0068959039a0a0403b8189031e064c0cb862b0c5209ac31285e50bba093c045895105d60cf410c833f0522156c36c8e9f0c9a1b2411f857d17a2015c76d495192b6022e04580a5015225446048423180d)) (q (ReplayFast.packedGroup 6 0x23c0c6818f0bd2177410282fd030a06442f286270c6a13b42738c0f0b6216b42e18561181214641fb89d10786271a803c08f031a063c2f485dd040a0bf48024fff811e06340c785e90bba081417e8185032201543128fb5180231e404f811100c619ac33786710f021dcc3b286950d6e400407780f513ca02ac2758ffea00b18944d75003980e3a7c60250018d721a6c02a8625022203bc07a80ab09ca3ffe0aa815703553ff65fd825d17ed3fd602a8625022203bc0d480ab1fe9023e0478185031e063402a862b0c4e2efc5e5809f05063ff41b18ff106821f347dec18d030a2efc0c78bcb068206445eb8ff7012a1a043c086d9053216cc7de8a109ffb06340c88bd71fee063c5e58283030a2efc04f80550c4a3fec04a86810f0219dc7fe8b83005a3ffc5ea8ba1016e05540ab807e9fff06347fe8b83005a06445eb8ff7031e2f2c1418185177e027c02a8ffb12a13c3678686809ffb06340c88bd71fee063c5e58283030a2efc04f80551ff6025434087810cd63b545d0802f022e018a7fdc07700e62f147fcc25f17053fde3128441088a2f4474f8bce811f06140c780550c4a0b7c7da8c01013e0444031866b0cda1e043c186810d2a19e47f9808f04ee09f46298c41048e097c125824d1726008c03e8ff582ae05527f9c18f030a3004088809f032231e402a86251fe62ebc05680f1091e31c474f8c7300f2110404a4ff3831e0614600809f032231e402a86251daa02dc5c9815500e6055c04a8441087611147ce8c729fe3314c16f8bc69fdf02cc03b82df1fdb051c7ea8aab0d4d3fae4f58a0a8d9f1a2411e87470d9d3fa660a8f1318790bb617689fa84bb074c12e4fe7883e3162386c7730e193f960e9826e9fc71a2c1de871d8df61c7212fc25f048d3d867b080949fc3027c0c28bf89fbf02bc0568bdf031a2f0a7eecfc906953f360ab815b1f962e4212ec25d04912f560868fcc96f72f545bd4fdb8bca17747dc4fd980aa025c03e80651faf3e4c33d4fd5816603ba025c62b0c4a0074027804b02aa06140c14fd38d1219fc04a843b088211147ce8c069fa310a464b4fcf80aa027c0d480ef15561ada7e6c117177d3f2e1318f689f931de43804fc787b22fa27dfc6cf00361d1c32d4fbd831a06442d68bd70c6a2f62605c7650d0d2f565ea8bbf023a2d825eac11502262d925bdcbd5181604445bd4fb38c56189c095812706c13a562e185ac93f70d3c19e47798ef61de24f0cbe7031a2f2a175c7350e9e1e42146c10b057d032e31280cb051a3a544f0818d13f6314c5e58057030a3004052819118f20bac620824b1e56009c616841f04ee31cc03c84411de616cc2d68f678b6e31ea175c0a500ee09d41758c7b0b5a16c42d985451de63d9c2228c2d0aae31c2175c44905d53d9620f8c7285d709d403b82ea9da308746304a51849631024fdc18d0c56189c768862b0bd21774314893513d60bf417b8f2b14a127ae7d98a6493c33a545f3828d019618ac31389eb17be3d941af8363060627824f5cf2b0c5618a449a826b043a2f924f0c625030e062c0de8bbd17e60b7c4fd89e109ce27aa7ddc0591dee081c7a78be09ecb3a547dd8f651f7d3eee5ef8be70bd217745de82fd05be26da7b2c28d17c63a545f38e9d8682282a74ac28d019600fc0c78be31d3a2f7c02c82771eca0cf42d882d9031215142d68bdb041a16cc0528e949ecb0a34065818f17c63a7401f833f17be09dc02c86250312065c5ed8fad17e6029474f8bed00f2110477a4e9d853618ac3148f2b1eca294610e826a851b032c2f485dd14ca24d414f829d14c2282c1468e9d031a294417b8fcc94a329842f285dd0c520884113853d14a2159c52c8fb98b5a157274eca650bca18a45f3832d136e2f9411383090a7a298c2b98a50851b063c14640cb9f92032a146cbe503122f6c7c1822d03263f1c42540cb851a29942f485e50c52032c5f38be5044e2f7429e8a5103d625c474e830114163ece19689b6819729942f485dd031a032c17b89b71f763f2c50540cb831a0a2453285e90bca17743148221044e0bf429e89b714a2032c50583150546298c2b98a6081970934123818d065a0d145e58c41185a1bfc13e82dd0dca032a146ca650bd217942ee86291f923ee40c68fcf051a314c7d98a0b065a26dc17e8301043a25c460a853d03d629427d9c62b0c4e3ef2146c62b0c4e0a34768cfbd14151f6e76882bc851b3f3c0c68a650bd217743138629051e2984146832d136e0bf410a86f2851b0a34145824d048e06343ee87db179631047d9824f04a230b460c8b93039e08ac76a824316e22ebc3668fb5021a1dcc33780629f9f0634532862b0bd21774313835f05ee282c7e6c9b71f970cb46304fb997ca2f8c7e48fb917cd173e22e85ce9f7309e43ee87db14ca09341238be1049e3ee45ee8b63043a02845ef81cf04861b3436587730f061b0c36d8ef71e920cb42a2854905322fd42d985aa9f930934123818f17c22f947c1818903263ee44258bdb1f8f2ef40888b629f8b17fc275863a9f8731847d9c21d044230641278c528197063c1268247188201dc0c68bcb18c2032c127825318a608b45b88191030a31e4600895b0882111421d8f7d9eea31ca065cc61049a306415e822b044e2dc462980cb1726094462081d30491032e0508fb5031a2f2c76a8baf015a) (ReplayFast.packedGroup 6 0x25434283bb0ee6000c7a249519e562fec2ee86270bce0a1c13c8c4f187a16c42d685c30aae146462484a51e1a31121ddc7c5030a3cac5fd8111013e256a11dc7c5030a063c0c680550c4a0eec11d8bd502222ffc6008679174a09fc01680b7012a055434081570f0219dc03e82511fe508ee1dd804b0f8a063c02a823b00063ed4077827f155d08ee1dd804b0f8a0154312823b02aa02ac78243bb830a017404f8aa9012e0eec5fe423b830a017411d8fff031e08ec7d3805512a13e9e13f827518a508ee07687c5030a06440c7818d00aa177431385e704760eec4ad809504fe0a046008c7b0b6216b42e185570a3231d42528c711e1b141c2478a2692b701547864679970e3b545d243bb8286032c0c2809f014630245c384231f4e301a11dc1570286032c02a8097077608ec4a843bb812e03b402587c5031e015403e8fd90cf619e41e887730f061a6434180f5012a121c247827f050231c463d8557079903b6795804b0f8a06140c8818f00aa31e46068c4d013e01dc13f80ed012a1a0434287810ee61acc34c8ff5068231ac1108c5c81db3cac0c88c4d00ee1f140c28c0d0222189480d8c911d3e107c644802506ee10e422381551902325c64f815700660f6421185ad173a170c7ec825118b9012e3e28011030a06440c780550c4a0b640258c3918f23034795809f02223134635807704fe08746118031039a256c031866b0f021c4c325901b19223a7c20f8c89004e0da41bb8219003632042a280ed07b20eea80dc43f0886322464f90198aae16c280acc9f065715f4648404b8f8a00440c2818f00aa18940258fe1185a2fe40888091183e3e84613824704960934011802702aa107c0ab8c3300f20cac3c1867900fa2e2c12f8c29068209e477a432b8d061ad404a832b03513e860088c1f01221f140c28bf90222063c6168fe100aa01dc13f8950983f00b40178b8b1daa2ea25d1c05500660fc403240918c4a2e8a025c7c5030a1894795804b01221104224843b088a3b947cf85b10b5a155c6428c05190e107c7ba81110842170c012802d18fa315c0aa83f104a2055c7ec404b8f8a06140c78055183e1c4c3c0866b009600c480a8fa1180140560258031183e1c4c3c0866b1e561f140c28055202a2fec7d0c09f1f41405e1438c4ea02b307c38b87730d0a061402a805d00ee09fc80c8095013e2aa47f9c22117f93e9e2be8e95181d012e60f87170ee61a140c2818f00aa012c10e901518322fdc03b827f202d012e60f87170ee61a147958185031e30fc025807720323062025c18f0f8a3cac61f8c1f0e321d9434d87170ee61a1438987810cd619dc16c8143019606140c8818d00ba189c31481d10432086c0258c6500f215f480885ad0aae16cc2e9844b203230047f98c53013e08ec7d3501980aa09fc5ff9017813e0252809cf2b0c4e18a42d985cb0aae311462b8c0518e209fc0508f5186820a62025c7c50322063402e86250bca177431386290bce3a7c20f84a50ab600942d681550ba6012c0ab8423091e2e5c03980971f35012e31386290ba6012c0c2818d0c5618942f2841f08461084012826f0a760554101818301b22dec4204c1f85b21f1402a86251ea2404c60d81d1043a086463285451d3e107c631836907ca0ee260dc05500ba189460f8e9f083e30741b48377091e306c1db50159e5630fc10e8c12a0271f1402a818f05b23d447928f2b0c4a40546238f9f2026107a792c62518e63a7c20f8c71004e0da42478f250431405603b8f510f8a061402a862504fe256c6038e9f083e3014809c369091e0f941db500f891e28ca7a8cf2b0f8a050c0658185031e01e47a8857d18822fec1438c3f043a3fee4ad8c129ea30b643e280551ff6403c2a28f512022155c60e821d18c54046612821d18d9403e10c85b103a230927fdc0791e561f140c2818f201e16c403c8f2b00aa15147a8855718e230147fd8c44a01f31ec6078c4f1ff709fc4ad47c58022050c06581850322063c0c6805517862efc5e58bd71e56027c7fb8bc500ee09fc04a86810d0a1e043b9866b0e2e1f1416c8fd317a215f43648bd89fa701543128e9f083e2f3c013836906ee08645e685451f7b0f641dc47c5831a06445eb8ff7031e2f2c0088bc31e562f1413f8185177e027c02a8077012a1a1c3b286f70d0a1dcc38b86810f0219ac3648bd90c6a0cdc1a08bc904422f1a364c0550b62155c2a28bcf07ca1b22047c50708ad00460c28191031e063402a808f00222efc5e58bd7013e0a0c7fb87c51ff6025434287730d863d3e77b82071e9e2f123e2c18d031e00445e58283030a2efc04f808f0bd2177410282fd00aa18ac3138363178e0d043e28fbc8023061402e80111fa63ffe04f8aa917f93f4e04781850322063402a86251ffe0a0c4e88bd502222e946068ed5016e2e1c0aa807302ae403436387471fa5403677b820720173d3c5fd49d180aa3cf43a386c7040e00540028f048023023c0c2819100aa3ffc14189d1002230340888f3d0e8e1b1c77b820720133d3c6264f3d80aa19cc34e8f3c93a33ffc141808f030a015404f8097170e3b5412f8ba517f604340568ef71e0e03ba008cfff0506023c02a89d10eca1a1c3628207041a00442a280950b62401e2248ee493a33ffc047818d031e17a42ee820505fa401c80089d113793cd679a820c93a3))) (q (q (ReplayFast.packedGroup 6 0x315a1d9c02d000a0004015809f00aa09dc2278299012a08240ab85b30b3a16b41d940ed85c2065c088809f00aa06bc0d4815701da1a5434d87810eca19ac36c86870d8a018c0158001000a00b4019844f18ba141c226444f84ee0a4414c8095041209342d9859d010e16b45cf444d971e31542148c5a81db027c08881a9035e189c07682d9067a18ac0cd82e106ce065c008805512ce01d4059815b089e03c436e86e107621dcc3a38c5d173a19bc344827700c601a404a8033089a3f44640496797e614145f847eb8c4e03b416c833d0c56066c17083670222027c008805505b619ac33787810ee61a5435b86dd035e06a42278be304ee0a44126824f1f81113e0ab8197016605640ad80f1076231745ce8bb904ee0a441268ee68763189427284eb1f06221a170c0ed05b2065c088809f002201544fd8be518d602cc1708c1705b619ac3c0869501e2122c63442e180222f9403a8111013e015412e8fcd187e06a4227827d0d7202543b2843b0882111433e8f9d18c90b6e02a8aae84c3012c088809f0022015416d82610fd60b845f38c5301663f547e7869502ae056c3c08f3d172619ac0328fcb00623062170c2db04c2044404f828313a1098616d819b01d200440cc804b0222027c02a8bdf185a02cc7ea8f051f9e1a645c5815702b21dcc5d486f51dce0984613827f06650b6e0cd80e900220664271804b0222027c02a83b117be30b403a80b305c20b6c7828b8b1f36055c0ac8ba91dce09341308c2704fe259c7e58c110062073461b823d0d9a1b2c3b987830cde1a6435a806501e2129c0d7496780222f7c6168c2704fe09345d48c2b00ea015431586270c5230a41b1826b0596259c15f86eb0e0e1e4c5088ef51f1e18da130c24d00aa097c1308c29182209e4018829100c63ed67c986dc9f3700445ef8111013e01541dd4f0580222f7c088809f00aa056c1ddc0b300ea2f540a343b183360044088809f00aa18ac31382df17ce3184528807501660eec0ab817f1e0a06a41b186b70d72097c3b987651882194c33786990d0e09f40788095090e3e6c032801b07a20ec41b483c718e13e6e018822718310eee00882df17ce01d4528809f01d2015479e8f9b18ea3e94015802d006200cc5c98c1918de021c7e5824d084a3fc46398277086e3bd2025c111013e03a40088055067e012c16c833d07760b7c5f380751e0a3cf45288f9b18ea3e94016803100662e4c60c8c6f1f9610947f88c7304ee10dc04580689f4b00445f380b3033603a40cc8111013e0154312862700ca19ac3c0869501e2121c7d0c51b09f93e6e79e801117ce02cc03a819b01d20664088809f00aa189478680650cd61e043258695003603c41b48487083e13f463984ff1f353c3601680331e1a2e4a7cdc01117ce01d404f805500ca19ac33787810ee6192c35b801b03560db47d08c6e94a307240e78a509e7b0f447cd8c751e7a31bc1f78c769f370fd463b4f3d80222f9c05980750222027c02a8f3d01e21a543c086771f4210a47cd8b929f43056c2148b929e7b121c63b848d1e8a31c2782c01105b20cf416f8be70166044404f805502ae3cf40d586b70ee619bc34c8f0501e20f442438c77091a0fbc6388c6f1e8b0dd41e34f3d8c56066c008817f05b20cf416f8be7016603a40cc811100aa189427f84fd090e03c434a87810cd63c1463b850918ea0fbc786c42918dd3c160888eb3813e307e02a806897ab189435386a50ee61e0c34c86b501e206ac4a8c48709fe13f21ddc33f00960b6419e8111033600443158c2d065a2144759801117be066c31388cf02b606845c58a4d186e146c2148459185e0fbc511404b8222027c074801100aa012c0768bdf00ea3f5434a869b0f021d943358687077602544a88c11155f00c40314951813e0154031802b005a2e2c7e58087185209847d247c5805a25421ddc6250bd217942ee8f8f012230ec61c85b1032e0bf4616900513d610446198e9f0ac103b6088809f00221fac0768be30f8a2f7412e83bb17c11f16088809f002201540e589d11e7a0a143a38bf50d8e2aba076c7eb01da044404f80551faa1a543c0866b0f8a2e3c01680628fd7044404f827713a11f1602a81111faa1a6c3b286c50d2a1e04335809f0f8a27440318285000a00c43f58aaf8416256e2a285b092a3056c03e47eb989e097461247c58222027c1ddc27d13a108ee2d88c5e8097012c315819b002205fc076c055022203b47ea86950f0219ac34d87650d8a044404f805513a2018c13b827d050a00140188fe90416097c2a285b1189d03b6088809f0022274413b827d17c6097c5f0404b8022055c088805517be01d40598fec802318942f485dd031a063c0c8818500221f1402580ed05fa3f846168c3917f2307c7d08c27048e092c1268023004e055420f8157186601e411d8341200a30a4800825f0eca2e2c33e807c8477044460f8fe103523f3c35c8fdf0eca2ea433e8ed500fa2e2a076c7c5030a06440c7818d0c56189c3148f2b01da0eec11d8441089210ec2228ee51f3e16c42d68557180a31c46438c850b863dd4211842106c609bc62b845b18fa0d0412883f112750eee31285dd0c4e179c03b807300f22fec5c68c471f3e3a7c211848f094a146462485070fd508ee0768f2b00961f140c28191031e063402a823b18822fec04f811112a2) (ReplayFast.packedGroup 6 0x2f0c13e800b17ae3fdc0088bbd00ea0154312804b17a213342be8b270c6a2f2c0c48bbf013e025434187830d4a1c840aec41b002e05740a4404b80aa189474f841f179e0da41bb854d179a00cc1ec83b90e261e04384838a801700040ca8bc304c200445de8075032e2f2c141818b177e027c2f485dd05fa015431285e500160d044f583b1178e012c5ec85b10b5a15142e182090ac22f4c3638e9f0e8e2f4434484370129012e1308011177a01d4141809f00aa012c36387470d1219cc04a8411087a111c7d18bd080970a0c7a5400b800206545e1826100222ef403a819717960a0c0c58bbf013e0154312800b0412151416e85b1178e2f642a68bcf1d3e2f4422180950d021a0c3c087830cee1b2c0258bc50afa090a16ec26100222ef403a8bbf013e0154315862705120d8c505865117b2168c3f542618392073c1258bc4801701540008195032e2f2c0088bbd1786062c5df809f001601d4141862b0c4e1b1c35f87470f021a2436c82611fe20d8c14c8a0b0b6616642d68bd884c30654000818b177e027c0088bbd00ea2f0c0cb8bcb0506015436387470d12025436187730dea1b3433f86250bca17740258bc5039e0cd412185a517b216c42d685c30ac22f4c74f843717a1012e0088195177a01d40c58bbf013e091c12f824d0f8a2e0a005c2831e9e1b0c3b986f5066500062f485dd01d2012c13082dd00160ca417e8001069d06f631286c70d861d1c3b9869d0dea03dc19b84eb09da0ecc0de89da869f0b7c07483bf089a0d3a227c6250886111c801434f865200440cc8c6b18ba0d644d440018096098416e800b05be03a42f485dd06520bf400080550142113c1a783bf85be1b7c000434f80ea0a0c31289af137a259c4db403f8b6216b42a285b3069e0832000c283002216747dd86c70d7e1b0c3a387810ee61a2433986d90dea0cdc31a8bf50b5a16cc0008be301420a62000c5ad002201542e18bef014610ec1fb80950002019a005c011007e2f9c0258c0104c203a41a189d105ba316c630800b077e31ec2d886250bca17742b08e9f18e6133450143bf80222f9c03a8a5101d20154312828508921fac7f8854904121b1c3a386890e3602541df809718e62e4c266825f151a15f462047eb850a015405080950d021a143c087730db21b0c14c82090b66164c2a28aa6801700445f3807514a201540da83591fe2028413b865118f6112477a824d048e3104005824f17263da460c465184ee16c42d685450b6608241a7ce93053100fe02582dd04c200440c48bdb0ca200fc13b827d050a2ff45fd8c0f048e0a842d6403f80aa2ffc1a78bfd014200fc60785b10b5a15142d982990dba1dcc36182091e92402a1b9c24b17f500fe2c8803e85bb012c00887eb06860b745f3818917b50d0e0c5819718010b76074804b0fd6274419f82610ca2316c16e827704fa0a145578ff085bb294403a80550c4a0b7463a80a30876025434086830d0a1e043c187730cd61c8436182090a8a16c463d854d18e23a7c63984cd082a0da400382e387920f4403342dd98b60b8c16e8a51016601541b982090d8e1d1c38d83bf18e611041a143bf8c4a3a7c20f8c7106d2123c22283be86e715142d8854918f50d0e03a80550d12196c04a80a11e1a0d0c00d86ff06e20dcc3b6c7850eda176a62dca5100aa316c10386c70e8e1a747ea811518ed316e13b827d050a314c557cc41155e31ea328c2610096062419e82d90ca209dc13e828517fa2fec6078aaf848e0a7c2d6465180aa03a402e865093a331e40c48c0c8fd7098402580e9002217a42ee832905fa27ac227859d0dbe1faa4b3c62512ce083436387470d12025420885a51922327c74f8fac8fd70b7c1418055137a1fac3a386c7041a259e2a285a10b62327a3f5c0550d3a3f5408a8c9a8dbf0b7c14180e900aa01740c5865196f619447ea4695849a08f2328c69b0eca1b14806459d97e6062c5ed444f85be113680284e301d217742f389bd09da127c4d64261809603a400886250bd217742f38bdf17f206240c582fd185a30e413083b1099a30cc74f8c31094a123c4d6832d14650ec63129005065a2902130c04b17f2062c61c8091031230b40088bdf00ea01543128261187616b42d983b1184e092c1238027049a107c61984cd07660a8461480a104f23cca1d9c62514050ec60258bf9031630e4074801117be18942ee85e70762284450184cd09da30cc77f8a008763012c5fc8189185a09fc1308c3b0b5a16cc0c58c39012206d41d88c2906b230aa1d8c01117be01d402a80a11e660934128824f17163da4608426180962fe40c58c3901d2062461685e90bba0bf40088bdf0c4a179c31a89bd142229040dc84cd10a230cc0758e9f01db1294519404b8096098407683b107660b644fd8c2a87670ec4025826101da065c61c80911ef63e140088bdf0222027c02a8fd51f9e1a5434d815b0f021d945c586b30d0e097c0d78095184e141c1408c351d2a30ea1d8c261032e012c0768c391ef6044404f819b01d2015431386290ca200fc2d685d305c2018c5d1802d185e10a45c542e18cd619bc3c087730d2a1adc07883b1035d03b60cb8111013e015417087eb01da1adc35c87730eca19bc34c86c30d0e1b7c031811100aa000c07884870222027c02a806907a20ecc7f48c5d04fa3d242478545079a)) (q (ReplayFast.packedGroup 6 0x42d8855700223cac797805500163c6c19f804b04ea0a6404a404b80023c6c19f81931e56015402e8bc51e8204441708fa8801700040c9819b1e5618ac3138367067a0b640058275187d002e00880011e563cbc02a80950d021a143c087730cd61c5c34c86c902223f545f2400180220154005804b0326061c0ae85ad0b660d3c0008bdf17f230b461c809100ea027c04a86810f021b644f08f5118512786025818700022fe404f801117be01d41a78055001630e404880950d021e04392815d0b5a16cc2e18c350f8b141c1fb845680030d3c0ae85b10a8a012c0c3800b0022015400087c517e6303403a809f14a22a9c62e83410ca207240e789e0954f16b42d886250bca17742e18561192e3a7c21b8c9094a3025434287730d860cdc7a4900893c3092c62647c5869e05742d885450096061c00880550c4a1f145ed809f0fd6259c12580270392107c19b807917d9259e7978be1039e0cda3f5c6250882111479f47c5869e05742d885450b5a012c0c380550c4a01d43e283730fd20cdc220844520051fa605080a317fa170c60443738392073c1b947c580ea00041a7815d0b6215142d680550c4a17942ee809f0ac20eb474f87c5039200540e7824b1f3e110426680950d061e0c352814c8f8b16cc19b82090876110435f8c8d0f02170c36c8f5118b11b7e04a834105333bc414c4001869e05742d885450096061c0c9800b000201544f08c0114a231e403a809f066e19663128441088a31cc74f8c70869f05742d6804b03260d3c141827704fa31041718c52869f05742d6804b032630b413f8279184e30a4171c29f048d0576025819302ba0b6e16d8285050e30b216dcc3b050631ea0aec34f0096061c005801100aa057461d8bf5181e327c7728075012a1a043c0866b05c6313c12581d3184a0b6c08e8c9c85c700445fa807500aa3b9404a86830f061b2c3528625039e08f41268ee9028e052c00b8003099a324c74f841f19160ddc7b18c83173e0f642118659193105761a7800b0c4a057461c82e30886111c2d1cf4719210b8e1718c4d039e00445f9807500aa189404a86830d0a1e0c3b986cb0e2e090c2be8c911d3e107c644836906ee1534226cfbd19010b8e0088bf300ea0154312824b004e07240e9841f184632440188443066e02542a2854d0d0232243c082e282bb0d3c02581870326015431586250c4e11242d1836302ba1b7c03a80950d0a1dcc38b844d0f8a2fe46168c33185218d43f447c58f8a189c3158193030e0d8c31281c9039629441258fe90c6a2fec62387e98682133454947c58892015403a80950d0e1d943a286850ee61b0c34087810db2189c3158193030e0d8c19b82070a9a0b643f586350fd21f1460384cd07611fae2a2844918e631c46208c53099a092c1238027049a0f3c14a84870b3613d23f4c6350f8a0d0438d83b08f8b01d4224862515261fac38dc4cd18b11b7e313862b0096064c0c38363089200445ef8be717b62f8c5f086350682092c3f481c90fd50576313862b0096064c0c385a306c61124008807702ba2f7c5f38bdb17c6073c1a087ea8b4711241a7801100aa18942d180cb17be1b7c7978be11f6202542be8e9f083e1a147b98beb06d20ddc3b98be90e2e3ef236fc01100aa092c12f802703922e14039802d012a0cdc34085450a9a1e045f582e38cd60b8a2d1c449069e012c0c3819300aa01d404a86810d0a1a1c3c087730eca19ac38b86c30e8a057422685a317f230046038bfb1ffa18d4266824b05b613d4011900d0212121c16c81068b4711241a7805500ea025434287730e2e057422686870eca1d1434087810cd619dc02581930dbe18d42d184cd188e091c12f824d0f8a2e6236fc0751882091c12f824d0f8a2e4a2d1c34f0096061c27985050b46312a33fc55d0799168e008862b0c4a097c12e817f1206067c0ad82db1711166631a84cd0a0213ca262c6251882311c31a84cd1641113602a8625081e107c013836906ee092c6218c27098a3e7a0aec449069e015403a80950d0a1dcc36187170d061e0c39086a50d021e0433b804b030e064c31285e50bba057474f841f0aca0da422683770896108c2cc867f0b462e5c0ad8f9c8cff01d46178b8b0066056c03f45a380aa15347a4459980aa2fe46028c03098b15347de444d8c4a012c0c981870892015403a80950d061e0c352872102ba107c1b48e9f0d0a1dcc38b844d17f2302460283df1e991136005804b030e189c28c86250326112402a8075012a1a0c3c186a50e421a1c3b286f702ba3a7c34087810e4a19dc2268635066a297c52681a10a0e3e742a68c34889b31d4638850707be11420aec075089209842268c73099a15f40ae444d8c4a18d42628a4084c3189413043bf8afa28ea1a7c04b030e002c0088625013e028404b80a317b630346078bfd170e302412f842317f60986603857d099a28ea025c00b0002004402a8bbd17862f5c03a82611fee012c5e2824b004e0d3c5ec8285077e0cdc05080971ff22f1a1dfc5dd0bce15142a68bcf093e0f3a1a7c00100222ef40058bd700962f145e182471fee098403a80550b6216b42a282dd066e09dc14f8bc6866f3bec104404b8002002c5eb8ff7178609840088bbd00ea015413e804b17b216c42d6854504121b1c3a38689012a0b7605080a3178e170c5e9404b8002) (ReplayFast.packedGroup 6 0x2ff422d817f171e056c45e40ed80023cac0058c3d00222f8c31280ed18ae3a7c62c901918be0a462be834e847709fc00b8019029a104c12140ed802200047958f2f001630f413f8055012a1a143b987170c4a0f9407683b906d20dbc7f340ed8a8a151c11d4089891e18d4519400b802200047958f2f0c4e18a404485b10b5a15142ab85b30ba6112c07682790016061c0c5829105c20f9413a42e1802200047958f2f04f2015404a86830f061a945f58c89188a2f3c059814d1de613341288f7519090a4631386290ba6112c0008f2b0c560a446448c45088232147ba84230842116c128826f18fa0fc449542918c4e18a42e980011e5618ac222843f189a32441f2842308b62e741378290801703b413c8627011216b431480010ba616c42ab8545001600447958f2f0c562fec60283e504ea10fc603842308b609bc5c3829184a224aa13ac0550ca903b604480010b62155c2a2800b00223cac7978055068603b45fd8c01180a303413a819307ca11145df8095091e3f8a076c00b0686022400085b10aae15140088f2b1e5e01540c38189179602446388c7907ca123c222865d07790226005801100023cac7978055001a024404480ed00023cac00680910016004479780550c56189c170844f012a0a443428bfb06c61dcc5088a0b0e2e15f4364444f8886113a148c18b001600040068f2b012203b417080111e5e015404a86810f021b642cb8635189a31ac10e82911845165e00880011e563cbc006809100aa025434387650dee03b419a42e1802200047958f2f00aa303c627818b193e3b9404a86810f021b648088291849e0a42076c0011e560034048800b00223cbc02a862501da2fd4607818703162f6464f80b31dca025434186850f061dcc3528717029a13346498e9f083e322c1b48377091e0edc1ec8c8281db0154008800100160034795809105c23cbc312859701da15f422780950d0a1dcc38b86c90dba2f6c2ce8bed030e3a7c20f8bbd17d60da41bb848f1f8e0eda364c44f00aa189431a85a1089a062c6038e9f083e30141b4837707720f64601444d80aa18946488e9f083e32241b483770899113e312844f08921b2236ec6251482002c00880011e563cbc02a80950d061a1434387830ee61d9435287170dee0ce416c88a5030e1b74455c0b309ba051a452cf2b0c5618a45ff821d17ee09ac12789388dbb00047e98bd081db3cbc31285dd0bce2fec5f08f43030e062c04a8bc5189a1a0c34386350f061d9435287450b3e311c7cf8e9f091e03b22cfc635016613340a484df09e5165e7978625019627ac16c859717f63d0c0c3818b178a31340598f810c6a123c59384cd1f3d165e3128a650c6a165c2cf86cb0f061a0c04a844f0d93111c0c585a28cc33a7c648459f8c4e18a4120828f0b9629822cbc625069f132451d42e19e563cbc044c34318022f9c63d8c4118f2061c32c8bcb012a02cc34187830e42022432c80950d0a1dcc38b862518e63c9474f82d918e2123c7c0423f80023cac62080111e5e01543128031039a006c11f83690afa3d92005c001001616b400682e1069e0d047b3434f801600042d6800d0c4e18ac0cd836305c20d3c795809100223cbc02a86250c52167c2cb815d1406282c1378ef51dda104464c84231925165e00880011e563cbc02a85968b3f00440008f2b1e5e015463d85979dea165c2cf8aac869f0a3c505828f0b5a00047958a110b2a313c127901085c3189c315819b0002002c2d6800d06c60b845068f2b06823f0c62042e180023cac00585ad001a0244313862b03360d8c0088629141a0d041708be700f6056c0bf826f11550b861a08c7b05c210f422184471ef90b8600880011e563cbc02a8ef28017189c314800b0b950a663308c8b087e324a14bcc79032a2f2a005c00b002200047958f2f00aa189c31485b10aae174c14b829904ea093c128834f0d92065c5ce82e1084619ac648878120361b6e3408094869f00041a781951846087463546c9852e0a6412886270c5200042e985b10aae0b8414b829904a209d431386290002174c2d885b3033600447958f2f00aa19ac33787810ee61a0436e809520263d4421f8b930ce7108c639434f82222f0410e8bc885c301540348ba307ca31f42148b96853300042d88557001616cc795805d189a065c0ca809118822f147a88fb51f510a5e31386290002174c2d88557001616cc0088f2b1e5e015431582e104de108c14b8c4d188a311c0cb843f01223bca14bc6270c5200042e9862b1e560b841378423001616cc13a8299032e0a5a14cc0010b62155c0088f2b1e5e01546448c91087e3bca14bc2750c4e18a400085d30c563cac170826f084616c42ab800b0b66066c0088f2f00aa18941b1829906823ccc14b8a0314161b7436d84110ee61e0c642866f0d960f9411e800500cd0b86000800b0b66066c795862b0c4e0a6c1b1809102ba0a6600085b10aae015463c8c71032a0f945e5829502221b8403487470ce505761a089288017066c0008f2b002218ac3138629001610ec2248441088a1fac7728f9f0b62155c2e98c85084610847ba845b02fe09bc63e815b04a20fc4452400b8b66189c31485cb002200047958f2f00aa002c048809500961a043c086d91ea23b42048cfa704f23102025c0951de61a043c086d91ea231041278c188017)))) (q (q (q (ReplayFast.packedGroup 6 0x14402487091729165e1bb841e89eb086c0004093802200047958f2f089a01540768713012a1a1c3b287450b2e2e440498c4f188e13d45fd89d10b321a043c0866b00160004795805502ae3f2c609803108521974621409381da00440008f2b1e5e113402a8713012a1a0c3c186cb171208f41268092971303b400880011e563cbc22680550e26025434087810cd600141f280668127024c0768597172229461f289e1802200047958f2f089a01540768713012a1a0c3c186a50d021e04335800b0436019c001802d0062051c5fb8eef17111c2602a8708812703b42cb8b91002200047958f2f089a015438980950d0a1dcc38b86830f061c840c3818b012627846408c9f19220db462d49e180aa2e8c31a8c8319262f641ec836d091e0eda049c18b030e03b42cb8b91002200047958f2f089a015438980950d061e0c352864f012600ac0288053009a0eec5d1863519262f64612836f0166073400d43bb97ae2ee45ce80b302be051a049c18b030e03b42cb8b91002200047958f2f089a015438980950d061e0c39086cb0d4a024c0e48243202a29445d1836f13c1024e0c5818701da165c5c883bb002200047958f2f089a015438980950d061e0c3528029015605340498ba3099a278631a8c92812703b42cb8b91002200047958f2f089a015438980950d061e0c3908c21012632421ddc0ed0b2e2e4400880011e563cbc22680550e26025434187830e421a941d685e50bce0da41c389e114a230841dd818703162f5c059814709ba05321ddc625077606541488c9087770044194862503320eec1488bd0877700440008f2b1e5e015404a86830f061c8421483bb180e316e2be84168777002c000805502220eea610c00b0002015464f818b032a303c5ec811108520eea528c3ad0c4a17742f384e314a2061c2528ba30c6a2f64649848f099a28925d1c5e709c617741d684a50c4a290451984cd091e2f425c8c0011e560044557c0cb1f622fd2528ca5108522abc0ad8261181d2abe5cc8b9f099a106e2be841a94a318ac0a584cd192618d4467842902fd27862f283ad0b2e179c1c3801100023cac797844d00aa03b438980950d0e1d943a28c4f17c2311c27a842913a1166648185991899240e00880011e562f8402a890293a300047958bfb00222f8402a862b171a05fc0ad88a5189a240e0ca8275178922963128635099a240a27ac18703162f14626848f0c6a133427a471384fe405a2cbc44d01da00440008f2b1e5e0154312841f0842108c2cb8c4f18860a1c384c6dd0129165e1b4844d01da00440008f2b1e5e015413f80950b2e1b746418be9172a18d401687091ec6061c601470989c60eb42ee85e7094a403c5e646dd8d021e0433580550db9165e00880011e563cbc226805504fe025434087810cd6165c0c58c810dbb00cc32ec3d900cd165e00880011e563cbc226805504fe025434087810e12165c601803307b20e2a2cbc27f089a00440008f2b1e5e01542cb819517e6320432e8b9c8b2f09fc194844d002200047958f2f00aa06642cb8bcd17062ef432ec0331ec5165e00880011e563cbc226805504fe025434087810cd6002c08883bb17d200cc1ec806487770eec0ad82211721113607683ad00220154223844508720a645fa8c9f1932108c0c58195173e303c5ec815b04eb04441dd40ed875a002c008805500ba18942f286290b5a170c0768445087e10e464b8bef191a062c0ca83e5083e30245e983770222101c29d8c7f086a0eec50c81570a6e3f2c61040ed81da002c2d685c30b6616c42a2801100023cac79780550c4a0f942cb8275089a19741de83b9091e0da41b7841f17a2061c603465d9e5e1c5c3b98685012a09fc2298c48889b01540008f2b00223cbc2d8854501da0f942cb800b0b5a170c2d9865d031631342268c968cbb09d402a80011e56004479785b10a8a03b41f28597001616b42e185b317f63024226c27f08ae025427f868b0e3a113213ac05500023cac0088f2f0b62151407683e50b2e16b42d986250cba09d422b84ff089a1c5c38c87730eca1a1434d809504fe2f84626819509fa2f1424381110d9302cc078444d80aa18941de83b9090e0dbc27e844c84eb0f94076800b0b5a170c2d88545002200047958f2f04e9197602a80011e56004479785b10a8a03b41f28597001616b42e185b3011e09d6624827f04e9165e31287290e5a1dcc37d87170d160ee404a836906de09fc20f8c4681db002c000801101da2f9c7918be481db002c2d685c30b6616c42a2805507ca03b41a78597180231d40c38bcb091e39fc1de46558f021c94229459780160004791818917fd0d3e1a189d081db0f9400585ad0b8616cc2d8854500aa189407684e3032e0a5c63a811101660d3c1dc87130e321e043b287250d36115c4a880f0869f001c7d240ed801600040768c791e4631aa076c3e5001616b42e185b30b62151402a859703260d3c05980ec8b2f189463a850708ae1ca43b9871707720da41b78f64869f066c0058001002206647918bc885c33e4c39440ed80aa0444170400b8002004402a800b17c603b462981890326065c0068bfd178e31742d89019022202cc2a28c5707ca1114170c48f01e23a2c1de40ed8002002c0088be30c56189c31480ed1db6317c2d690190ba6315c1f28445087e317462c818b0846) (ReplayFast.packedGroup 6 0x19bc059811117a91a6e34d827f050231c480c8c7a8d373cac6208c4520321c4a34ac4dd04820654049801100023cac79780550c4a025434187830d4a1b2c3378e9f20321a540a380150166090c7988bd88d2b0004795890317f519be5e780b3028d113e2278c0e8cc31dcc32945a79f3e110c62740698126002c00880011e563cbc02a85ad2032170c6028bcf188a321c1fb811109ea1b343b9806889eb055c602815902b62ecc5cb8fcb1dce1a5460e4335802200047958f2f0126002c6208f9f17f62f1462789d11f963fea120c093001600440008f2b1e5e0154076844d066a06641dd88a70502025434086850f021dcc3598699048213d45eb8709181913d612080011e56024c0768011066a06641dd88a70502002c2268f2f0c4a13342d38e9f180e13d45e845a7812600440008f2b1e5e30145e784f582223c0a120c01100023cac797800b0126113402a80ed066a06641dd88a70502025434187830d9618940ab84f50482322227ac157002200047958f2f0016024c226805501da0cd40cc83bb114e0a0404a86850ee61a6438b86830f061b2c31284cd09ea3a7c6038bd102b2056c5da8b991f963b9c1268bb089eb13340a28627180a2f3c6428b8902b63dd427284ed0896146452643bb8016000400881991e46024c80c8c6280d319bc03443358002002c049844d1e5603b40088f2f00aa18940c9823f04fe02541dd86810d061e043c187250d4a1b2c14b81470006005411e8243049a0cd46448c9f1d3e0caa19ac01100023cac7978055012a1a243a387670d0e1d9437b86810f0219ac049800b0bca18a4266834f0c6a0cd419f82a5043616cc033853d0b4e15ac52b444d8c4a11348038c8920361982226c5ad2032170c644843b190d0eee0ab80011e56024c0768193047e09fc0088f2f00aa189404a86810d061a1c3c087830eca1c9436586f7052e0eec6448c9f0483303474f815902b632445dc8b9d0afa3b9c1268240877708fc13f8625099a0d3c31a83350776301474f82608777189c0d0851714990d3e3128ee2852f024c00580010b5a40642d985c3191230143e28c86847f18946388c791d3e133463940ed9f3e13346264093802200047958f2f00aa03b4226809317ea2f844f082810129024e04980ed00023cac312823f14760a5c0cb8c4118f613d41a1c57d18e50a5e312834f047e28ec520829701da0eb400885e50bba066445385a10ab628e211fc2970126015411f83bb032e0d0c13a8bca87770d3c14b844d01da00440008f2b1e5e01540cc88a707760254140869b01662f121ddc23f069e1b7211fc34f052e11340768145047e065c34d83ba869f0a5c04980ed075a000479586250bba179c0cd818903160d3c6208c7b09ea2f2c252848f18e615f42668aec8d370004795801100aa18940cc88a705022fec5e28c4d091e13345c48c470d36107c3b2836906ee1c641db83d918851b7634287730d321a043c086b3052e002c000801100aa06647918bff0dba1c2608881a91e423f5236ec2970c4a2f5c2668bd1083e1b741bb8bcc852f024c22680ed002200047958f2f00aa03a40c98297188231ec14080950d061e0c39084f512b231ca27ac01100023cac797844d00aa024c0768c7b18820a0404a8625083e1b741bb8c6e877708fc0c9800b00023c8c22680111e563cbc02a80950d0a1dcc34c8bff17922e242478c6a847f055c049844d01da002c00880011e563cbc02a8c4118f63004140815902b602545d78b930d063f2c77387831832093432786cb047d024e22680ed001600440008f2b1e5e015438980950d061e0c35286cb13c213d40c3818b0126051c5288015015e02cc11e8ba1049a086c7948bc104a62e0a049c157002200047958f2f089a01540768713012a278427a818b030e024c34287730e2e1a0c3c186cb0d4a002c52887091702086c1dd8bbb049a08f45d881cd17812eee3128629010e00840268b95883e10b21ddc5e70bba0eb425283bb173e02245c14b818bce17741d684a500f6057c1dd8bbb01122e82384c00100223cac797800b089a03b43898055012a278427a81870316294438480930d0a1dcc38b86830f061b2c312862904362e046108bb1049a3b9c5ca859708612ec600880011e563cbc11e8241039a3094611857d18352e06016809317020f8c1ef8c94970300440008f2b1e5e113402a80ed0e26025434087810cd6019a528c5e70bba0eb42528c4f178a022462649e181da00443128b91083e1b741bb8be889eb278427a801100023cac797844d00aa03b438980950d061e0c36586a5028e005411e824d14a1278627a8093002200047958f2f089a01540768713012a1a043c0872518922fec1ef8903189a141c22844f5802200047958f2f089a01540768713012a1a0c3c186cb0d4a055c26e84f517021664384814d002a02bc11e8bb1049a197602680868b332fec0ac8baa89eb13740ab8093002200047958f2f089a01540768713012a1a0c3c186cb0d4a002c60984f5029a197400a8599047a093404389e107be2e6a609c157012600440008f2b1e5e113402a80ed0e26025434087810e4a19ac0058c4917f60f7c0ad8b8d1f96304c0188451033e0192610cbc517062f047738695839a1a525c4c055022203c232ec15b17f62fdc0e68253047916660008f2b01da1c4c22680111e5e)) (q (ReplayFast.packedGroup 6 0x2f1431a82df13f129461418c268cab025432a8680945b1c8c33549eb8a9630ea4f0c561147127461a08a0292b3094449643b387620eca481c341076522ae18382f4914b3b6c62f47e98c6a172c2db8b2a8f8b0b7c4d74767848e3102390c6350a9a2c8238dc6270c523e3238ac62516562c8c2d08b1e8e27174c2d547098c4a18d452046dd812a169434143bf8c4a32246268c9f1d3e0efc648469b8c4a290451a84eb14491a2e79a80948ce709f477b466f82b622922d3c7150b4b1e0c39045a38c4a10ec21b85a28b3f309c12f8b8a8b33097c21844f5812a3cdc078444d8b6629942cd841888371064532859b14c110667ae8a5a87770b7c1a7c57d136d0d0e1f58450866b0ca4315862718ae062c60283631d390cae22e85d285df072419b42dd85ba002c62242dd875a10fc0058c46852f09e41418c2884eb151c52c42619872327c2f285dd19121594120c54d14b108fe4538c7a829700b40404093992617942ee85651ef2297a046cb9904de0226128815c80d30bbc2b040118c4a107a005c5e50bba3cac7d540018022002c0508097014600045f18b8517de108c74a8b908003002c0518097014200043128069031602247ba808d012608fc0a58c91077e327a0a5c23f011a002c04b80a301123dd403481890c4a28ec520814b0c6a0d0a0a5c08d0c4a000400580a1014602240498069030e2f640a58a250916327211fc00100160284051808901260234034818b0312061c795862518822f146268c4f0c6a052c579848b1895052e034818b030e17742f3849e812716b480c8c570b86321a046c00b012e028c0448f7500d2062c0c48187014200042ee85e7047e090404686950126324431a849f191e122c5194093811201a40c580010016028404b80a3011a1a5479580ed031208fc0c382410bd217742f384cd0afa326c5168115109606e40dd8a0b148e27ac25482f70616298a046c5ad20320734643408980d2062c0c481870016028c04b80011e5618942ee85e7075a12940a5808d04c209d451d8a2514820a042be8635012602245eb4281993e123c5ec42758bce17741d684a50c4a31e45e58c7b18ea2e4c247842306862bb2130c5e70bba0eb4252862518822f146268c4f091e18d4579408d8296179c034818b0bba061c1d684a50312002c0518097014209041308089012613340468c5c81133c040448b9d0846325a049cc93192218d45d1408d80023cac0058097014601a40c5823b030e0904059814b011a0044797836f099a327c2be80930436308a130cc7918ea2e4c266867284831bdc5c1842317a508ee6268b8d189213342118c468297179c034818b0bba061c1d684a50016028c05086250b5a0b740a582410b8608ec62e42418c4a325c11dc48f1449052e00580a10b5a01a40c58097029607362e18b8f18ba108c38d414b80d2061c00585ad05ba179c0c585dd075a1294051809700ba325c5cd84cd091e0f946468a13084a101a034c00b013e025c5c380a31812108c603806906da10a460140698016027c04b8b87014630242118c0700023cac5fd8069181e15f40508bfd011a00447978261181a06545df80b30126086c5fb409380aa00c40e68fbf048501a6005809f0fd216b2005c00100221894049800b17d63a7c80c8b908017024c005801100023cac7978055048201a40c3818903161a6c22680950d061a1c3c187650d4a1b2c390874502964064312814b1d3e09d411d832b17b109d66208f9f178a31342cf8c4e82970cac5e740698482024c00880011e563cbc02a86250502065c0ca869b00d20a5c3378e9f02961a943c18683012a1b745208a3b04ea1694607429780d20a040ca8241012600440008f2b1e5e01543128157052e0cd41dd8e9f0dba02cc5208a3b029a16943538c0f069e1dcc0ad84370ca62e7c64c8f2720210eee6458c05053210f40ad8f74866b055c14b80690002024c14081970d360654120800b00223cac79780550c4a025434187830d4a1b2c390859909ea3a7c11dc23b065702cc0a6423b97962f4411d841a852f01a400080930502065c34d81951e56169c19a40698002024c14081970d36065480c80690cdd0a060008f2b06560a5c049869b114e0a040058f23187d0cae14b80010016024c226824100223cac7978055012a0cac7918193114e00440008f2b1e5e015404a86830f061c8412086250776106474f868b002e02cc20d8bd08d1710641dd8bff0c4a3a7c00880011e563cbc02a80950d0a1dcc34c86830f061c8434087810cd609045e48b890222121c345841b18c91a2e02a8369000e0f1c1e880648833024c63143bb80023cac61f432b8d0e1d943a286830f061c8436586a51e5e06640a58625077616641958c711d3e31cc2be84188657189427a8a4114763a7c31a832a8b33303c774824d029a005411e43bb8c4a31045fd8599189a313c31a84f30342067c5498fb3110d0a5e000800b012611340088f2b1e5e015414b83bb0e5a064c37d869b089f1a2c04a42418126002c00880011e563cbc02a86250482061c0c4818b0d36113404a86830f061a942278e9f11561bde5eb84cd17a11a5664f84cd069d113e1108c628483024c00086250482065c0ca84dd0d361a543378e9f20321b7413a844e8dbb2f642218bd084eb015413a466f832a024c00880011e563cbc02a8c05179e) (ReplayFast.packedGroup 6 0xb6c5fb42e3808218942f485e50bba18a462e84cd028e0ecc17e812f1ce608ac62a8541182a0b6e29b8a36847701ec313862b06c6112c61e8bfb0476240a130c62b0c5209bc0bf826105b60b8c2668c0d01122e72171c625140624b41a08251170d0b6e3128bfd171e31740ad84cd118109863128c3d171a2fec626815b0682133446a4239800218945b68b651cfa27420d9c62b0c5209bc3128b8f173a13344968f7f0456051e31585e90bba189c17a835f0765024e31385190c4a30f45fd8c4d18920d042668507150d023e2f485dd0bce023c5f38bed17be01e402c828301262abc5fa825d04be091c2218bdd170a093401b8bb5013216745ed84e30c6a061c17e8bbd17e2127c16f848b13b1024e5ef828300b22fb403c8e950b622fbc2a28437028e097c1258b850392024a0a3cbed1d2a2fbc21b85b10a8a3eb45ef800116c617a42f285e7047202740538b8517b601040a38187036508e6141805912cd023e0478238836706cc0ba8071045203041e081e30051051e2d68e95069d024e04e8336811f023c0008b77045a3192047c08f05b6024c2f285dd05c6062c0a3825d04be092c013826106b201d40008b6916fe2d945b38b5d00b2110c01b80991ec509860a3825f1771051e17185e90bba051c17e808f05b6024c2f285e704c215747b643bb8afa3faa199c15b116909861dd85e50bba189c31485c90aba098420d85e50bba157431386290b9230ec5ec82df136a26e4216856f07fa26aa130cc4f184e152413042e38bd217740a382fd011e024c1d685e503320b8c12f824b004e2ee419983598aba39d2199c0010c4a2da45b08b7f1cfa2df416f89e485c70b8c1ac833285c7313c6138bc505be2e7a0a3c08f01260eb40c38195028e0a041ff812d077e007c020824b05c50efe2f285dd00e203f433f42e38c4a0b8c25283bf0e12230451c8c0e894b133434a8c0d173a15f40ad88c8866718944db89af0afa1a52171cc4f171a2fec3378c4c850300045bf8e7d0e122df20a3c195030e023c04983ad0c5216645d780ed899a1c244f5408f812601d42f485dd1d2a16c42d685450b6603b461980590506023c17e8bd101660b7c14081cf0482083c64886c70d86062c3a38773180e1a7435586f501de051c0ce833285030b8c623424185be02cc14180590c4a073c4d789bd041e13b45d986c6811f32341d68187032a301c5d08c910b46025434087810e4a023c1f98c8e81db16b417185e90bba03b417e85b10a8a16b474a809300ea2944120818b177209841408bc3186a2fe402b80b3086e029c04a86830f061a940a38157069f0a7c5dd42818316000414082df17622d82140c1cf00b216c42a28e950c4a18a44db89af041e10b420886c70d860dd402687470ee61a243668095047a2e6c12683fd177601c475883c684c3062c03a8c4917f6309c5e28437014e016416f868a848317a42ee80ed05fa3a5404980010c52179c0cc8bb904820ecc73e842d07fa0dd424f83c6848316b474a81b505422eea076c5ad05c6065474a818701260eb403a8a51048203b413a82811872073c1304281830e18ac31384cd076608b41b0426180b206540c385b10a8a3a545538c0d1746325a076c6270a3218946248bfb01da098462642758c4e146400086251cfa2df45bc8b6504c3141c51a4241832a3a5431381870a3217a42ee810505ea08b40008e7d0d362df2049c0930473000453240938bba3eb42f285650bd208e46198c931ef213147d68c93032a324431a809284733eb416d85dd0bca159414c8f5300ea17a439082fd04c2062c14082410472097412f8247049609340e48275069e30c45e18bf90b3e30441b780b302b600dc04c801b0cc201f21a7c2df179e2efc5c1854d01320cda13ac9b51ede15244da42418bba17942b2834f048230c4613857d04e90a062ee85e50aca30ec5ec8c8b05be152c4da42618bd2177439082fd1f5a09842528281048d1c862ee8fad0c5617a43138187032a1c8411682f506c22e5c1d944c585fa2f4416f89b4869f0d3c53043bb80020eec5b544a5898a3132140c2810dee2f32140c5dd0bca15943128281187630c461c84cd0a8e277a140c5e70bba129431284c913be273c2a4828119151c862ee85e50aca00043128b6916fe2dd473e872116f92f3614e83b28cc3198433d4bb98c5210c25dacf6101012ece3a3869d01ed2ec61168bc886b31bdc1df83b30e120d6463646f7899a1bdc16f8c3894cb29945b848bb916a0cb445d424185be2f3c5ec8aed04810eee0008b6916c20eec5bf4b9f8c4a313407689e58c6a2792530c6250bca1774622856514c213244ef4a65845a31823e2c5e90bba0bf4000862516d22d845b88e7d0f8928e60ad8b9e93d7327c3138a3884c327ac2be8a650c6a09824f5c5dd0bca15946458c9f099a27aa51cc5191472326220dc57d08352ebe26483be947318943848a350a0e303a4f5c6250e1227ac51c4ba3814e0cda5d0cc8d014e301a5cdc00116ca029c5bc44c5989e17942ee8c450aca29842624a5194a209fc13e8c2c94a329446204b97899a31aa5c9c23d002a073c0a68c33099a30e25c8cfdb0b551a463b2869097030d040d44aed95da2f6258fcc59187a15f462f40919f4e024461e4a598bba17941d68565189a298452c4aed8afa2f12530cc4f0a9a309a52ccc4f184e))) (q (q (ReplayFast.packedGroup 6 0x2f9c16d8be517be2f8c5f987eb00022d8c14b813504562f74079809b170a010403883ff1f5903ce0e580f285b72fcc3f58be717be016414b8be300022d8c313862917de02a45f2822b17ba174c0e58337048715142d5403f80162f7c02c8bed00f2023c5f3829717c6032c315862706c62f6c1a080a5007e2abc5fa8443012a1a043c086d91dea3d44126859305de092201fcbe717be032c01f823d8822240a01fc079007e08262d985ac807f029402c86de8017023c01f8c730412062c121818b001503ce02c80f2801730b403a8c7908821334630800116e217943148135045608f41498c6f0a820b6c005824b07fe0b8e00f807085b73064629862b0c4a18a4620826b049e14dc4a74293808e39ca11ecc5300022dc41158c19039609dc02c86270c5231d405483370a8a1c4a104c03f011e31cc10484c90479090e63c84cd047b08fc62985e50bba189c31485cb0aba16dc38a420998c2314c60080a5185a09dc02c800116e208ac60c81cb0b5a16cc2d8854504121afc3c086d9052a0934127876681e7256c19b403f81e6062c01f808f047a324c64886351926316461985e50bba189c31482da847b08f4079803f011e0b8c12182931871090e2f285dd0c4e18a412142e38bd2177464f84cd0766061c17e423d807e023c2f285dd0c4e18a411e8c3318b2324c648863505b7172c2ae85b70a922d4a11ec627011e18ac1af80f3007e17942ee8629047a0b6c61c82438b96157412142db847a0a4e2f285dd0c4e18a42e5855d0a921062121c625099a18d438a8b270483164c590423d800218942f285dd0c4e18a45bf8c3b193e08ac26683030b96157429e81bd05be061c5ec41bd93be278c2b389dc8367093c49640f3807e023c31585e90bba189c1b180f3186631646038341037a32440ca82fd05b62f42079c08f01e606542f485dd05fa189c31583630365051e58f8fea81e7189c315808f06c600fc000814716da30a45fe88a518be317402c80f2847318945018a0b099a15f464f41bd992618d450841b389920eca0a3c08f007e051c31386250c52303c60684cd0fd1051e313862b06c618941a0814709922a3454985951e722a3a0a3cc9f099a240a097c059041103f631586291e2a091a079c29700ea18942f485dd099a18d40a383b315260bf40978887034e068c279809518161d12044c00116fe2dac5b2857d1d3900fe314808f007e092c04481c9004e0a5c2f485e50bba189c2f38187031616c42d682fd0a8a03cc2e98561093e39c2079c18b030e00045b48e7d16fa2d8402c83b1041202cc16f81bc811300fc12581c9011e03cc0448c3281e7189c315808f06c618a401f82470496074c13981c9004e007c12682970bca17742d885ad0a8a16cc07e819501e606cc2e9856107fe39c40388487021208bc0998429010a08e45fc8c37175230bc1a0815907da234211cc05904121b1c35f87470f021a7436c829306821b245df41b380022da45b28aa900b20d0432840f38a8a0724013801f052e00042f285dd0c4e18a45b68c29178e3fc402c80b3041e174c2b086c707fe39c43a38071090e1a7408480f281fb189c3158363004e007c14b80750bca17743148199047206cc2e9856107fe39c407e8070836700045be8441036508e601380010bca1774313862916da317426685d30ac20ecc0828e70836700045b48b65155201641a08ef4807f023c2f485dd0b62151401f8c33188e06cc0c3818b05fa2f441208c908367311c0e7808980b231646038341014a194201fc5ad0b62023c2f485e50bba189c31485e7007e061c0c582fd01121f1402085d30ac20ffc760849f00e206e40dd83b3099a1bdc64d89c513750226047808903660efa044c62b0c5209bc2f485dd05fa00043128b6b187a309c6268bc5099a0b7c0a3892504563dfa01fc5ad0b6616c42a2808f052e01d431585e90bca1774313862906c608e40ca82fd0766022401f82e30082174c2b083ff00e20424199823d17f23dc45e183411ea2015c50586e108223be211ec07500b2073c7a486c70d861d1c3b986890d9a090c11e8411049a02547af80a502ae3fbc5df4333852e30a45e38ff100b23d247838fd485c700045b48b6d16ca2d841a082db85be26a201fc195007d0226313862b011e0d8c2f485dd0b6216b411c819505fa0ecc2a2829700ea18a4137817f007e0b6c1718bf901122e2a171c0591e92073c02c86c70d861d1c3b986890d9a090c11e841104a23e5c04a42db8bd2177417e8c2917fa3fc41998b8e807f0a5c61e8c2717f62f1402c8341014a0b7c01f423b8c5618a4137800116d60d645b642398c4e18ac04783630c5208e413085d304760b8c61c84cd05b51296054843b0129106e3128a031422189c64884e70a2e2812046cc4718b218ac314808c8367023c14b80750c561894314826f083606cc128809b125a1eb449a84cd082230e404a81cf0d9d106e00086251cfa25645ae43bf8c4a062c000862b0c52179c5b68c5d099a051c09a822b04d630544968253171e0104762807086b300045b2808916b90d3e343809484770164313862b011e0d8c14b80750472098411d82e305b613346068341014a282c20880950d061e0c35286cb1726093c611822b18d50b6e02086270c560d8c31285e90bca177431481470766280c17e8341025e39cc11585411806) (ReplayFast.packedGroup 6 0x19dc3c086a2807f002c0c4822d00022da45b5827d0afa00fc5bf404b80160bb4000822d16c1002e0258c650112061400540898096318400580890096024c03c81430bd217740c682f70196189c315835f076610440468f2b043e0244047809118a22ffc02b80a506823c4477a408f80f206345df8bc7028e0d0409a408d801617a42ee818d00960bdc31380890c560d7c0478c51011a2ffa025c00b030a012a04ac0730136095401b807c8097002c044804b00022ddc1128c3318e606345e882df0bd2177417e8c590c56189c1b18c07011b0d044d4404b825a08941158185031a023403c804b185a30046298c1904ee02940e5819118f2196419b85450a9216c411f404b8c4e18ac1b1818d011a17a42ee82fd025a01e40a180cb052e0ecc2088413028e012c5fe8bf917ee0b7c1b9900d0d8e1d1c344865b012a026c33c80ad01d9012e14b818d011a012c76a80f3014a0d0404a8ef50d0209343c082471ebe1acc0ab815c809709fc07e804b06823dfc77a404b971e305461e8253009505760d4810b174e093c5d540f3811a30a45d68c151fe2072c78480f2828f06345df8bc7178202941a08ef5049a093c1238bc4825b01e40a180cb031a0004315862716e22db45b0818504f2015c1b18aa916ca04b41a08247049a08f477a41359e56016c3f28bcf20322bb2096c079031a00045b68aa916c22d9402b8341025a2d7c056810b03222df422080950d021a143c087730d661a640d780ef01e20b6427283b2825b00045b58b6d0c5618943148ed516ba09bc128893d0322130c5be40f3815a042c077408980020224110822316dd03b601d801a8113002c0c28088811f023c5e4409380022dba044c00114ca002c31380890126091c12f829f03222ee4096806f0a2e1182049c00b031a17a42ee82fd011208b40768229012617742f2855d0286032c0c685e7032204b4037849f079a03cc79d8c6c825b179c149847c81e7296462240ed8016022474a822d04522e4414f8247012718ac3138361001606342f485dd05fa294463285e50bd2078c1d9818d011a050c065862900f210442098c3f1792023c218842d1daa010461581cf1dee1b1c3a386890cb6024c0848071072200a4055801b01da2e9401d8bf681db3edc63340938d121a7404a80ef015a2e940538bb6811f0b7c615408d80ae01645e140898286032c0c6800116d22ddc5b28b6100b20a0c03c82df007e2dfc221857d16d6091c12e825f049a2d9c5ae8099009700dc5da403f80f201640008e9516f22e6c21b80950d0a1dcc361895b041e07240e7824b16d5002e000800b007e2d8c1128be4807f00fc0058f2b0c5618a40258089011a089410f826b18ca062c3128c5118d61334496824f182d0236044804b007e002c7958001011a023c10e8b6e811f00045b6862b0c4a18a45b3826b036502360008e808113002c795800116d6089461f404b8016088c000822116dd00fe01f800b00022dc41128c60807f189c315803f06c6002c79580010c52012c5bb8c59180e02341a08a111416106c0448c930b2a172c50640899e5618ac31490190e3616b409a821f04d5012e313862b007e0d8c0058f2b0bd217743148089011e024c02580ed07fe089410f826b01e63d7c09682f7028e0eec607815d184903ce795862901e610cc1dd82151cf103b6005803f0c4e18ac1b18089011e024c0258f2b0122179c14c80ed085211f20aec24f02b903b67958f2f0bca1774112821f0ab6098407680f38c5618a41378c5f181e3dfc0ae404b8c4e18ac1b18f2b01223cbc3148c3d189e2fec22180a50682087c2e585b70fce012a049c08f001600fc313862b06c6022479586290126073410f826b01e62ee431586291ebe10b40be819987fa036c03840f38c5618a41358bb90c523d7c216839b0c4a177431385e7025a12847d040ed847615f42264093812603b462e8c0d068208e2047c00b007e189c315836301123cac0488f2f0c52406404785ad0b6216cc0798199042a089410f83b304d6098413a8135047708ec13f8bfd01362e1a13fc0a501322e3a09ac45b026909d621f84110669098602d8c62826b18942ee85e71ebe04b422e81348477025434087810cee08ec5fe8c15171e056c01b825300f908ee7bf8ef2839b18a402080470865066661e8bfb05ba3114052805b0dbd03ce2d685b30b624064313862b06c63cac0488f2f04c201ec0cc8215076613340e68c0d1912406c1a080a500b63ccc1268f5f08b604b2047c03f0e350226795800116da2d9411d80890682406438d85ad16ea116c21489ff07ae2dca01fc00b0002023c01f800b044603ca09ac4a109f903ce79580010c4a2dfc1488b6a807f002c00080f3001600fc2d885450b5a16cc80c8e951e563cbc3128135188e32345d08c8504fe016c21c83dd012a1a0434287810ee61c9438b845712a20ef209ac00b0b62151480c8e951e563cbc111800116d62e6c5bc8b7504fe10dc02d836f07ba3d5a01fc00b000200fc079c22316e1023e1118b76807f002c01f8223050100fe0058e95044609d2005c03f031600fc0058bdf00b22fb403c808f17ce0a5c5f980f317ea18d416d8be517ea2f8c0008b630bca189c314813504560a4c5ee85cb0a7a2fa42db853716990b6e5fa8bed00f22f8c5f780a9094a16e434087810e4a11542818bf081e7)) (q (ReplayFast.packedGroup 6 0x1cc2002c019000a1a8a339c2a90ce509b613682bc94c30ca417e4a5999c2044c65e4a5194a237ac2a38dec94a3152c2a48e4e94730cb475d8a11868a283626987928e7f0c9439f460383ca0a2411843918a4e158213bc60307223b2a003c6710e320f7c1db800700c9016613b80588c9b19340974a0b86d60f541db49fb91e612a448249eb83960a1409749e588a2196439449d1808201c24dec021004e120672b8480936f02cc07b45d1870a17c22e6c5cd0c5a17424d4c64312cf117428d495d88d2184c2f8495b8c1a3b824acc613093d1e1e18a878692a3149c29d494f8c26126a49ec2b301aa0b5249ac3250b1e02141374903865a0d1a3acc6090f0d1326264875891ab07dc16b48c984aa346245ac6090c39229e0e28366914b01bc09f47eb8546174a3f4c1ff0a791f9e22686e88fcb0aa406382be8f8b33fc68582df1a1d1dbe303876e8f1317ec3c447ad9d521e323c4c2e70c2e199c3bf45db8bb61e323c3c6410c3d07860ef81e10be11e162fe86388f071bfc38086e50ef239523c0c04500e11dee2bb857315b11dce2b685710ad22b4a3b8c7870ee91dae28f85388d7f1afc72c476988d2128234ec69d076d1d9e6ba85491abd1d9626684148ebf0dd423e475b8cfa01fa3abc4d90cf51d56016807e8e9f162c29d474d807a03320d9c3ef0366019227ac05709e91d1e29686110be10a564ae82948e8b0abc19182d08e833a94380473f810a060a39ec3151d091cee06c82d08e7307dc167473588e20a62399c47d0e5b17ac29d472588d611f2390c63d0d051c7e2f0847c8e37021413947178c7a18ca264c4c905791c560cd85168e270e6c242471188d6120a385c6450546172a384c46909011c1e32186328e0b0aa419682e68df711a423f46f9874a121237bc2af05a51bd60e085148de30e942a045818b2a1602375c1c306c11b8630980ff093d1b7e29580288db718c431785c88db301bc20646d78c8a0a8c1b346d387621c9a367c7770c2d1b3632286328d8f1b1c15f46cb81c2120a364c52b0a5200a2363c5d50c2d1b0e23582808d7f3f241a346bd81c60b5212bc28f04ad1ae61d2847c8b0701e403b85828d630c3416b46ad8ef2185a2c1c51f0b05110e03c844309ad1a96318842c8d470ee451680668d43058403e469d945a019234dc58f08651a6623884f70501154e1ba8499078d153e042817e8a2300c403343818a9e154c2f843578a6217c2133cf2904ce0d5a1adc38106fe17c2132cf2902ea099c132851106ae071a044c0891c190d5e1ad83570c651a56234847c8d1f0e6c038468d855e0b3a345c2fb00c91a2609580e68b83161c2e086328b8f0a747af45c58b8e171431946878a3a14e2342c097005a018a341c5870c651a062348ec48cff01fc7bb86b48cf30b8422846779f2a06aa339c2bd0dca1bfc1a2466f8a1206aa330c4d71e1d0d66066869106b1197e1ba83ce8cb7075c10146599f26019a136c3650dc5050e22c814284d309b4318826888af02ec76242ef85de3c1c176439188ae0e4226cc4d901990dee269834686f30dec1bc85f08caf018c77582ec8ca70b94328c6ed0dc50cde31e862285f719b47bb807e85e70bcc2f182fa80b3016419b464f80b21942326c05b0c99127624e849e811f0164047434381460d0a325ce531505052e039814a80cf0154033406380aa018a032c05500c9081e02c8206810301cc040414980ea05220a6c07502990ee602d83b880fb01cc03e441780f2105a1dbc05b076d0ef602d83bc84170164105420d80b2083207bc05701ed03c602b80f081eb015c07a441580f2105203fc07300fd176e3bd86a08b571dec39945a38ef61bc22cfc77b0ea916763c286d28b331e1435643418ee60d02279c7730e7113863b986bc89b31dcc34744d78f021b6a199c781066513563c0871e89a71c1c38244c98e0e1baa262c7070d61130e3a7874c894b1d3c39f44578e9e1cd222ac7690ebd11363b4875686cb1e241b2441b8df61d6a20cc6fb0e79104e37d872c88231bec38843bf8eca1cea1ddc7650d710cd63c1833487631e0c38543918ee2176a1b2c76b0bb50d763a084e08037197c00d43598cae006a1a0c65300350cd6327801a8667192c00d42ef80b219ca176c0b301df015c07742dd8c12186a16dc60b0c3d0a6631284d4852f189426b42918c4a1362140c62509a500fe207803e84ff00047c842758c123b02130c37d078d097e0008b7e84bb00045bb424180022db211fc00116d508f60008b68847700045ae423980022dc2107c58b0c65073608e81aa836719b43c1868d0199057612c86e9028f1da436b41438c86174a09ac31d04d504b63238e9081fb18fc079c60b0c3503b6323831d1cc9032e2c7842c81231d1c37c408f85063bdc19c86c30ee61bd2046c3650c5e0d72044cddb05be359a01fc00b031e002c01f833d0c4a17942ee8089011e2c9c15185ad1646157404688a6811f0224065800b007e023a044c00b007e27ec5f2800b007e0cf431285e50bba024415185ad01110246005808f832e27ec5cb403f801617a42ee803f1f5d02362cd8b1c8113157445387150b2a090201fc22d007d012e22d842c807f0b6401f800b032e00043128e7d147500fe025800b032e062403c803f04ba097c123824d045a00045b18b651cfa2d9c5ae80b3006e056c04c807d0292) (ReplayFast.packedGroup 6 0x27c0334c7f92be07ac4d24c7d88b21b624ebc5ff0c02275a1bdc32d06f62e8263dc6091d4531de44484b115e931d625484b710e50b060f582c10ed531ce2f58c7188da3052637c60f0be22de62968b788097161c1cd804a987b14bc61e4a618e5e397c23284ed092618ec0748a6097930d1422d8bc898a712c44494bdf85d6124a3b8c5f50ee11fae2c3845b0fd51ab63228bde8baf3f14356878c84db07ac136846303d60aa415e86e9089a3dac29c44c989921daa2cfc59f1d4a0b0c15e80c30bae314c241415d85520572635c46d08fd319e25484b710dd319672b8c63872a120a62fc1f303fa00a262ec611042a14b41e0856098b7116c62cc5870869315e2ce86fe988302a42dc827b1de51b3e2fd86ce84db0aa41364b1193b60cb45884b9b973631045a04759862a1d6262ac3170c41314e1c4853895df139c2758aee98a31efc7578bc282bb07ac0ae4c4f872a11f260cc4e709d621ba5cec4e7183109660f58b9d04b12c5e26d8b16989b304c3b647419d721d0415f4c4b873630223f3c7e70a7131267318616817f02fc083473b861e1cea026c04d030131162ca8ba098870c243104c418b262ce261fc5950c0218da61ec2130ac130ee30883c30ac130e60d3834a986f011c1184c358402150a0aec15d057930ce15485fb05c930c60c38e7a985f0f1c2af45418a5607d42a049858b5a156a414c829104e12ac4be4829896a129c414472d88fa18b4396482b985e20ac2588984985f12dc2548828985b2084255894a910b22142558af0985312dc25484b310c1309e61384b109722ad2613c865095a21c2612cc251c7a14246dc4c258a0a140c6da4c239b6e38ec2838e409843107c2194c1d8b2a299260dc3171d052ae625b84b315723ac44344c1388c617646094c1989d629ea508ca110c71133e27684ce982f13b45324c15878e1582609cec30905304623486b8981f162c4a8c3a512a12e765ce86d4981b3d7c2034673851e07ac3394c0b87121212604c0db09092ae625484b315712ec62738bb09167137c4594c07865a3f12298c0c7033a14c2602c4250909300e308852f0be1300627684e715f524366008b0f09ba2432600c4db09be24025ffc98b09b626525fec2a91da52fee4f384db13b92fde7588ab697eb395c23e4bf387e60fb41f08e4497e313b457a4a9d895a2bd246fca9d09be237a5f7c52b03ea14f25f6c58512a12fae30785f097d315dc5674bdd97ba1daa5f3c32d1cb22eac3ba85011cbe3aea5f2c46b1783014c02784828f0b16845e08efd0f091fae32287ea97c70cb43394bcf85122f3a5f0cbc11dfa16842fe86368d9f0aa43b686ce974713ac31b46df88ba2e8a1d4c5430a7a0ea436f4bdf85460d7a5e4c59117912f763f382c297b3184417c4bd78c163b025cfc611173d2f560f587db8fb639625e9c63d12b52f4622e8518979f066c1a54bcd88ba17225e4c2890b992f1e0e28516978b07ac5e1c2a9057917461c185d0978314842d0857e8acb08542b242c18fce0b025cfc2150ac114c61968b9e870b0e14298437b86f61e4a3edc2a90fb52ef6210847d08da11ac20f4bbb857e0aa44d94bb9834206744444bb7853a08bc118831300e1158e2b18616976b034c01448eb8ae615dc4754b8b9716235a5d9c4b3096e219a405c1a110152ec62758ae8975f0e9c36546ad8bea1ab25d6c1850a2d2eae19686be975318fc3194ba788e600a25d2cfdd0c2d2e8e3218512974318041968638973f198c7564b9383ca2e4a5cecea505852e6e2ca85a1166d158e2b1877695ef13b457b4655815219523b8c7710c2d2e5e074849295b32b6472c4b93851209ca5c8c571165d2e3e0fd85429717067c42b4b879d4e0b0a4f2c0a313c9001e0518006839b027c0e64b85806e3e1a33bc3e50ced2c8e1f28b228ef715a43bd4b83813a01fa350c0350d411cee191873a96d300d45b447bf865a3aea0a5c09702951eee03a807917da01dc7c58be08f7318940aa8025083e063c005454d8a9a00123b0c3170c45129625287b70b0e1f042c585750f79160e2f0861e894b3b3c25244cf8bfe18da252cb830f761ee4316807500f2162c76284590f7a1efc23185130b06138c3b084a5099d2e0e26d87b896ff02d437d464d8bda1582002c0050c992d1e2b9856d149d2b6e2ba856f0af22d1a131c26305492b4e74b83e515a52b462b385750ae62b6a3b9cad50ee62b425bec46b05312de62978028963f190c58f46d383a20862270c38b0da611420f7c67b09c207ba5bbc0c30df52dd6766863696e7058c0d54b71891e03c25b7c28f06952db6113853c80c7027c031427d850a09f46fe4b6b818612125b4c161013201fa5b3c61305f92d962c7808696c7178423f4a8d806a02645464b618bd6120a553c62d086919de1ee8aa680c7044433b806296bf166c196878496bb2d7466e83ef1c292d761f183d519b52d4e2fc8616964f0fd470d4b2387e20fe47234657805a195a58fc5890c652c7667c83d719e92bb61f08aec84bb109c319403f807e0972576c3ed19e12b663bb86e51d592b4e1fb83f91c952abe38c8f551d123d6400780f0954f0f5c6794a938a4e14f22b1c6e50585157e2b185df0abd17162e28234951b058435145d58bb217542484a83822234fa532c5f50c6d1d5e2c7808508691cc61b784148d471d5c03f40198ea6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14412e82070636039c011824506a633520d6c099035a01f204ac1b10486059404c800f067e13fc34480950336191c28b84170eab03bc0d8810900a20b2c0738023074a3bba344c689023a04446b146898d1232ea04ac0950cb3196408e8d5a812b026404a81ad8cfa0eec0d646898226335a32ccccf022632e21a9c02d023a018c6b541b1833602640078165048606c475387fc85db008c07341b18336191c28b807b03610a1605980f0836306440d841498166052213ec25d0a35090e323819b032a145a0d8c31f02fd03be04c800f0336191c07781b10232145c0ca8116836302640b280ef006a13fc19f867f036103be0cd86470a36191c04c800f02ca01ec6e0819b01de090c13e802d067e13fc0d686590d6d09f637d819b0a2e065465982ed194e044c65783fb0ffd090e0cd864704861bec1e88f450132003c0b2833f09fe06b435a8f7704fa1d54657427d867e02640b284ff001e1bec0cd80ef04fa06b435a85a500f637041428353032a0bb21a9ccb5084211146f88cb0850b0cfc04c816509fe0a12176ccb3194e044c2468800850b06b435a8f770ea909f61e88f45195235041f18d428487064428b420786a609720d7c48d097505161fd8f44827302d434440f5805a0192077c6470a2e065409c4089891a218200ac07700ea3432007c19b0c8e145c0c8864703363bdc084800f0a360c4c28b833f09fe02241148429002a04a40d786b51eee341c6ac8d4f02b600dc03f40898626105a00ac6470a2e065409d400f8c8e066c77b851b0626145c200833f09fe06bc35b86b50d662aac7cc808905da03d40778487001e00540cb808d04460a8c14e8191072a10841e382070416090c1038057048e051413e82850506123472142079b0212346c14145840e135c0a28d808113191c77b80e90a36310c06880db0626145c0448417832e02320a2c43f088e366a044c5a501d2015c1898401008e088c151829d045206447af83950842065c014808909f2072403c83c70f8a34a41b7843f082a105c12385ad1eee324401b8335010201fc0a282531b0934a66ec82df1c151f1607487c5016603c4696848d1a513bde149851a98870c4c09d49078c1a310a404c9071012069c46c4c258c7e146a337c0a70cdd308e6128c229d37010c74d4ef586fa0f3a487c90f153e217c0cf88e0921f3bd4487819d11253bd60d381a1101d04d62c48134825704ac779c0b5020d3bc607f813e9a7f1d0c6f58d3e9ddf014c1014eed8c1618822ebc4a90bad3bae25b86be8e8714b41e285608bb7176c31d44f189e2052478e87429dd306e4772c33b01193b8e18d8ee285ff0bfc7644ee385fe1a32054c0a908763bd2328c6010ca11eb62668d7e8e3b18043d68eba80371c7400d4ee19d32188c31e8460941711145054edb887e0dbc1db4ed587f6154a0e6c505039906ce01781b29ab704446ad4ed181861c42766c46b1d513b2e2ff87ad1f89195e04b86569d870bf419487709d530e6c2414ea7862604fa74ec5ed0bbe0be274bc5890c8a0a842e54e9583c2092a003c439000d042e0858e729d27021434d40d986460362643c31b190d1bc62c586f0970b026c5c246a181321a8272dc60d1cb5136608784d8955f015c557469d87d600cc03240038222001c1ef8e891712005c001869c9d23011475e4e85808601c239cc3210e713a061908e649cff0c843194e7d864a39926a5c0c71da51fa629387e897db352c670810d1ad517261d285850c8611742e48bed0b6139d61d5858517de0e9461a853b0bd62ed42414b1d96462c72731c10307921282701c62f0ba537c6266873081f303e417c4def8c22085460a4c358a523cb21d5c585075630d26e2c5550be1370618f81c3030536fe2718516980318442b04b0f8312002a578cc0115e22c3a616c18902f50d267e4834892af036c0e08517032205ea39ac4f70e690a6e61689568477090414d823a9a4b18bc0c148c99bde23246df4d1d8c5e172a68acd151be234941298dc49a2b345412782551a39345668a82511b8124861968920985f32546174dcd9b9a34b412a8e028537091c14d8251047d2e0e01c8b829a8b05fc0c18e63016e063c028800b15070ddc0144117822e35145418cb29ce702b40784d53854209ca08bccc9197e045c6a94cc9821604346644e63804e063c008c0110015395617c8e5383260bd2331c6630579393e0a7817d030e0302382c6010e0919465e186510e0905460a882989c7b18446f585f099b7336c5074dfd949613ac5184ded86ea0aca613cc29184d0ace15882b3005137ae15a82b7005131262fa8c4896eb17d45ba4dcf9c1e14246d34af189d62bc26e4c153052135d671286351c1d359e72b802901a611fa5b3c19709fa06545b34d3f8c263b5a687c0850861342e07f82f281b3036416b4cff8bde0bd24d6c32d1359306660c887f09da21c2443c88709ca21f266dc32d1375327e2d1878c993b02e405d85f093af17d44eb4c9b856e0bd264cc30b05e9325e15489b084db17ec1364b959d9e2e5264ac60f0ab9126e25081950935268e2b4857313452e561cd84591d8a12142368c950c5a2e5264ac51b02ea107c2174c938c7e256a648cdbf1b9e15f46e44c8f86ea0f2a646c51f0afd322e11a8781045d32262b58b5094c317fc5304c87861a1b5a642cc5f059d320e19683449903) (ReplayFast.packedGroup 6 0x2eb631780f29533265445781a112ed24e62c882890b95242604180e690bb353c37d480b90162a64484819d11192036447885d0342203239ac93914ad13de39a84f7175923ae47589149c97178c2f485ef1d2939162fd85f513b1354e4eb860713f92cb65788b2c9a9f034406e802896cb10bc5b2842c8027029c0094ba38bfe2e8a659c41d19651cc621f8730978f191c5e34bdf8c8e2f7a1cec58f07392d2e3228b4a9a8b163c6a7423b9e3208ea682c1291d3503d604b80f4826b0a8409a47438c1e1d0a505c489141533de1828ee899e31624678401580e600522a1c4690a85136605684d8988310f46204c678c563512442cc67110933260878cc899e30c746a94c03856a300a651cd0504692d460278ebc91b70264651439987fe0a520dcc1b901190a560998e848137013c014820307322fd203ec09b052a01f233bc67711b62d441f783e719ed2d4672283f519e1236e5a88e4690b703840698b789017202c0cf81a711b5202e405885a9b9f0c247414d558b1239b25dacec50bc23b0232fc483175e2ed2206c3a51811102e206865f08152e5e2318b9705ed340e18f86450d191c5e192871699f306840764cc18b0e1a325c7c63f0c3d1bae0cb86ea873b0e745c74bd1862e3a625adc4690a2e11f25aacb550dbd2d662368cbd18c52d5e3218bd096ab190c22e818b0a352d466608e4a969f0c743228cf88b37166c5a885a116ad166e2ca859b169d164e5aa8b5b0b262d62088c11119b133fe30784a082a313ec0a84699863a1ab40c486d6893b355467f8d0286ef11ac27b87350d320ddc0c6849c9863373c70845178a2630c428b4beb8a4e2faa62ac60b18a93ad675a82e49e0b015c02a81229e0712dc75f4f01881e1b0a77fc30b05b516362c6855c8b071b9c18b85829dfb12a45a94efb95ca2b3c2548abe9df315d42b98ae4800710e4001474d82321d3277bc63d194135861ce84169aab01ec67f8d5504aa3582777c07b04a2232276bc35b078d310e222850509120edc62184ba9d5f285c0d389fe929b0464337894d0e9906ce05781b28ecb11043b24ba781762e9a5a1c3071685342e06f8ccb88fe32262f7846d08de332a5a5c31d0b121a325a1c60f042a3b5c68580ff0bde065c24f4adb95e22d0a27ac4f515b62d2c2bb857116892d2e56d8b4b0a662b6c64447618c7a1d8206cc30f01b13a9e364853e9cff161c3834df188d211b46f74dc597863abc5d04d9b8c8a162415085d29b070e9c2414d818786358e10a855e827b013c022813c9ab717d45204d59853e16241954d3d86020abc10a8e549a0f0c840fb8352997b009401080e6995b18b4318835e9617116421a4b0589ca2c12575caeb09d62c2a595cb0d15de2caa437c86f09b621c25f6cbed195a34f408d8cbc995b04540878cac98430e6c61042f78bc217bc17b46eb8c8e0c7c3754cf985420d7a660cd0707d633e2077c0ef1981355e1548d4a9a9f189473f46bd86461af26a1c3291891319663280289a1f021c2194c2d8b1e343a2c6c5ed0bbe0bd20fdc58d03f62a4a366c31f0d992b464198851065a20f2557c31f06c51dee0c78c2c8ee7170c15242ff86360bfa27ac7730ef62b4457043bd8a8a0ef2033c03307d6019a009c43902260f6c2468aaf002613d2557c11307b612345574d418aa2371269dc09f023a0192557caaf076d34b634f8419097534a637d8f448cab170c23045b98b721952686c35b1ce10df61be8e7080cf028c0334d079a0e33d41ef8e489a0f0f4c1ec8cfa995301b420649b58b120a7c6544939940e0cb44d9492994120cb44da49219252248449c4d058da608da660cdad198204546a84cdb99b629aa680c1150236047469d4cff99fe094c1278d0499ff34041288d5699af04144ac44f589ea2abc66ac017076d06ee0dd8514851b0a341a34cd3865a26c2667c32d135533360ce837a9997317c1694cbb87d2392a65cc46917d5329610a823481db03b43df4ca1853e172a2adc5e30bda156a088cda7022235921d4c3a9197232841278ca4997309441298ccc996b162c549464d8bc61932651c15b03550ea66518ccb04aa334a171c58b075109a610a829f045e08c418389d104d20b8c12547178b121c5a5b0c3a516c21bc2659c477120532c665888c1946a137c4604cb189ba136c461469b872a107434d4caf874a1d5c5de8e9299530c840fb826a82973f5c0a54c918ad222724d1c9a3133a15b44cf4c438e461cda516ca2d1db52f7e0e185168d3b028c34e4b85865a1c72443cc19110e224a5bdc61105f92dde18686ac89a32ddc15f43838706134420f4a59993a00a2506c46b12070a440c882808a7b07ec2c6853c8f8b15cc488475588d21b8630980ff09411a3631286328d13139c53246598bfe2f7c31d45ab80220ddc005454d88d21b822a1c6fb089f014423e44178b16150a1a9c3010d190836141820c85cf11f413ec5e119fd09763078c3d0e8600a2121c4470a99081e053844e83df0c0c10a822e8363168c2d582e7035b176424a40ed941a240a04ac03704aa07bc5c2403180620192007c099001e090c0d8809503362dec323831f04f9025604c800f048606c40cd8b7b01da02640078243036203bc04a87550cb103be52c811d022235aa04ac0950362090c323819b01de146c0b28099001e13fc19f8037035a094c0cd8b7b0212)) (q (ReplayFast.packedGroup 6 0x30c38940cf860e070410a861118ba01bc0a080d71bd6033c45541bf837e290a10bc21718011d163088d3c8cbf0f0c234810519fd098e06d8df108fd06fe529876b0e8a2d1c2bc8615037e218c7a141bf84c606fc3b58a290af220d432f43058c4a0e6c182458d8c22175c2c686b08cbf0854308830314ae13ac5ba87710b1b1644194858c860b11ac601865e837f098c3b58615037e312c27a41bf837e0c1456a8966904f0c144134ad5842a184407f8d3f01ae01ac09b4967945208543088a570bae1ac419485911e5e22aa131c263168d24c630a868109e9229e5a884828f0703a45bd43498f060d12131c5790ed618543248263060e20d452b8a071d7e1dfc26984db108e28dc0d3862516de39f449842638af21dac13188351e7a26a419488a712ce0d2455c89a09353085430882f5193631746f5806d04fb32941198f090549098e10a876b04c609f437342638af21dac30a8f43019f085462e806f194a08cc0c4818f054a098c0678f08906b185456a84b7095221cc4d488349573069c363834701861c043bc8efd0df62c021a4c349034e259a50acebf0efe134c62489c58b6e0d124d4c85b0df50d266248ebf0b6e0d224b3c89b0bae312443985911b01229e55288a710ae360425b85911891229e55285d714fd219e26f89148ed71dac48a856d122215e44738913120a245c2ca86b111e6218e2d68d808ed7145c26f876a8a2f137c26e8ecf16110bfe15782ff0a2e02d417c4835842a30ea413c2150676205e07d82f28ed72b1c2bc8b328d6313ac2548b748a2f317c77144f78626229a24ec1c5144109b62c3870a838b09b445e8f4304da145c35886451e9a071427b849d107d1d4e32282a30657161c19546b1943222f47a6862516963d5c5ea466986362dda28bc26d1e86288c45e89ab13fe145c2f3cf5101d9145e0cd89a884db145c18f8f430c8a219c3588753142e12a425b866904da1b9c2f3868284db2ae428f84b718521bec071882704da136c40b8b4b10c51d4e4e389c5096e3ac441a46b19446286450b86b117aa2d2c26d8a148d630c7c50e8ebf0eee1d4c07184db142a11ac24183890d621daa433c5171e8619140e189668cd32fdc43345179e862d6c4d58a2313fe145c50b85d714263ac441f8eaf1dd5145e4ff85fb0c86255c41f8ef90962284c2348eb70df61a544b480c30a2e0aa415f84e30cd21b8a7a8c4e30dbd3be65d5877103363be22a7c3250a9d3be62718b56978f03ac765429181d613b438e41c588d6191c5e381c50322146c5de829095c7038c7a84aaf8c8e070c55746b183ca1ac2453c647114d1bae3758bde95af2b5c77c8ae296b72d6c4ff4f57863639fa468c4df11a13d4e26f88649ea31af423f449d8962284a1d4c49d022a0ea25d9ce5708fd2b5656a8bb3158d3d3e0ce8b6e917b22f426f8a16818303046c180289e9b22f426e8a14958713745614f4b872a00a239fcbc31d5a0794061873e98cb2ebc6324bd5935624ac5ea8968979f078477b473f8e7e2f3c7224ef7864a3bda7a4c07104653d1e65d82329e873cf4510474581c61d127a0c85b0ab937c62f58df092af255c06d81c1090a10a428d4f3f97a626aa79eca190ae6287a77bc58f010a09c255ec5891ded2ace2668ab28b37166c55e4e5d9cae313a22bc17508ae039a558ce5d15613cee042873f030306140c04f3989d6389a79bcb631d453cd621c83b69e6717bc2414edd834e142a6f3cde70a9638da730c0e3090911e623c8d709c8b0c94042858f04e538262468dde9af7123c6bd4d6f88f235ba026c0510099068e0d18ba501420492396c3a10e5a186a689c5e11db915662da85bb1c11032e0658f5e8aaf299c2ba8a20801b0ff41ba800d0791093e1278d12801b39141fe8223008e0dd42ac8557078e11a437d80d1001a3b64014400d801a16aa722c3fd1977011c03843d787ae32ea688c07300f23442720c5f91c8938d62c4814288f311e4247848b1c6511e671a848d1c81111e02d84471ead0e3601e838c88ef11e423b80289617163c5854e518a36062c28948d586422352467c48b050922ee45d88ce97e32fc459a4a599cb239845d0417b80862962067c0cf02f516e621e85b89c0f39442db8e069e630cf47074e8b9d160a122cdc487184e2b34255886a8b27166c2c945a78e62169c76d474586021d1235ec5ef08da11bc62f86bc957b309c43d8abd096a2bea6b6c489091635b2797c5e30bda157232ec4310cba10b2650c62f0c623282796c47d090a1b64793c46f01cd242623789089e4b1ae42f586f084ef129c23284e504ed3c8e1cd84f49d6b3ad41a34f2189ba262a3aac46908fa39dc3aa4f1b89ba2c22667c4690c1e1a5437d839307460f0c61e84a1016a00a23afc4690df61d543af8d4e96b7333c511480389b6200a14cc299064a2d6c6584f158c5e144c28d84e31e293c66234869509f2145a78ac19b01d93c4627c8cd6994f044c6534f0f94de15dc5444f0983e207e40144b5b89f218bc5ad4dbf88d239ec23e4bad833636fa363c3470dfe1c0437287790d8d0a6631784f7064a2eb414c860f1d363c2426f88c70ae21a0445e4f09864a2eb414c8e9b0c1e11c452286b90ad2290a14cc4711e1213ec14c4f0d949215b45224f0983220634238849e9dd3030c6c14ebd89be231274dca4b09be2332736c8b31335) (ReplayFast.packedGroup 6 0xc160368001140a0af610a84a9024501b6000806b0c2a033c556885f150a2a7c5528ab10eee137c3ae82bd11c10006035806d184e0c14203800115ea15dc55a40019d7e1df433285f5145215dc43081a709be00044714407984e08540918a4306b715dc50b41239d7e1dd43978e5f0bea175c5d184eb0652048a182c06d06920c145808577157d0d265f48b34860b01ac0368c2716a61df433285f9037e069c00082f30aee137c47742f389be245a000cdf108fe030c42d8ed3024a37bc15380010e8d06fe44d857710d901b603580cf18ba01b41a481bf05e623c426e8ecf15cd06fe25b81bf0c2a0c1426d8884869301ac03680cf095212c417988051d9e137443f42f398ba0c1420f804a8347068c57e84b710f9068e2548c5280db01ac067806d1d7e1dfc26981a306522f2462441a39d7e1df433285f5042a0bcc0d1834911e221c40638d4b033a047c15387828693137c45f41bf89be20020d1cebf0efa19943ba872f1cbe17d41e880cf0a8a16cc0df81a3108a0d6c2c8834886b717d472f872f037e08543088d631e5e0eb45bd8a6101d2063424b849509c617645be8d4b11f10d2675f87751cbe1ddc3ae8b75182e138c5238a351e0232320d1c57b1112241420d819d018e19d42b1812503461442179c2f3144e0cee10a8ebf0eea397c62e88e7092216445bd8b750d1206342718b7d14490bce10a86111d7e1dd43978e5f0bea31740df88e7092216445bd8a6116ea06342718b7d146906fe10a8ba309d6048e2c88d631e5e0eb45bd80e9092d01b6035806d0652048c48786c7068e1c043bc8b5310fa031c47b41238652033c09182f315fa2cf45a988e70eee16443ae81bf19190bce179887d034e1b1c06184db1d9a2bca179cb530eee1dfc3ae84d31d72228415ec8e70a3e16442bf81bf881e012a091cb351572226a036cc5d00d6085415e805d00da37ac5bd80e9037e243c19d8b530efa1994091889309be203a0dfc21518ba0af40368deb16f6063400881bf032a2bf45be84db15e50af603582f3121e0af419dcafd09be23da15ec2150bf22d4c5d287770eea0a24372872f0462079415e85d9054e2dec074818d0926138c5be8cb085e7317406782150922239c00881bf15fa136c579839b08b611ac1c08406837f18442fc8b530eea1cbc50a85f110b63aa2035c6150c22085418380f900d60bac32582ef067615dc5388a6d037e37c4537862518060bcc468433b8c2a192c18382150c2203e453f81bf1be22a243128c0301f60bce06d8c6485df29e42bb8aa485d7033c0e18307042a31740378ca50466035c7e585871d9e308207dca9509be235a035c307042a185407d806b1be21b9c13e8efb142e163426f88e284fb12cc2bb8a9c80d703ec03581c281f7070c1948307042a01bc6528233051207941a286ff0dca0b0c06180fa84c70ad4106c33b05e9070e1838215102d050618382150c22070a035c307042a377c634861101f2042416c8329028201ac5bc8def18020d6c0c98e4b031e35ac6fa82ef1b25050610a8ca504660a240f28348826f08546ef8c5d07a218442a282d91c220bd4179820d1bd63c7c015806d030e19ac6708c811b5903ee0c4814081af18440c480fb05f204dc06b8dea819f033c3654139860e01bc2a6818b1de1033e06781390aee3cf2067c65f027215cc067856914b5070e15780fb05f1033e09c85770c2a3d0c06781391d9e070a0aac0b702a9070e2b984dd147906fe23286110cb213b42f682ea819f033c09c8573037e070c46540cf8272033c2b98a2e819f04e406782630ae6232a131c1390aee18547a1857304c612c4426426398ba085424888350c2215cc5a98775147a298453440cf837e09f4067826284fb04e42b9827d11d506fe0df86cb827215a42b98a5a837f04e42b985770c2a06fc5658ad715761b2c26f88ea8d97085430886b11be216447a0847e837f04e42b98a4909be06fa248c5ef1bd60e8c36542eb8bea1844600855d075a164424882eb14c906fe41381390ae606fc46581390ae6239c2c8886291cf0854308855d10f317ac42d847e90c70ddc5ba8a4909d628ba413c1390ae629a21bbc37715f212c44474377896e12a443c41bf8c22085418380f918ba01bc1198f09194a209c152413994a624c409c8863037e15e4473869506ee2b0a473c8e7126324c409c48e7827215e443188e7042a184c37d885b1f71218e43181388ee30354014413994a615b409c87711222185427a856d06c313747678b12827315e43b889a9027215e43b88615156e3d0c18182150c22317417f8ecf15aa295c79083610962259a1b0cb4706520d8451b4b47860608542fc861105ea0a9c6a5896695ab184448b880711f612c4276865916ea16447974ab7904e04e62bc8771027226a64798ab71d9e13745744139827215e450c465989da119417a82f9065203a432c41398ee23b3c09c88d709ba2a2209cc7711d9e09f43a281390962201c4b3c4dd110104e662e82150bf218445a987750efe1cbc2698967065226a450a847f08fa0e8c6f5813905f9285630884630bd617bc60082fd075a03a424a4967942a0d1c48b819d113522ae15783011ca909f662e82150c220c1c037827d01f30adc07c483598ba0c123b8c83514a50d86276877083870c7c0e183030c8e0cec1b048358af228645ca81be8ed7))) (q (q (ReplayFast.packedGroup 6 0x2d5402c832b092215dc000873501b226cc50380fb1485036624881a10aee06e452b8a0714b2164435e80d90e7611f40fe8ded0ab506e600089b28343000419e85770e6a18544d985fb14ae185c3ba8e5f14863f140dc831903cd03ee35f81a7108d01665aa8059065615dc07d84b30aee000426881a109f62ee45d584df069103ee06f80fb0df609f207dc0010aee134407d81a191ae24145f3891681f700042bb84d10e6a03ec35f81a1148501665aa832b00b112ce25c84b3111101662bb805905e712cc5214059800215dc268854500b225dc54c8bab00d901662bb805905e60d2202cc7db0bf62ff430b877f09a61dd43768e5f00b2137c0b18bab152913ee26f8a9489a322dc26f89e686570cac64381890cd1124625984b90aee09f4758888886570cac5aa84b30aee290a195c75309220c7c3228577065633045ff432b89220cac2fd8bfd01860a8c18f86450b0e39ac34185d3090610a43bd85aa8657124432282a3065615dc2c380011a062fea248c64505460cac2bb88c508eb137c52144499d5610a46e041e7867a1cd47084059855222a43d388d703ce29645d587bf19063a8422480a500b10c4e0fb830f136a392c16741b98aee04242a280011d7e1ddc3ba86e50dda11c40dc8735189226cc03587db18660aa45dd89eb0f121b147448e7283730c4c0dc44718af215dc52941b9854606e2232cb790ab90e5e29483970e9d0e46293839106ea3052227c475060d106e0ff8f2480030004177c58b05dd0d2e2c586f9082e034c1a543a1874211f420b846d08de07d2100c6471cd107d610081f50051101e74f8402870314a4295817a86e70c8c383434b986a14ec2f585e50bbe229a19dc4691e2100fe01f800a865f03bc4438d3919fa35e432b8d9c860f184c7314305901206740d0888a85ff1614177c3a50e65048e3218d588003048c00042eb8b62068a136c5771721033e77a8c0d086900060678a43019e295c00082eb0ae2033c13682ef145212a42758b530bae1ac43be877f0faa1f4c423832f0986134c0d38edd0b720d2a177c2eb0ae2033c3408a1884db033c1368a068273137c479400185d617dc067800102720bbc1838a2909d62d4c2eb877506521b9c3978b9685df12a45144139819e3af2000c00102721d52175c0cf0002293a145c3931acd033e2b48001148a0bfc17585690002297c2b48001019e12dc254868110e9033e18285f5000215a43ec8577019e3afc3eb884908b61a041cd877d034e0bbc515875709862e9427586b11266142c14585b8860b15a4136800114110bfe06782eb08b60bf61cd86d885df291426f88c685d700042bb8569143509b613680010b610af62c385d284db09b406742a797e22c220a8c47102a108ee12381e2807f00fc11d42698c62380a131c053005108361d18ca8841718c468e41ef853209c20dfc5eb0a5a11fc0bdc0e50ee1050609b847f08fa0e546a7413788da395c6a783a70909014e227847e80031844067821500021d0c0298303054608bc65280451bd60832029c13700a61d14035412396aa033a029c0cf000205ec029408f8e2a0d1a029c001042a18440298f2f0246157a029c00100a604dc5a182150b22023c0a084e314ca1e2c37284fb16ce0a9c268414188d2335a047c349096e06fa029c0cf0576014c04781410347190c2c38bcc8283014c000813705de3afc3ba8e5f0bea08543a186110b2218e45ba832909c6004423485431bd631bc5bf849e811f04dc1778611042a00040a08f2f011e157a0a0c137060a033c0008ebf0eea397c10a87430b222dd434484e31e1e11c40a081a280a7033c029817b0001070e321832a82f713e436f408f811e138c24c8ec280a7000410a80530abe3cbc3088123811e12640cb82fc811f085464a85eb19ad014e00082150b22014c6248329011e04145bd408f800217d410a87430bde0a9c6f58ee91da5014e09b8001168608541a481bf034e014c091821505b2392c0cb818b1b4236dc0478da280a7151410a80010e8604dc1a48b43037e069c0e1805302f5070e24382d9002204140c4818f177e2fe45ed8373136e3c1c105417b88d205ea0d1c4690c4a05ee1c0894e80a700040678469042a1d0c30885e90bda0adc15a8deb0346014c2418b5102f608c2029c053186d068e15d829f0b822ebc19341419bd6085415a85ed0bd218445f28269175e360c193817b0b8208c209bc65f0001048e27c84fb16cd01ae4b4857712dd0006067806b16aa000207cc19716ad035e14f8e3480d70c0c151869903de32940358781054633da035c045060608543088c5d05fe098c1014001842a1844000806b026e05044558c2701ae048c07c41418e8a01b209bc06b00020854183814100da035c2c680f992fe15dc4ca40d792fa15dc4c3406d930615dc4d0406b800201ac3a2896c80d7000403582eb00da035c3a284df1159035e3a2882b11ce0cec2c88d4280db0af4035c00100d61d144cd406b800201ac0d18611042a01b445982af06023ebc09b406d98ba18443a2849109b6264c312846b1d9a216c2f8406b98ba184410a830701f2070c037823318be035c7364001842a01ac000806d184e0bbc182812314fe15dc5364305952a15dc538406d800201ac036830514fe214c53e8a81096e3c0c26f877711a61d74473859116ea32342718f011739) (ReplayFast.packedGroup 6 0x12ce7a987fe892f2084257894a892b087460a4493892612d4253887a892722442578afa8923124466f83db19b912461f18b2688eb11d424843878bda0e1a168c17b05a111ce2398e1889232be45a084ed165511d65778b05165511ce67083d91c3911c643b8869094e2232233c4dd1649105630483110c3910263648deb12b90d861cd8360880f0d7426a841487831d1c5bc8e3c87733a5477b43a1864a036c79d41378b160e9435c8541026d0e663178956870330445134377833a0cd2054c27901510d8622c847d0c5e1a941c18512817b041c05e8e4e8697058c5b743498de20e045b0433591ba069c485426f84de2ee45c58a9486370f2c189c37f08f90c362fc8d528007027c00142e3872e0b8a179c45d18b106ee27c81ba85d701d468842e9862e04ea16bc27b0b7106c630381b0850700bc26c427d8bf6355a0d9c2891ddd046e08d81b284df235c40381a7120909b6627817a8487235439c80e50bde313c159420d8736116423e842d08d6101a0e5c4df11750316062847c82430c6c186812108fa014c23f80d5072a0bca0d6cded18dd04e62f78c63027106960bd8c5f05ad04e6158817b1b060aca09ac0eb035a1dba097cc1f086e19e2090c30d063617bc237846d190903161d1839302f62eca02cc5591c0d00ee10982a5045d00160d2800100b200142b9803b0ada27bc062826d12c62e544f38ccf13a63bf43bb8bfb0dca11ac1cd848301862eea062c001000a15cc01d80590ada27bc0e58059000a00ec1cd8e610ae60004268403b80b200ec090803b00b2037c389403b826a0694002857300b204e41a5820d073600ec444882d09b62b6476888808077016400285730ada069409a813906960e6c2fd820d0c2e1df433287750e5e397c1e8812f09b6090c075803b01862b6408f89710a0230744d0403b81d6136c2fd84830e22118c5ff8b150fe21fbc24986cf092a1f6c56c84e90a4a148c1dc803b018a006a121c98704fa2ba2097c5fb0c2e1dd44ca87f50fee2cc457a82a90fb62b6401d80c5025d083663a8c7682730164340805908e204d40d280050ae6083409c84b1000a15cc0d281391cb21dd472f8475120a244c48b8595174504e609c8af4841b222426f8806826b04d4106839904d9083602c81cb95c611647628ecf073608341258e9f16c904d602c81a5000a04d45ca856d0ae60d84175412f8dda03ac3b782e903960a0c09786c1066a148c2338364834b0e8402c400580b200141a48121989609b2002c135000226e420483c1026a01641a48005199e1bec13789a30626030c25b8ad8800b01641cd85fb026a0f041bb86170efa19943ba872f0dda1ddc3ae86e5069210240028ad90fb6304c06186cf0e2214d458b8b32800b04d41bb85fb00b20f444b888311332267c4c484db0ad2147c075898f0e22030c08f8121034a140424b84930bb21dbc17482830486001421f857e869301641a4847181c61af4754440982660d221e0c34907332e5402c434b8d0201621a4c135119604d402c84dd1d9e28f2189cc91112d0bfe1e0840885e70acc64242eb869215b43e2426d80b209b4106839b1e5909be5998569166d09b6137826d026a016400082eb0ae60bbc17f42eb85e61a041cd82eb062626644aa81e503d635845994349923215a448a431386260bac3ed899885ff0bfc45784df13290bfe26886810e263b3c0618ad905fe27ea179c68105e50c4e4f6831305d50cae18e829d09ed0c4e4f684a913a909b6136826f88b20162136c059073a0164340800104da15cc137851713f50bfe26f8f1a84df0e6c137899513ce1dac56c426f89b6137c47d88af04fa22da136c13500b20e6c340800104da09bc179cecf05e6242c26e8b0c85e712a426f88f484df04d400086170eee1b9413782eb13da2cec4cc82a90a3e3132175c4db09be23fc45c88b104fb1c440618ad884df219c599426d8bf217ec4ea426b8bc217ac4c2424b8bc230f472b4241913620e41968856847f359408a8cd8847b2ec415341fb9252297a0f3c56910e5033e57584e715ed012e2c3845b0d020e6c067804a839f0a8c65141c587460e4c15941bf88d2126a0dcc473093506862f7849a826b016422d839b00963b3c203405980b2000430a82ef093904ce1d2834a80b301642b88579026615dc1778b44826704d473a8132826b0bfc02c85770ae2244426f82eb04d904ce2b88577149e01666078059000201b206cccb90a5e06fa036c61503890166607805880d704c423f405988e20164091805903f6016403581f700b201ac1908589053e26d418982731e562744118406b80b2036414f80010aee1cd419e806b04fa390430b87770dca04cc0f281f103f2395c23e81350b2231244fa8bc300d904d62e681450abe087410f8e0b07ca3362099c0010e6a04cc2c88c4914ad04ce14f85891942172c2e6826b0c4e392c795855f045e08c476b83c707321784631406b8aee016406c829f0b120bcc30a8001053204cc0f884690c1e0cf439a8135063226cc63085fb1d2a185c137877513a21bb411a8205186601aa09ace11043a1d0c42e413384d63cac1178231063204cc37d40fb9636139458040d980b2036402c8d9b177a016434c8e97043a0a8418e8645067e07c4115824b0d0608fc0058189047a09040e78aa90c9d036609a8cf101063cac5db4059981e)) (q (ReplayFast.packedGroup 6 0x2432158c41b09e907fe03683010dee07fc79182b084570abc3418e55042208aa01dc2c5007506b60d6891c859300a45d380b5093d0b1630982af0052084408282f88457039406a822a843718c42d8821b0b9509b627e832e84d70004036424988d61c944818a8304220e6c7a4422b8c5600a4106c631072a174468741e3860201b6090806d00760c440a8c00519b501b6036803b06220aca036c03b02a2048419e806d03c6161c32183730472117411685d283c700ec1888005137608340f1803b062200140368151119a06742f3420d80760c3c18881f7800a213a0f1c12100760c440e2c005141d054601d8311000a29ac01d8311000a292c0e2803b06220014187884f1376069c07684df09b613ac4668a3f02a228c20e2c12100760c440028ae311bd06e65268cd3140906865888a8681b311a4627817b0df501b620d806d00760c4406c4139800a2972088c00514a903660028a6714aa159c52e406d81b201b4088858f04190446090803b0622001466d833d0222036432483211a8a399427e851718f1044603680d903ee0c841e1860f187a06e40d084f681b300ec06c82cb0271036601d806d01b217bc16281c481b300ec03680d905920444109847f090a0e8c72b411188fe12142f5846d08de0e8c11d802881b300ec03682d50222084c11280d905fe05ea088c2d5048e03540728b7903c604420d6c4df167d06862f183c3034104e6389806c81b30e4c0bd406d80760c4427a803b00da08ac11280d902720b542d68f2e827300ec187806d197600ec03680d9061e1bec31889d1086610d41be826b0905036601d830f1d0a01b6571826d05a610a403681f7064204e406c8e4b05a9036601d826d05a610a4036813903ee0c8449e800506220484072847b067a336c06c8239035a051209cc32103ee109c13840d99e561402036c00501b20b3423f82d304da001406c814500760c44214842102420c3c03682cb1de6092410982210b5a0cf466d8a0d08ce04e416740d980760c4409086fb058a0cf466d823901b10b4e34a847d059b11b41e3826a84db001401d830f0622048403682cd05a60cf466d823904d90b4e01d831102420b145698375067a336c11c80d9078d0b36090803b06220c3c00284d100db01b457088ed14ee2b944e58adf0b2a3332136c6fb08fe2b4c2f085ef1dad092611887730abd06962cb865c827309242a083a9092d044627d826c80c711fc37d85e118e500ee6858ccb02220e6c01d8337034a18c401d8063059a044402882d316aa04e2169cbef00e2124a09cc11100a201c408881a5093a0b3403183230926009c1e48ad30842283427441118222069409c803a8223069401d806306420c8c0258121000a0694317803b059a0c8c0e380e501aa105c031833d00e208dc249802705a60b6c08383cb0a5a19dc29585c302221564179880b121e168429242f39b620fc466142d3867a0b4c24e8cdb0a750b4e34a82d080c7018c1cd82b1034a0c8401d8063064603940438c5a82730c8419180e5010e0bca031c06319960694166805101aa3d1c1098f4a80c70ac40d282cd01ca3d241098138807700ec1cd806280770694317862302420cf401d849085670014535403b80760acc0f981fd09010ace169803b834a0c841668121007604e60728bf480c7018c74c813902420cf4248413980c60694318855b02721fa424e4139827206941668cca827306943188a9300c6156c09082b302720b1e06f8e84856704e40028cdb067a0b1c15942d39e660b4a159c0df1de608fc16742b19912120a031c1a500c607f40f982cd1765018e031813982720b4a031c349082a0694090833d0646037c07281c71de616a403884e5022212cc1ec8c8f00c6283421083df056211c45cd84a71081018e0e3811102aa13f415988870852018a1ecc33d08c20f62272c4e515a10d2620a81a50c5e0d2416d84f4882b06943178631082a2a4c2b48121093a0cf406f82d11c22336c2bb87348ad30b1c0d243d9879a0f62163c2c70c5632e407280d516f1156e31f84148ab338dc1f28cee87bf38dc71f83df19dd15362a485471bc90e1e2f783868a4728cc4d68a00819f033c29143d797e60f5c72483dd1c8d124e10c8232847f08fc70840c59cae031211ec23d1636136c59a40639b2e36e46768d7100c634c2167c2cf0925150671c8df90afa390a29dce2f07e233aa29ac63f1d0112462d4800519b6164c70942cf8af215dc44b42b389220ac671d8ceb07be38ca0d2c2b3059e24f42f782b1189e0692296c33d038e2d6c08884b28a5707ec2b58734856707cc0fe8e5d0565018e016815b1006018a292c30510b113960e38ef301dd11d6659802881f703ec23a41c5838a120a153c4fd0a2e389a07dc2a7019e159c5d880fa819f033c59084e516050a9e2918567054d148e0678b388a2f2bc456d8b2d09ca2c1a274c0051219134626883f907da0fcc67943eb963a2c8c57643d98a2e13a41ec83eb1c61145e7168ce507be38aa288c13b13a1134626883e907e233ea280c5ad0abd13ee2f7846d09ef05ec16a44e999ce0f4c674446788ce246a26ac4d519a1124e451857511310b46249859a85670acc1684493984e124a273cddf022a3572239cb5d08e501b6036886a89b313642a4854b1c3d13666ec85471bc513566ec83df1bb9134672483f719e9) (ReplayFast.packedGroup 6 0x1146eb869502620f4413283ff19a200cc1538127032a367c6f085051a7619c41df8005097d0a9e6ef801b1aba04fc0c581851bc235fc245828504cf1a7c20c82a684cb377c0fe80451bae010434a813107a2006c6ec836b04ca357424682671bc20b4c39b82a7800a12f2133c18b1149099600d812703cf367c044cc43011104c61e38dd907aa037650980a1891a12246ae8089832a3782022c1fd0082034406e839b08f610841d28ddb008a04c40948d9f011239bc73c8e8f0b7e1192044cddf1bb20f846ae8ddf1bb212341b7801b1886284c2d38de10dc212842608e87093901063178c2b0142367c044829307360102044cddf0036375c23e87250bc217ac2f7846901760a9c0838d5d01120724668804307fe0cd43108dd90ac2123443a81e710f507261e88ddf006634ec335866d1e160ec41c580171712122c27e8de08113377c00d8c2b1d0a3b5c6ec8473011102860508681030e357400d8ddf1d9e062c6f0848b10dd028674280458c5e30ac020c5c508c1006e1738d9f071e01146ee8109052602846a38e8500860ffc01d8dd902be0b9c6cf816b1afe375c1b5805b1bbe010468b803900e60a2c0e4818b030e37846ae8a0b0166006a0afc0e7021b02ec23e40a1808a3774084829316d501061738d9f021201040ba80a119a202a638989d08083010466880a180aa01146ee84291bae0b9c6cf8109185606140c58189030e35fc6f08dd51aba01d40868d4704ca374c21180a104f2376c1b684410dba1d92020c10913a2010401d826c808b02a40af804502120f0c4e8826b1ebd02a60af83eb1bb2016c02282e71b3e04240e381850316062419f8d7f1bc2375403a82671ebe171c12680a91ba5099e1f58dd905ce367c084815f030e35740c58de1091e06146bf8075031237540e3843900b601142258c2b19a21354051810d1a8e3ca41338b4f1ba60b5c13c8de31eb216bc7aa83bc82bf01141738d9f02ea351c0af8d5d021e377a1f5c04505ce367c08483c313a20ff401d815509090fa613689d087870b9c6cf838f830e0e3a022c15f008a0e3e2738cd0808b01146eb8109008e1a3a0afc2e70103061c6cf406787ea377a022c3e91a2e0114668803905ce367c128806713ca19b47bb84df1705011668b8081008a010c6de8d470a6e00e41c782e71b3e19ec5c1815f072f06146bf408185ce367c04082511a2e08a46de853700720e3c04e867b0e520f0c5c1438f8e1a0e3a040cd171ba608bc2dd809d05ce367c040845304a310ec0e9c18b1bc1020601c809d0e521c9c3868f77010209341288dd103a614cc1c742e787d60b9c6a381191bbd0b9e084839719a2010c038839b016a042434a819305ce041a1f8c47d0d2a0a9c05f4003891a000a1f5cddf022635721efc3bf09750f663388eb2879710dc6ed43c389be11421d4c3f91bbd0e7e0c88d7e872f04746ef43938842376a188c3110fb50e0e23b8dc900510df63068c9886ef3914789893485c70a3c5f141f5872e07d4171430d861a20320cfc19f0a490dce2f2853c86c318142fe89fc84ff09fc6b7435787a20f321a9c979105e069c4cb42ed803e0bb21a4c0050b250d0e1d68343044613621a1c54719c50cd6364874e811f03ac3b7871d0b46138c380808e85cb18041728c9f1d750cbe154832d0e810c8e293860909290c8618a86988623079465a430f82ee0c9a0d2cde90916357a0cfc109101206940cf8a96861b0cd40cf837715350c1e42d8482860b0f241f541d383a600ec10142f183d60bc2180c33d00150bfe0f58686841f191c10742f3832214620c1c0db073207040c142f18076259210ac2c9042a065c5bd42db8dce178431042d5886e0d0a169cf0b0e46123c2228cd516e1045e08b8d0105a6332408c8cb685a734046538caa84ff35b423c40c5867a002c2078239018a09fa0c0c62f03023492153c5e1054d0b3e3088564859b11a4601875e858f18b43188366809b038402684828563300c15740d9831a0362157c1fd1ace0e9c0708484854f17bc72a429b84c23d14219408381060e7c585428b85162fd2136cec51e4e1c4a135c03b07363b143898b0b18fa2422124c2e1183d08ee2ee863284572ef450640b981720ae210dc4590736144c23e84850a360e0c794842e84230a64193420d804a113a0ffc487061907f62368c4e83e7344c39641358c0e04d2060cc6b0181078e01d865a834b0cfc182417b8c8e11220aac04908ad052e3aa80e58df6150c2348cbd060e039a06cc19516f903560a58684818b148c5ad83b503f5021e321868c80db0de4036404b80960a6a036c1d706ad012e02584b709522062025c81d0962252201dc1e300da0abc01d821517b21844729403b80da241c571804b010e01b401d835303e6036201dc0e501aa01b43098d07055e0c04315820d0075021e37d804b82aa07cc0fe817b01aa11d40bd815503fa01b468380c50096161c0ff845d010e069421a41ff81be01b4180826b05a20a9a0bdc06d02aa0c0476480c50c5e086c1578b631ca905560368d07018a012c157830105b2048437b835301ca037c317862b0456177c16381ff1e920bc40aa8cb302f5055602581550b621b6c22e8087038e0b4413641ff842208ea062c1ff049207cc07280c505610b1622c8e50849307fc07280d501be01b4180824900da0d4c13582b106c2)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c142839f1bc100b60078dd706d6377c1ea801b030e079a007cddf0036003c6ec802d1bba10a468b80311bb6019c66880a104c9019e033800f1bb200b46ee8ddf000610041538d5d091a284c27c84a280cf003c6ec83e11bbd00c601684211bb900b6007802d1bb2377c1ed80a10736284a016cdd91bbe0f6c21c800309fe006c24384bb0e6e13cc39187291db6376c2128d17013a1142007c0511bbe000c1ba803119a20ff403880dd001e37741f981bb1425003e0188cd107fa0dd402880710252001c001802d1a2e3a346cf800f01be30ac7388dbf084e08442864031805a345c028801b185601740188ddd028a39e4307847b0d72035412681e3046500c60168d170036377c1fa80f50cea104c33883bb012e000c27f8451087637840c88d7f11b609446cf402d9bbe006c2148ddd005a334405183f5049200c2016c4291bba0dd4028802d1bbe000c61583fd00e23a34612813708f60f241f98b791c7a1272016c37500a2000c27f801b004602ac05a8d5d005a345c2148ddd00260374078869f082600c4668814100e100c62148ddd1bbe000c27f80a307ea0102009c01b07a20ff466880a3002500b605a8d5d016e35fc1ba8ddf003600b41e883fd07f633446ee80f5006219ac0ad8f0b1b3e233c0e9402d816a357405b8d7f0156377c00184ff003603740788aab1d121adc33888db1b3e3a3466883f901e9001e00d802d1bae019c6ee80071a2e05d46cf800309fe055c05381ab0d76104c0bc8c2b1cfe377c1f38451087a16b46f14067805a375c0038d1702ea367c001815709fe006c0338cd10066027c0d586b71f2601941f78dde80cf001c68b816f1afe05e402481570006377c03383ff00e204a46ae80b309fe30ac211842b1bb614346f084cd0916110427840679bbe00b46eb80071a2e05bc6bf81790092000c6158dd907aa108c22c842b1bb601c428681291bc20a5c2518489156500b60038d17085237740168dd90872001c68b81751b3e000c27f801b02ae029c6ef851507b6005c098402d800e345c024802d03323342016c0071a2e05d46cf800309fe006c0ab8ddd014e06ac35b8f93005a3aca020c42507961142016c0671bb9001e0ab807b19a202246cf802d1bba019c003402d824e35fc0b880891b3e01ec66880411bae000c6ef8157005a025c615842700fe143433e8de107760732093c0891b3e01ec668802d012e000c0ab84ff003619fc46d408980f601046eb8157000605ac6bf808901a3061c6ae4089803602242878de11bbe233c34b8f1d029213341c9408999a23774018c02d00360fdc018407b800601ec0db8d9e80f70224001807b0336145428d862f032205fa00bc1ab091a005c35940898082375c06d82928083000c020809d012e02646ee8cd11b3e116474640419bbe0e240ab80411aba0224668812907e1022601c801b07de00c2020c0410916378401c8157000613fc00d807f0cfa0eec0d580458316367a020c03902ae1d6c0ab800309fe006c74483bb050a06ac6bf816b1b3d00c607a809705f5005e3918f0b076e005c0784013884a04bc6ed4007814e006c016868a8007030c00d80411bba377c02280031bb2001c6ae83f300263344051808906ea034443280df01b604fc4bf88e50336037425d8737077e3c2c338828501ea00c45c3816881bb121c1e340d1808237740e48dde8113004c66880411bba377c02280031bb20fcc6eb81c900361a7433a84130ce20efc25d82d5090e0222009c0411bba377c02283f31d1a010c03880d10026377c6ee8d9f0a1203741148dd30b76287c19b8005159903766eb8dbd1d4e14dc5634013808237746ef8045000637641f9804300e20344615847b06ea004c11483751cee0f1c1668e83196a1272009cc2b045e3a3c74840079bbe01046ee83f31bbe01046ee8045000637640ca8de10a06006c43281290026334400382608027376c6f086c3158206343d640079bbe01046ee83f500063764022801b090e12646f0850310ca12ec09383bf07b2367a001cddf0082377413380dd08d2121c6ef80411bba0f6c1d680451aba128c25084e30c26000c6688e8d008601c46cf80df0a12004c4bf8acf138e0cc415482e48007006c00380031d12367c142839684cf072406e84871bbe01046ee83db008a006c43284bb02520efc0038cd081bb377c0208ddd07b6011406e41c98a12140c0e98d9e808b011402082fc826306546ae40458d023b3c022408984c2376a022c01b09fa221c6f04041985601040fe80451bb202241cd805108f6109c1d28e79028a3a3c319829903c608cc14980d1045e195423240899856375c23e87250bc217bc234861f1dae34346688131032a0222098c5e10c3e11a46ae81310392367a098c18b011337840028516808b377c00d80451b3e02246eb83d506d6310c6f08191032a35fc6ae80b3091a099c0784089808a367c6ef801b0842376c1b78131054e33441f18088854f04a4149426587c60992098c4211bb601146cf8ddf1aba0f84246836f0036310c76d8de10e323a240c882851afd01166ef801b008a10a41cd847b0842345c6ed81311d1a049c6688d5d07c61234132ca2d01e904c66ef801b052633441f181850316061c4368b7d1bc239ec60c40459bbe006c6eb818b030a061c6f08d7f1aba122c7458a0a8083010400d8ddf03fa) (ReplayFast.packedGroup 6 0x15bc522402f944e07cc50b84af0b0a18f45e98c35136200cc52283b5007625b401786e30fca04cc461402f807625b451389b10dda1cbc09a8329005e0c540dc4033916a0c8c54940318c8206e2017ca27136203ac0848a4d0c4618bc3208a05037214c46b28017118500b6518884f01d626ea010c021124d009e02780e680430bc44f9401b83fa098a00bcef3017e02f2009c0270042080a007c32d142100262fb8360800f336c6d340038036004c668800f07a2000c6a3802f001202846eb83fb1bba028c0328675082602746ed84371bbe001c6cf84510a06074a007c0170006003c384401780120f1c1bf800f0006120a007c00906ea03740098cd1002e37740078d5d0852345c1d480031a8e02b40098cd1003603d43358f0b01e1005e0038d9f01a2006c0098cd107ee000c6a3802f014601943358f0b1ce5004e0098ddd1bbe0fcc00480cb07fa0dd406e80671425004e004800301961bec0a240098012003e0038080801337646ae8e09013a376c6ec80090d2e1694398800f1bc213346bf8007030a367a007c007008900266ae80031a8e006c7394007800e375c0098003001e35740048d29002e37746ec802d07b6377a016c09d1bb60dbc7aa80171bba00b479a4009802e00246ee8507014e000c6a3801b0d6e02240d5400f802e00246ee8507014e000c6a3801b001e2aac35b8b72801f000c6a380ad000e375c00980090036042c5b884871e8a3762003c01700fe345c0048ddd0a0e02746ed84410036001c668807b0712029c228872b0776003c0d540138012005c6ee8507014e02746ed84410006351c1e880131bae00f41b684e0802700c46ec801700fe345c0048ddd0a0e004a018c3d1013a376c1b78009002e377428380a708821144394802d1eaa3cd2016c0310011005e0658ddf002e002400d8505005a06ac04c80b4805b1ad47bb8429000601746a340178006351c0b080b48013066c04e8ddb0006351c6f08ddf001210fc21b8dd91bba00b400b8cd1005e34ec3358f0b0142375c1fd855306ea357406e810a802f066c6f0809d1bb6002421f8dd9086e377400183ff002e00cc24c808a8067000c6a3819b0036357409d80ad13a22a3468b402d9bbe000c1e883f919a2005c1f68dd6802f029414940099bbe37840cd800907f2334400b8ddd00fe02cc68b40179bbe00241fc8cd107a237840cd8003014204346eb4009806a378c05b8dd51bbe37840018d4700123344017809f1a7619b43388f770776010401681911a2e14246bf8ddd02b2046c2148dd6801302dc6ea8ddf1bc2066c04e8ddb0006351c02a8009006609e46e98229032206546de8d7f027602bc0ac80170526375c29b836d0e9a0e342088692802f000c6a38de100aa06446bf8159015e06546ae8ddf0336006c6ee807f0a12253468b80171bae037c6ec40099bc2066c00180570012016c6ae8dd9015201fc68b80df019a375a054c05b1bb2015c6ae849900063b541ff808b937a0f1a02acde10336000c04c8d17032a04ec05440339bc200d46f180b71baa377c0018d47006605641cf4033813a376c03c84d70d663d64386801b0cc200cc33784ff1ba6377432a840101aa375a020c0031a8e006c0b0807f0d4200cc0d4824d1ba60cfc3b94035816e37546ef8de1033602746ed80790006351c00d8591050e02846eb80411a2e00d404c816100fe049c02a8cd1052604ec76a8dd900b60dbc223844306861acc0198dd280ab015404541278006351c0208d1702c202640508dd7016e37541438ddf1bc202746ed807907a2049c668805507c63d646ec82830aa63572093c3d10082345c03f80030142375c6ef8de103360436023807102763b541f08dd8808302846eb8ddf1bc2066c020812719a202cc086412787ea0432020c0b71baa0a1c6ef809d1bb601e40018d470082334402a802f013e022e0458d3a808302846eb80b71baa0a1c6ef8de10336000c06f8dd900b60104086c4291bb9010604e8ddb00f2029c2848041040d037e1fe85530a21033604e8ddb06da000c6a3803d00360e2c3878691019a02260ac808881ab02746ed836d0006351c01e838a8197000c24240b7832e378205ac4291a2d010620980408167377c00183d107ce0f6c4e88dd71bb202962a9813a80ff000c6a3816100fd02860018c0a813b027468b800318090276001809d0006351c0b3807e813b1084242409784aa09ec2db807c811306346bf407f8006351c03f80af1afe02b40c68d5c80ff377404e80031a8e00d400d86a280f70f9c6ef406780061bea02ecb691a2d00ce0528b80806312246ef402d8006351c00d818b0322367c6bf81590355003e0ab80ca800f1a7417082d48007000c0038d5d001e061c0ca8514801f00b46ec800f006200cc34a83c6806700b46ec800f062500c622c8002800f001c007810c800f003c6eb8ddf07da03a40168dd9001e001c61580331afe019c0188cd1008600ec073869508fa17842f7806f1dad00c66cf800f1bae377c003800309fe006c02e8031027e19c41dd88db1a2e0124773824301cd019e0e980331afe377c00184ff0036122c69688ce806706140c88de11bbe122c0168dd9001e375c00184ff0036367c28a803319a200c41ef867080670ffc34a8a12806300cc69d402d801e375c6ef800309fe006c1ea802d1aba12340d787371e16)) (q (ReplayFast.packedGroup 6 0x16c4105400d8b0e173a005c4df0f45001e14c86811d620034234804d00e20074005802300ca001419e8cdb19b2384400383f9107d001e19e8cdb1c22336411f811d030e001a011c00d036a153a00ec01d0c4e03ca00ec6950df611a4305849b06ea034c14c800d009a00a45a88bce801b11a40c686fb01c2034c0b7816b001a182c34a84a118ce0dd400e802916a218b402b400d8df6038c06980e11d621a040058469001a008c3078b7900e2024c65c82b903aa0ee2011c0250d02304427a400d9d62002c03286fb02de0a740b58299031e0d8c316800d01a6008a012c29f0df616240b782991e2d00367f28272800f0cf4003400b8d020094006800b00960124021861308d21a5403686290c4e089c37984f4804b014400680470016012c021861308d200944ae81d700da0e147494051801a00ec0a540258f02024a006c00b03f2010c01286fb001a1a52012c00b08d22f040288069004a01fc049821d00a21d0c034407f843e0972034c5e50c260044034876880a30f14008819708d2002c5e0861308fe07c4164400b8016011e07f84690d021a5423f83a7008d002e34086fb0a86002c34a80478086184c23484a112b20dd41e4800d032e0042006c46912ba0f0442d800c8017010c309846902061a54028800b06f200a40f08ef70076011a005c6250b2e064c005405783c207ba025c39d0a86010c234837317d62574294820d08110126021861308d2012407f8eff06160be43138ed90ebd012637d846900a61a5401d8047009218941ca8085083e2c3c63340498612010c309869506f2257437d846900a600ec02380d3005207740828e9c808f00340734043856a0adc011c4690035007e0d38662801b0e6c006401d85323992006c00d056e00ec07281030c26009400e80230429003601180251a9d00261118645001a0024134801e801300240068645003f0624112835e80130a4c006821f00123b8c1aa831f069a11f417b8d050909003600483031dc90026004821300190026021800d003e002439e80470e2613d2023c7eb00e1010e006802303e900360048485008e2eca004c223044a00ec021809f0146002432283670c560c7c02b82ed08f60a4c10c8d410db500261118225014602340c9809f008600ec10f873d001218bc315831f063a015c1768049048a11ec149800d0432350428d8cff009601fc68a40098446089405182c70076087c0048273010a0122004c005040a087c11282230076028c046832906ce0294323819300861cf4004805705da012423d800d043233fc6e6807f813a0b42004c0a30446089401d8205011a0ca41b38627013e030c39e80a7134e27f403f800900b2297443c8cb8814f028c11182250076023419480a70e7a26ea053c0c3040a1cf4300807f12e50296061873d000a249c48f89610c0201fa051c0430076028c05d81b501cd028e7628e8c80b3275c0ff8b0680971cf40258059014300144af409f8076076c05c409d808609b204ccad3191e1342045c10901d60ed425783571ae63bcc6a640898ace15ac50f4081981207040c1839901b610a40be81910de901fe15486531d59012602483e880f721440fb807b108e07cc41f807f109215bc426803b104a2f4c419884b055218f407988410b92000429082771086161461a8bef075613ac5f0840f09be0e0c3fe407f80f6303c423407b83ee01ec42685750ace20fc4248c7b0002136c767884280f700ec41281f70c7a03cc420807f107e15ac4248bd30c1231ec3ac88330002181c03d84df0ffa20cc154883d1096147c4288ad118a2136c2ed81e503d6210c23188130c4a0ee203fcbb503ed01ee275885080cf050c22f8e9918f608b4205406580760c6202ec575107d015e0af8484801f20fc091800f0ad6207a007c12301fa206430488230bfe070c0d182890b221e1c5e98815001e204201ac527006901562ca832d188a0aa4300878b0f261b943ae876d09a63ab42bf837101620d1c0b18358804f0b2c01340318c7e00c2027c52f042d011600289a48083005c6b2403d85de286201ac609072214fa019c03303d60a3c12d803502ce0b0a01ac6e50dfe05945b7403383d61b540a38ea50e060d2c161402f873611641628ee7154d0006000803b12da00bc5218005007a292a017c02f000a07cc52540018002241c525402f805e292c01a8041142e00cc4d880450ae22912022c03b062225b2019c02f0002292a017c041181e0154020863d0b0a03cc61a8bd3006600ba01ac041142e00d442284af070100d60228a4b0082306c3b08035149101160208a17095a0e02020ca4300820d6c5254041948600ec4b6803d1b9e0114521403d8082306c3ac803c805f00bc521804180822912017c63d01e600bc0274055948a292478685670ade292c52181f3142d010602a8845136200ec4b6873d140a293429888c30ace29247608bd70bba289c07580410ca1015618b83370ace2922027c7611089011650b856b148900f650288450c1226c401e846904ea292452681b90ce614c449788c305321a5423f839501a603cc157858f010a3c2431381e104e100f664b88451362289c075803d140a26c452681b90a621c1446186670b461e4c380804517420d142db8a48808b28144d88a4d03720cf43288bcb008307ac38b892e807b036452681b9052228d201ac1f3142e) (ReplayFast.packedGroup 6 0x26ac01e883f034e0cb400f83470dfa397c0348a1f188a2872034c27500cd00f600f8c1b00cd007e0058add13922b2403b8a1900d229cc00f84df11d2001c5098c070f161e4c37284d3007a002c56484df0e7e23a200fc32d0016250426f84db11d22b1401d846b13021b9c15481eb003e20fa03bc0670e7a002c56e8c11142627245648a73180e1e4c269806709d633e4474832d00ee3ae42c1883e80ef002c56e8ac91822284c275806713921904539832d180e1e2c3c687930dca168c269803b13023ab43828eb901da030c074883f00eb066c174403d80762602005ca2300ea24ac01e800b00ce01dc7a688bd0c4a18fc346812d13fe08ac78a407780ee019c3b08321157a20fc4ff859106f6048c757403d80ce00f479f8a1e80ef32bc0448a1880eb01d450f803d8ace00f203ac0751e7e019a03ac07505de2864044851d007617f40338761107e01344ba8bc505521ba43718365089a118c7b582fe80eb0bbc50c803b00ee2e8403a878a80ef00ec03382ef1432159c50f863d065a002c2c885cb05120d1437f80758dca2f144b4406d8bbe3b7a005c00b007625a2005c06d0b1e002c4a2806914f201e44e68075143e2d6c33940758c6218a43908066801701a4316800b00ee01d44df407780d2002c2c38a1f14ea165428f858f12760aa43008bc50dd21b8c22a8e5f06ca15fc61f8463098e103c271828114dd002e31480670c62002c3908a1e8017163c03b87b11286147c2ca807912460aa400540798c5a01d203bc62d03d60b8c4d5807592b6019a005cc45065a371403a878b0f2607b40f486e509a60a340054075988a327c3824073865a023a036c58b143101a639e8067800a2882006c5910019015e52a81eb12e50076464801d049e348a02ac4891af5014613f8a2b0a9a379a026c3150011002e00580548093002c620404780160cca021c00b069d00a60058340804b0aa4160401d919206cc1298dc2802b17742f285ad000a15742c9825e80170014012801d0016005401d87a8802b002c00e8029002a137c3d94015801600a400e87e100ea01cc00a8795033a031c0b486af1d4a1f9464987aa802b2f443f0400b80521f8403980770086002c00a82570da2397c26f8c1b0fb21fec5af89070f8d00563f0800b008601243b087f88017010c01480470016137c3cd400b808600ec00a804d00160002026c029033a010c3f0807500e6031c0b486af1d4a1f9426f87f917a61f1a023c043005201cc03b8257028e1c0c26f8f4f0f35010e3f0804317a2011c6498796808f1f84039804d00ee010c023825717a231ec3ec86d11cbe2d7c3d0404780a2015c5e8804680af01cc03b815c80a301443e587610f2d01465e98e5b0f3d010e02680290fc201d40398077033a031c021825902d21abc75287e500a22f4c2e487c880a3324c3e5404d8076129401487e117a220940ce80430f82172407e87bd00ce1edc13a856b0fb100763f1801d00521f7c26f81230001007600e804989be00a200ec01d0fb900a600a87a4803b0054012801d0f49009601287cc803b01e403b858108aa1e3c3b184c50fc20054014807500e6311400087c30a6a396c3da807b033a031c0b440158fc2009402487cd009a183400a801d00f201dc000805106520c246f98e6700ae0bd2028c07500f201a46ca8d9103120c2c0288d7c80d3063c03c80731a5e38340b6830b1b6601460d3807a809b005400e807500f201cc180833d0f9a1ebc3f187c3065a365469781730e421f7c14782a51c0900563e6801509c61f8c026833d032201d400087c3065a03b46c781a7062e1e62026c01d0f9a1ebc000801d009a399c02886ff17a61f7c147834518720ca43cc837d00af077c122405180e601dc2ce825717a61f7a026c7e30f9a00540c8807500ee014419e87c3065a361a00ac0010fc601dc02b804d002a01cc68f816d1b4a1f340d3879900d20cf43e1832d1bf501a61858df6809b0054036807f002a015c3f1807300ee01a4046804d0f85023619687cc809b01cc03b804c80ff05bc37d406d80021f8c27587d080d3063c68d4057803a091a00ac01d048e0052021c07300ee010a00ac07500ee363400a84231b1200042818d8a80a301dc03a83091b0901361848d18803b01e40268073010a0bac0c68d0900ae34dc2c784311d2600743e88145091e34ca026c08500d20134192807300ee2e3439085ac809b021400a818f010a015c02680510ff6136c3f94069809a3e2202bc085064a06440c5817e80a301cc03b8d211a3e18d468d404d8c4a1c5c6578ecf0fbe1f542ba87ce809705fc0c58b7c809318fc0248e7d00f201cc03b8085171a3e2c5cc40498c7e01e4039807700921eec1238b8d188e061421182f28093009401d80490c7e086a024c04917521f3c02585870fbd012e31f856f0095012631f89570091012e16e87d88093012431f86fb0d2a0c3c0bc81710a36108417540498f3201243e884af0f9d012663d87cf0fa201d403987d9079a0ed469a81731b31011e3ce85c90f3d010e12b8c5716dd00a63dc87ba804b1cf43f040238546191415e40098546042400487eb1915002601181090011008e0118699054608dc11a80930426009438585550aa200a4046818717da327404d4029832606240774025858e062465640238546009401186ac804b062415186d70047))) (q (q (ReplayFast.packedGroup 6 0x225c57f8b4d133e2a8c03989f081a30e94067c13901060442005c3af001503361e9800a81970f7400540c787b6002a05fc3f7001502f61f2800a81770fcc00540b987c2002a05bc4af001502b61da800a8133129c005400d883a003204bc6250019023601b8096809b00ec026401f802e002c099801e810f023404c80b70076137400680ad0172161c043875303860a7c19340b98066024a05bcc0f0221026600b800b02720bbc2b5811080ab01542a3809880ab01543b3848b1c9902662a481a4810b100c1eb800a805f026400540118ad600ba007c2a9012100260078121063a021458f832b00f60024008835101f100465ac8010810b003c5a584e8809702141778325001e001c0888589016e012c0a882b30002029c05c80a28097000400b800b010a0c9426d800d0c4a11ac34d804b175e37ac0a983c10ad604e205ccfc509b61e343c9800d09a611ac1a28b930b3d02de00781c4803f15d40884005800a007a02bc00500ad02d60028dfc80b3001402c4021800a0082016c005005902ce00281ac8163001452540af800a31fa056c0051d3502a60028556814f001451840a5800a25ea051c00512e5027e0028964813b001449f409b800a258204ac005126d024e0028a66812300144dd408f800a269a046c0051199022e002891e8113001453140838ad6002a03cc46b001901de182800a80c30c1c2f8405d89b60126763800c80872df400640358cee10140054033802e01d2017c00b002f005c019826b005d00ce5ca80179d9e005c000402989b60002013cbc103c5005e26d800d804e1cf4501800d007625aa006c0270052005c2c1800c8053009c0148a4100660cb430082a9002e003431f8049006a010a024c027148200cc19682a9002e28e462882e5051207941028317045d010e0068eb1004e306c06740358a3a1514299863f0c7a3ac4373846301f6176a019c0170066009c18582db001900ce0148017004e0c5c3b08e83010500a60068017181200a41d280788053290400b800d004e00a431f895680530cb4154800d002e036c0138eb100522ba411e8b091d9601740764029801a103400bc033002e010c03d8029034e290401382a90c020cb419780491d6a2f1c06181e5040a1bec57481f3006900ce00b8043181e01e200bc07b0052069c00b8a4103d6012403b803313c62dbc2ba86ff00161b943b582c28087005c03d80430052069c52081eb00c2012451e8077804e2f4c4d7406180f6290401481a7002e010c0f58049004e16cc4838082808701ec0148a4100860aa4196832f178e01da021c033008500a60148033008600a4520807b004e0aa419680890c7e01840478ead00ef030c37d807681130bbc58440298002009c31f801703d62904044802917a6009c13a8ec113be178428e847f08fa030c1c487e7058500a65208017004e18fc044802918f6020a044c0611789020e29981bc80f300cc4ee4017925a0034003801680930aa41968662802f009c483807901061fb4573800d125a0c94520807b067e276c0d082a901d61dbc37786670b46005c37287930e023ab45d08345068e030c024819b0232121408b82931aed020e520800d125a0c9403d80330106273c19780c31e75020e0d384eb01da26ba03fc4b5001501e652080790052249419682a9004e18fc03d80f3011e251a03cc02900f101ce154807280f3009c31f800d064a290419f858f1cfa08ec2f283b306020cf451d840f1d3e08e46308785044a278202fc56f001500ce48380268053324c013c005147d003e1508376801b009c002805f16522404014800f001a230409b8b190066254c13580758aea002a02fc00d1182396c4d788c1001a18fc014800f1482017c030c32d0dc61b9472f86ff00fe1efa02fcead018611fc18b85e1171d01760748074805300ec00688c1000a2f444c8402796aa2302007c079001a23040028bd115210036014800d110223040fb863f0d723c941d285e108de1214013861e801b230401481f70c7e01e442a803b104a2904030883700ba220c00781eb17c63714144800c801f00a402e8883118207dc40d80d7001d017601d80291182017c02e40618052230464981f68053230401d81090052002c02fc02f010609b2021c2ef13b900a60448a3f011602340638d5b097215dc049819d0ac61b1c5d2861704fa352c13c87770eea1df415582ad0b321cbc3328f05024a047c04a805f00c205a40a686a70d561aa455580290122010c07b83af067213bc2ea4093918201e454485c90af22a3a046c03b011200144c8408b8112001448040898112022c17788fa81170224045856b11f9022e63d88c08113022c460808918f6324c520853113be15bc2b589e30b922772045c8c10112031c03c8c7b151603f44838a7b01162702044c03b118202242e48275131615ac4c640898076263c01d88c10c7e186c304856f131901e6002873d147d01de1778ae8805f00bc38940698dc61b9472f86ff138a18e2033c547145500f61f3800a803f29ac533859514c5002e01d80670e7a002c01e80668017002c539807700d2019c00f863f001601e42f085f30c1a11fc4e480c3065a3ab437186e51cbe1bfc31d807f975a0d1a03cc01f1d46019a03bc067003e31ec0058adc80d3019c0058981007b31ec00fc01f120e019a00fc067003e1d644ff8a230002) (ReplayFast.packedGroup 6 0x96006833c804700340e340218c42001200fc3170009002e006800a801f007c0024003800a241c006800f00062b44798401b800a3bb400d400f800a003c00fceed00de006e741840a803318b414d400f9c42003c05c8e1a801f003c00ace830009000e0018cdf002a061c6b481151c4100560018cdf002a36aa001c005000636ac0848e21022604646b48d49000e241c7794003800a241c0028e99001a04240e381871ad2000c0ba8d49021e3882001c0050212062c71181871ad234ac00c802b007200dc0388e171b963bb41fe821f1c423a0c70d80030916152c5154019801a34ac08481891c1e071c0ab80190006087c1118dcb1c0201a4046827900fa08247124019800a0624707818b1c46061c6b482df066e3884741848b0b5e35d477689d8802b0474710400f800e323c18d400d8e7a0012005c16b038d00161778087002a0acc00582bb002e0224002804b00350016088851f0576001400380a7012a015c00080b50132136c03c847d0712132429c80190ba9002e5aa801700b90016002800b000e029c09c801701590016043800f000a0c940a8833d0742003c0038065005a0102005c087075a013c1574005810e00541d68111000e02540f582b3014e005c0568139003e020401080050bd62e7a002c087002a044404a81eb0566007c0408021000e029c00b80ad02720eb45d7859f000a1e34005800c8043003c0e28007012200b4328400d812e184471e85f1072a00341c3400b801e071400380a703d613b42678c510b220b3c04840058222021c04a801503d6167c3c68baf0566005c00380a7003e020403d84ff015a04e4005815700b617942f685df16f2018404480ab071213245ee82ab0192011c1ae84cf0b22068c002401f8222021c00a800f012a07ac0e282b3002e001c05380ad0272000405a8c510122136c04b80790561005601d80a2801f003c04380150037007c04940158b0e000404384db012e1b32004c26108c210b2003c4691ed600fc003801b18220444039803b013e008437d80c300b1001e01f8089000e00fc0398c110222005c03a80a1013600ec04584690df611f45aa80c3004e02c4011809d065e021c758807a800f00ec003803f1822044400b8075003611a437d847d0186009c012804516aa008c04780b100a60054758807b067a01fa003cc11002e00fc0888075009a020c0038009001e02ca041c03f002e01340908c1108d211f401383890df6030c0888075004601140578058809b00fc00d804d00c901fe03f8e1080e700fc003808680b32f740444053810e00fe37d81fd08d2014c30581bf1d82005c1e480591ace216c01f40598c1603f400d8c55002e11a423e8ec118221cf419e80010396071c0318db700be02ec6da401b9822006a026ceb1010d006e48380870df6034c234804d012e005c00d8c03019d013619d84db0161005604f832d0149003e0398bdf001e01cc0cb8aae801f191c78c873d010e0134151803b0e7a020c27f8157063e02242d686eb0606088411680590abe005410781110566147c00b83c706d20014051800f057e1ba437184551cbe0d942bf86370882132c203404d809a1cf415185af0692162c39e80b70402021a05bc5e516da31b2026c73d009902a60548dbb017a331a054c0cb017e3312041c0c3090a05ec039c73d010d01a66958e0104aa372a02fc017004e00443048ea300be1182031c26f00ea0c3202fc02704ea0042013c3a5002e009c02ec0a9022100fe10985ad185d009e04383a70022009c10983951acd009e02f8011004e17842f5846918e1009e177805f002201741ba81451d1e001c758842108ba10a4149803f004e08c432a8c2f1e5e1194297885b0202053c060405d80be00442af85bf0b7a3eb43198e690022193443c80630dce300465c80d302ee01ec149810700b9017e008840107460fec125808705161b9c61e8213009e17742af85c30b7e16f411a8e6900c9017603280ee809b005c06740118022005c0684011809a116c026863d01e60bbc00882d900e6112c01d87610526017c02e8069010621cc44d8241104a215c44482a909d60b946288a39040a180a041c08312ee26840008829130e0cb460380ad01d606c43c640838c0a0aa40418a0115ea2c0419681a71d6a15241bd408394ae000407582a905b21cd4765406994562d24597899d112a2a8427582a901d62e1202ec08314560b640628a5f00020264275805d033e142c3a587490dca397c3df8859016e1f9446c405d89d60b646aa81fb1f8a1e2c3c886e50986142c1a982a9178e2f1440f404d80e600ce00b8460802300cc02e8907074a27c4008804c80bb2f4c02e405f862a073a02ec2ef1366013422d8082809b00cc039890713d227dc4fc863d01e628ac275844b0ec220ec02684ab13863b743a487511cbe134c5d18c39084e24e2019c033002e017402f83a5120e27ba02ec073002e017c03a83a5165e01d402f803b133a1cf45a48aa10c020cb40348ead0186017205bc03b12f101ce00b80d117a21174068873d1d3203f401d8f371d46183409582950be639e40398a2b01b202dc4fc80d7113d02de06180b7104a20ec44e8ead065a01a205bca2b1cf202dc06a80eb13ee01d41d289ee81b321644e180d7816e03ac06acd73017a32fa039c0d10e7a03f401d8ea30c1a18fc02f8083074a)) (q (ReplayFast.packedGroup 4 0x6c1fe80330076001401e8a2f009a29a42558f38807b011c028856700a500ee0238015009d00ce02c80150b5e00cc70e8e290a8e16d452d4033808e065402c80150b5e00fc00980050a1236a46d78d51091a019a010c71f0041007605d8015003a323c0658e1c803b005400e8e19019a0f3470e401d802a00f406383cd1c29004e02c80410066007402e8015002600bc1e6803199760212009c0150082017401f801d0316008c0c380590b5e18b43178013081630b40238ef50062087c111871a803b0174020801500b2007400b8461005d007601085e100d5004e02c8057003a061c01d8051002600842f0813d040607440358234803b004c01085e100d608da009c05d00820054023805900ae00ec02885af030e062c0108023194606240c28013045e08640ec85e1007e18bc7ad807102ae00740aa847e803b015400e804b1bfd004e00986d3079e00c202ac01d0096371c709808d1a4d014601f862d00da0082018c02500a2013c02d805514a100460088076801b003403140058062001202eceed0009016e006852280b30cdc0024057801a0a92029c00d0e69013e00681fa809b0034568404b801a2482023c90700090116770800480833a64002403f8c46001201cc61b000900de31f8004805b1864002402b8c120012013c63d0009) (q (ReplayFast.packedGroup 3 0xdc013800308c20012001c00f000627440038018800b000c00780308007004400380091e8a004401380370016000c0078005002602a461e82af0019002601b80270c5a002401a4011806e009c230400b800e00bc0fe8010800b00dc01380070016003c2308005005d000614a8000802700b4000400b805600e40078037031600a4024800b0085003e00f8000800b00dc01189d11d1a0602001c62d12a1000600b8001008a000a000c00700820004023844b000a003c00980251845003e225801d001e065402c8015008216bc0cb8005002638446d38c311aca384c08985b5111d0016010801d007e011c225800f00b2) (ReplayFast.packedGroup 1 0x170006001c01c85e1005611fc0028001005d001600180390bc2017c23e4003802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30744 : (runProg 6 (evenMask 217) (s30744,get4 s30744 0) p30744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4742,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R Z5512 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,Z6316,Z1857,Z1857⟩,⟨(R u57 Z3031 57),(R Z7692 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4877,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R Z5621 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6620,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3382⟩,⟨⟨(R u79 Z532 79),Z5034,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u84 Z1422 84),(R Z5806 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2458 46),Z6903,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3616⟩,⟨⟨(R Z703 u110 110),Z5358,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),Z6032,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7325,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R (R Z5530 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1951 102),Z6384,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7759 u28 28) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4900 u117 117) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5638,Z1223,Z1223⟩,⟨(R Z2239 u108 108),Z6717,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3437⟩,⟨⟨(R Z570 u28 28),(R (R Z5208 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u126 Z1544 126),(R Z5831 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6981,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z774,(R Z5407 u127 127),Z774,Z774⟩,⟨(R u106 Z1752 106),Z6104,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2836,(R Z7419 u108 108),Z2836,Z2836⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4817 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1992 7),Z6460,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z7791 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,(R (R Z4971 u29 29) u93 93),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),Z5680,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z6783 u28 28),Z2295,Z2295⟩,Z3500⟩,⟨⟨(R Z598 u108 108),Z5253,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1614,(R Z5851 u127 127),Z1614,Z1614⟩,⟨(R Z2611 u122 122),Z7061,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3742⟩,⟨⟨Z797,Z5435,Z797,Z797⟩,⟨Z1794,Z6180,Z1794,Z1794⟩,⟨Z2913,(R Z7508 u108 108),Z2913,Z2913⟩,Z4303⟩⟩,⟨⟨⟨Z159,Z4840,Z159,Z159⟩,⟨Z1108,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1108,Z1108⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6536 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3328⟩,⟨⟨(R u106 Z484 106),(R Z4990 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1360,Z5705,Z1360,Z1360⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z6844 u28 28) u108 108),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3550⟩,⟨⟨Z663,(R Z5312 u127 127),Z663,Z663⟩,⟨Z1655,Z5964,Z1655,Z1655⟩,⟨(R Z2663 u116 116),Z7227,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3808⟩,⟨⟨(R u65 Z856 65),(R Z5484 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1826 52),Z6248,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R (R Z5516 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6332,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z3046 121),(R Z7729 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4883,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,Z5626,Z1182,Z1182⟩,⟨Z2194,Z6644,Z2194,Z2194⟩,Z3388⟩,⟨⟨Z546,(R Z5038 u117 117),Z546,Z546⟩,⟨(R u84 Z1429 84),Z5817,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2472,Z6911,Z2472,Z2472⟩,Z3632⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5387,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z7338,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4790,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1008 84),(R (R Z5553 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1963 102),Z6408,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3197 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4931,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5644,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6732,Z2248,Z2248⟩,Z3446⟩,⟨⟨Z574,(R (R Z5222 u29 29) u93 93),Z574,Z574⟩,⟨Z1553,Z5835,Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z6994 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R Z779 u15 15),(R (R Z5418 u29 29) u93 93),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u102 Z1757 102),Z6120,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7446 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4821 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5569 u29 29) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z6476,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3315 u127 127),(R Z7808 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z454,(R (R (R Z4975 u29 29) u93 93) u117 117),Z454,Z454⟩,⟨Z1326,Z5688,Z1326,Z1326⟩,⟨(R u46 Z2304 46),(R Z6789 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3517⟩,⟨⟨(R Z621 u15 15),Z5278,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5856 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2620 52),(R Z7132 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3758⟩,⟨⟨Z811,Z5449,Z811,Z811⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6196 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2925 u116 116),(R Z7525 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4347⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4845 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1123,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6556 u28 28) u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3341⟩,⟨⟨Z493,Z4997,Z493,Z493⟩,⟨(R Z1365 u28 28),Z5790,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,Z6851,Z2406,Z2406⟩,Z3568⟩,⟨⟨(R Z673 u30 30),(R (R Z5328 u29 29) u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R u52 Z2668 52),(R Z7252 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3830⟩,⟨⟨Z873,Z5489,Z873,Z873⟩,⟨(R u52 Z1830 52),Z6264,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2960 121),(R Z7614 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4769,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1885,Z6352,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R (R Z7737 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4887,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1203 u20 20),Z5630,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,Z6664,Z2210,Z2210⟩,Z3417⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨(R u84 Z1435 84),(R Z5822 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2500,Z6926,Z2500,Z2500⟩,Z3641⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5395,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u102 Z1739 102),(R Z6064 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2825,(R Z7356 u28 28),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4796,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5557 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6424,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3208 126),Z7777,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4949,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R Z5652 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,Z6742,Z2252,Z2252⟩,Z3458⟩,⟨⟨Z583,(R (R Z5229 u29 29) u93 93),Z583,Z583⟩,⟨Z1571,(R Z5839 u117 117),Z1571,Z1571⟩,⟨(R Z2556 u117 117),Z7006,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3718⟩,⟨⟨Z784,(R (R Z5424 u29 29) u93 93),Z784,Z784⟩,⟨Z1770,Z6140,Z1770,Z1770⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z7453,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1079,Z1079⟩,⟨(R Z2052 u38 38),(R Z6496 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3320,(R Z7845 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z470 106),Z4979,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1337 u122 122),Z5693,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2332,(R Z6808 u28 28),Z2332,Z2332⟩,Z3527⟩,⟨⟨(R u79 Z629 79),(R Z5288 u117 117),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1638,Z5866,Z1638,Z1638⟩,⟨Z2652,(R Z7192 u28 28),Z2652,Z2652⟩,Z3764⟩,⟨⟨(R u65 Z840 65),Z5474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R Z2929 u116 116),(R Z7568 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4387 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4869,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1127,Z5591,Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6576,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355⟩,⟨⟨(R Z515 u15 15),Z5022,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1387,Z5794,Z1387,Z1387⟩,⟨(R Z2423 u15 15),Z6856,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3575⟩,⟨⟨Z684,(R (R (R Z5336 u29 29) u93 93) u117 117),Z684,Z684⟩,⟨(R u1 Z1677 1),Z5996,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2674 52),Z7262,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3840⟩,⟨⟨(R u84 Z891 84),Z5496,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 Z1834 52),(R Z6280 u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7639 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5526 u29 29) u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1895 u38 38),Z6368,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z3104,(R (R Z7744 u28 28) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z336 7),Z4892,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R Z5634 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2233,Z6688,Z2233,Z2233⟩,Z3425⟩,⟨⟨Z559,Z5048,Z559,Z559⟩,⟨Z1443,Z5826,Z1443,Z1443⟩,⟨(R Z2504 u110 110),(R Z6972 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3647⟩,⟨⟨(R u79 Z754 79),Z5400,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1746 106),Z6080,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2829,(R Z7379 u108 108),Z2829,Z2829⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4807,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5561 u29 29) u93 93),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6440,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7783 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4963,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),(R Z5676 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2262,Z6750,Z2262,Z2262⟩,Z3472⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5234 u29 29) u93 93) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1579 u15 15) u29 29),(R Z5846 u127 127),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7031 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3727⟩,⟨⟨(R u79 Z790 79),(R (R Z5428 u29 29) u93 93),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1788,Z6160,Z1788,Z1788⟩,⟨Z2888,Z7458,Z2888,Z2888⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2067 102),Z6512,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3324⟩,⟨⟨Z478,Z4986,Z478,Z478⟩,⟨Z1341,Z5699,Z1341,Z1341⟩,⟨(R Z2346 u110 110),(R Z6839 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3545⟩,⟨⟨Z653,(R Z5303 u117 117),Z653,Z653⟩,⟨Z1649,(R (R Z5871 u117 117) u127 127),Z1649,Z1649⟩,⟨Z2659,(R Z7205 u28 28),Z2659,Z2659⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5480 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z6232,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4873,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5597 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨Z522,Z5029,Z522,Z522⟩,⟨Z1391,Z5799,Z1391,Z1391⟩,⟨(R u79 Z2434 79),(R Z6865 u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3611⟩,⟨⟨Z695,Z5347,Z695,Z695⟩,⟨(R u65 Z1694 65),Z6012,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2683 52),(R Z7287 u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3860⟩,⟨⟨(R u84 Z902 84),(R Z5502 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u52 Z1838 52),Z6300,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z3021 57),(R Z7656 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z5513 u29 29) u93 93),Z915,Z915⟩,⟨(R (R Z1865 u108 108) u116 116),Z6320,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z3032 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4880,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1146 7),Z5623,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6628,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z535,(R Z5035 u127 127),Z535,Z535⟩,⟨(R u84 Z1425 84),(R Z5810 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2459,Z6905,Z2459,Z2459⟩,Z3617⟩,⟨⟨(R Z704 u110 110),(R Z5362 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),Z6036,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7328 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4783 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1954 102),Z6392,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7760 u28 28),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4901,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),Z5640,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2240 u108 108),Z6719,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3441⟩,⟨⟨(R Z571 u28 28),Z5210,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u126 Z1545 126),(R Z5832 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),(R Z6982 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3666⟩,⟨⟨Z775,Z5409,Z775,Z775⟩,⟨(R u106 Z1753 106),Z6108,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2837,(R Z7430 u108 108),Z2837,Z2837⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4818 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),(R (R Z5566 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),Z6464,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3304 126),(R Z7793 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z440,(R (R Z4972 u29 29) u93 93),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5681,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z6784,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3501⟩,⟨⟨Z599,(R Z5254 u117 117),Z599,Z599⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5852 u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7064 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3752⟩,⟨⟨Z800,Z5438,Z800,Z800⟩,⟨Z1799,Z6184,Z1799,Z1799⟩,⟨Z2914,(R Z7512 u28 28),Z2914,Z2914⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4841,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1114,Z1114⟩,⟨Z2083,(R Z6544 u28 28),Z2083,Z2083⟩,Z3333⟩,⟨⟨(R u106 Z485 106),Z4993,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1361,(R Z5706 u127 127),Z1361,Z1361⟩,⟨Z2401,(R Z6847 u28 28),Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u46 Z665 46),Z5321,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,⟨(R Z2664 u116 116),(R Z7244 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3809⟩,⟨⟨Z859,Z5485,Z859,Z859⟩,⟨Z1827,Z6252,Z1827,Z1827⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4747 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5517 u29 29) u93 93) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6336 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z3047 121),(R Z7734 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4884,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1184,Z5627,Z1184,Z1184⟩,⟨Z2196,Z6652,Z2196,Z2196⟩,Z3390⟩,⟨⟨Z547,Z5039,Z547,Z547⟩,⟨Z1430,Z5818,Z1430,Z1430⟩,⟨(R Z2479 u64 64),Z6919,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3633⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5391,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6052,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7339 u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4792,Z35,Z35⟩,⟨(R u84 Z1010 84),(R (R Z5554 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1966 102),(R Z6412 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z3199 126),Z7769,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,Z4934,Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z5647 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2249,Z6733,Z2249,Z2249⟩,Z3447⟩,⟨⟨Z575,(R (R Z5223 u29 29) u93 93),Z575,Z575⟩,⟨Z1558,(R Z5836 u127 127),Z1558,Z1558⟩,⟨(R u121 Z2542 121),(R Z6996 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3692⟩,⟨⟨(R Z780 u15 15),(R (R Z5419 u29 29) u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u106 Z1758 106),Z6124,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7448 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5570 u29 29) u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2030,(R Z6480 u108 108),Z2030,Z2030⟩,⟨Z3317,(R Z7823 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z461,(R (R Z4976 u29 29) u93 93),Z461,Z461⟩,⟨Z1328,Z5690,Z1328,Z1328⟩,⟨Z2306,Z6794,Z2306,Z2306⟩,Z3519⟩,⟨⟨(R (R Z623 u15 15) u29 29),Z5283,(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),(R (R Z7133 u28 28) u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),Z5452,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u67 67),Z6200,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2926 u116 116),(R Z7526 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4359⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4847,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1124,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1124,Z1124⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6560 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3351⟩,⟨⟨Z503,Z4999,Z503,Z503⟩,⟨Z1372,Z5791,Z1372,Z1372⟩,⟨Z2407,(R Z6852 u108 108),Z2407,Z2407⟩,Z3570⟩,⟨⟨Z679,(R (R Z5332 u29 29) u93 93),Z679,Z679⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2669 52),(R (R Z7253 u28 28) u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3833⟩,⟨⟨Z882,(R Z5490 u117 117),Z882,Z882⟩,⟨Z1831,Z6268,Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z7615,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4770 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R (R Z5523 u29 29) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1888,Z6356,Z1888,Z1888⟩,⟨(R u121 Z3060 121),(R Z7740 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4888 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1204 u20 20),(R Z5631 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2212,Z6672,Z2212,Z2212⟩,Z3420⟩,⟨⟨Z553,(R Z5043 u117 117),Z553,Z553⟩,⟨(R u84 Z1437 84),Z5823,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6949 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3642⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5396 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u106 Z1740 106),Z6068,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2826,(R (R Z7358 u28 28) u108 108),Z2826,Z2826⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4799 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5558 u29 29) u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6428,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7778 u108 108),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4951 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5672,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,(R Z6744 u108 108),Z2259,Z2259⟩,Z3469⟩,⟨⟨Z586,(R (R Z5230 u29 29) u93 93),Z586,Z586⟩,⟨(R (R Z1574 u15 15) u29 29),Z5840,(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨Z2560,Z7016,Z2560,Z2560⟩,Z3719⟩,⟨⟨(R u79 Z785 79),(R (R Z5425 u29 29) u93 93),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1771,Z6144,Z1771,Z1771⟩,⟨Z2878,Z7455,Z2878,Z2878⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5574 u29 29) u93 93),Z1082,Z1082⟩,⟨(R Z2053 u38 38),Z6500,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3321⟩,⟨⟨(R u106 Z473 106),Z4982,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1338 u122 122),Z5695,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2342 u110 110),Z6818,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3528⟩,⟨⟨Z632,Z5290,Z632,Z632⟩,⟨Z1643,(R Z5867 u127 127),Z1643,Z1643⟩,⟨Z2656,(R Z7198 u108 108),Z2656,Z2656⟩,Z3776⟩,⟨⟨(R u65 Z843 65),Z5475,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z6216,Z1819,Z1819⟩,⟨(R Z2930 u116 116),(R Z7578 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4870,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5593,Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨(R Z516 u15 15),Z5023,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1388,(R Z5795 u127 127),Z1388,Z1388⟩,⟨(R Z2425 u15 15),Z6858,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3579⟩,⟨⟨Z686,(R (R Z5338 u29 29) u93 93),Z686,Z686⟩,⟨(R u1 Z1678 1),Z6000,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2677 52),(R Z7274 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3854⟩,⟨⟨(R u84 Z892 84),Z5497,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u52 Z1835 52),Z6284,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z3018,(R Z7646 u28 28),Z3018,Z3018⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R (R Z5527 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6372,Z1897,Z1897⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7749 u28 28),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4893 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u20 20),Z5635,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2236 u108 108),(R Z6692 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3427⟩,⟨⟨Z561,(R Z5052 u117 117),Z561,Z561⟩,⟨(R u126 Z1539 126),(R Z5827 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6973,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3649⟩,⟨⟨Z758,(R Z5402 u127 127),Z758,Z758⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6084,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2830,Z7387,Z2830,Z2830⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4808,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z6448,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7787 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4966 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5677,Z1288,Z1288⟩,⟨(R Z2264 u42 42),Z6753,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3475⟩,⟨⟨(R Z595 u108 108),Z5235,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u79 Z1585 79),(R Z5847 u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7038,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3729⟩,⟨⟨(R u79 Z791 79),(R (R Z5429 u29 29) u93 93),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1789,Z6168,Z1789,Z1789⟩,⟨(R u52 Z2897 52),Z7469,(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5578 u29 29) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2068 102),Z6516,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3325⟩,⟨⟨(R u106 Z479 106),(R Z4987 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1353,Z5700,Z1353,Z1353⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6840 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3546⟩,⟨⟨Z654,(R Z5307 u117 117),Z654,Z654⟩,⟨Z1652,(R Z5872 u127 127),Z1652,Z1652⟩,⟨(R Z2660 u116 116),(R Z7211 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3800⟩,⟨⟨(R u65 Z851 65),Z5481,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z6236,Z1823,Z1823⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R u7 Z1139 7),Z5617,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),Z6600,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3375⟩,⟨⟨(R u79 Z525 79),Z5030,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1392,Z5800,Z1392,Z1392⟩,⟨(R u79 Z2440 79),(R Z6874 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3613⟩,⟨⟨(R Z700 u110 110),Z5350,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R Z6016 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7289 u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3861⟩,⟨⟨(R u84 Z903 84),(R (R Z5505 u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1845,Z6304,Z1845,Z1845⟩,⟨(R u57 Z3022 57),Z7657,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4671 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4744,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5514 u29 29) u93 93),Z917,Z917⟩,⟨(R Z1866 u108 108),Z6324,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3033 57),Z7699,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 Z293 102),Z4881,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),(R Z5624 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6632,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R u79 Z538 79),Z5036,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1426,(R Z5815 u127 127),Z1426,Z1426⟩,⟨Z2461,Z6906,Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5383,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),(R Z7333 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4785 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R (R Z5551 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1957 102),Z6400,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4925,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5642 u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2241,Z6720,Z2241,Z2241⟩,Z3443⟩,⟨⟨(R Z572 u28 28),Z5214,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1546 126),(R Z5833 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2525 57),(R Z6988 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩,⟨⟨Z776,Z5415,Z776,Z776⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6112,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2839,Z7431,Z2839,Z2839⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4819 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5567 u29 29) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1995 7),Z6468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),Z7798,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z443,(R (R Z4973 u29 29) u93 93),Z443,Z443⟩,⟨Z1317,Z5682,Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z6786,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3503⟩,⟨⟨Z606,(R Z5257 u127 127),Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5854,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7078 u108 108),Z2613,Z2613⟩,Z3754⟩,⟨⟨Z803,Z5445,Z803,Z803⟩,⟨Z1805,Z6188,Z1805,Z1805⟩,⟨Z2920,(R Z7518 u108 108),Z2920,Z2920⟩,Z4319⟩⟩,⟨⟨⟨Z163,Z4842,Z163,Z163⟩,⟨Z1116,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z6548 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨(R u106 Z486 106),Z4995,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1363 u28 28),(R Z5707 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z6848,Z2402,Z2402⟩,Z3564⟩,⟨⟨(R u46 Z667 46),Z5325,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1657,Z5972,Z1657,Z1657⟩,⟨Z2665,(R Z7248 u28 28),Z2665,Z2665⟩,Z3823⟩,⟨⟨Z864,(R Z5487 u127 127),Z864,Z864⟩,⟨(R u52 Z1828 52),(R Z6256 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2958 121),Z7598,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4748,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z942 u20 20),(R (R Z5518 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6340,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z3048 121),(R Z7735 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4885 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1196,(R Z5628 u117 117),Z1196,Z1196⟩,⟨Z2198,Z6656,Z2198,Z2198⟩,Z3413⟩,⟨⟨Z548,Z5040,Z548,Z548⟩,⟨(R u84 Z1431 84),Z5820,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2488,Z6920,Z2488,Z2488⟩,Z3635⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5392,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1736 u42 42),Z6056,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2816 126),Z7340,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6416,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z3201 126),Z7771,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4943,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2250,(R Z6738 u28 28),Z2250,Z2250⟩,Z3452⟩,⟨⟨Z577,(R (R Z5227 u29 29) u93 93),Z577,Z577⟩,⟨Z1560,(R Z5837 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R Z782 u15 15),(R (R Z5422 u29 29) u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z7449 u28 28) u108 108),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4823 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1076,Z1076⟩,⟨Z2035,Z6484,Z2035,Z2035⟩,⟨Z3318,(R Z7829 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4977 u29 29) u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1331,Z5691,Z1331,Z1331⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,Z3521⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5284 u127 127),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1635,(R Z5861 u127 127),Z1635,Z1635⟩,⟨Z2632,(R Z7154 u108 108),Z2632,Z2632⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R Z5453 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6204,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2927 u116 116),(R (R Z7527 u28 28) u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4848 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1125,Z5589,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6568 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3352⟩,⟨⟨Z509,Z5000,Z509,Z509⟩,⟨Z1373,(R Z5792 u117 117),Z1373,Z1373⟩,⟨Z2413,Z6853,Z2413,Z2413⟩,Z3572⟩,⟨⟨Z680,(R (R Z5333 u29 29) u93 93),Z680,Z680⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2671 52),Z7258,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3835⟩,⟨⟨Z884,Z5491,Z884,Z884⟩,⟨(R u52 Z1832 52),Z6272,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2962 121),Z7631,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4621⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4771,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R (R Z5524 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z6360,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R Z7741 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4889,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1205 u20 20),Z5632,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,(R Z6676 u108 108),Z2213,Z2213⟩,Z3422⟩,⟨⟨Z555,Z5044,Z555,Z555⟩,⟨(R u84 Z1438 84),(R Z5824 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6955 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3644⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5397,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6072,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2827,Z7364,Z2827,Z2827⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5559 u29 29) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6432,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z3231,Z7779,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4952 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5673,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2260,Z6745,Z2260,Z2260⟩,Z3470⟩,⟨⟨Z589,(R (R (R Z5231 u29 29) u93 93) u117 117),Z589,Z589⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z5842 u127 127),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨(R u52 Z2564 52),(R Z7018 u108 108),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3722⟩,⟨⟨(R u79 Z787 79),(R (R Z5426 u29 29) u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1773,Z6148,Z1773,Z1773⟩,⟨(R u52 Z2884 52),Z7456,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4259 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5575 u29 29) u93 93),Z1088,Z1088⟩,⟨(R Z2054 u38 38),Z6504,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3322⟩,⟨⟨(R u106 Z476 106),Z4983,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1339 u122 122),Z5696,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2344 u110 110),(R Z6819 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3530⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5295,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1644,(R Z5868 u127 127),Z1644,Z1644⟩,⟨Z2657,Z7203,Z2657,Z2657⟩,Z3778⟩,⟨⟨(R u65 Z845 65),Z5478,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z6220 u108 108),Z1820,Z1820⟩,⟨(R u57 Z2941 57),(R Z7588 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4871,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5594 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6584,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359⟩,⟨⟨(R Z518 u15 15),Z5026,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1389,Z5796,Z1389,Z1389⟩,⟨(R Z2427 u15 15),(R Z6859 u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3609⟩,⟨⟨Z689,Z5340,Z689,Z689⟩,⟨(R u65 Z1689 65),Z6004,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2678 52),Z7277,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3858⟩,⟨⟨(R u84 Z894 84),(R Z5498 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,Z6292,Z1836,Z1836⟩,⟨(R u57 Z3019 57),(R (R Z7648 u28 28) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1902 102),Z6376,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7750 u28 28) u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4895,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z5636,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2237 u108 108),(R Z6700 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3428⟩,⟨⟨Z564,Z5054,Z564,Z564⟩,⟨(R u126 Z1541 126),(R Z5828 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6978 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨Z770,Z5403,Z770,Z770⟩,⟨(R u102 Z1750 102),Z6092,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2831,(R Z7392 u108 108),Z2831,Z2831⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4813 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),(R (R Z5563 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),Z6452,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3301 126),Z7788,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4967 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5678,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u42 42),(R Z6754 u28 28),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3491⟩,⟨⟨(R Z596 u108 108),Z5239,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5849 u117 117) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7043 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3732⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1790,Z6172,Z1790,Z1790⟩,⟨Z2907,(R Z7491 u28 28),Z2907,Z2907⟩,Z4291⟩⟩,⟨⟨⟨Z141,Z4835,Z141,Z141⟩,⟨Z1103,(R (R Z5579 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u102 Z2070 102),Z6524,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3326⟩,⟨⟨(R u106 Z481 106),Z4988,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1355,(R Z5701 u127 127),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6841 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3547⟩,⟨⟨(R u46 Z656 46),(R (R Z5309 u117 117) u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1653,Z5956,Z1653,Z1653⟩,⟨(R Z2661 u116 116),(R Z7217 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3803⟩,⟨⟨(R u65 Z853 65),Z5482,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1824 52),Z6240,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2954 121),(R Z7592 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4875 u127 127),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5618,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6604,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3376⟩,⟨⟨(R u79 Z526 79),Z5031,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1393,(R Z5801 u127 127),Z1393,Z1393⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6878 u108 108),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3614⟩,⟨⟨(R Z701 u110 110),Z5354,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),Z6020,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7301,Z2735,Z2735⟩,Z3863⟩,⟨⟨(R u84 Z904 84),(R Z5508 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1848,Z6308,Z1848,Z1848⟩,⟨(R u57 Z3029 57),Z7672,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4737 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4745,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R Z5515 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1867 u116 116),Z6328,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3034 57),(R Z7723 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4882 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1149 7),Z5625,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6636,Z2189,Z2189⟩,Z3386⟩,⟨⟨(R Z543 u67 67),Z5037,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1428 84),(R Z5816 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2463,(R Z6907 u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5384,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1706,Z6044,Z1706,Z1706⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7334,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),(R (R Z5552 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1962 102),Z6404,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z3195 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4928,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5643 u117 117),Z1235,Z1235⟩,⟨Z2247,Z6731,Z2247,Z2247⟩,Z3445⟩,⟨⟨Z573,Z5220,Z573,Z573⟩,⟨(R Z1547 u93 93),(R (R Z5834 u117 117) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2535 121),(R Z6992 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨Z777,(R Z5417 u127 127),Z777,Z777⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6116,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2850,(R Z7444 u28 28),Z2850,Z2850⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4820 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z6472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z7799 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z452,(R (R Z4974 u29 29) u93 93),Z452,Z452⟩,⟨Z1320,Z5687,Z1320,Z1320⟩,⟨(R u46 Z2300 46),Z6788,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3505⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5277,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2619 52),(R Z7097 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3756⟩,⟨⟨(R Z810 u72 72),Z5447,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6192,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2924,(R Z7522 u28 28),Z2924,Z2924⟩,Z4343⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4843,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,(R (R Z5584 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R Z6552 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3339⟩,⟨⟨Z487,Z4996,Z487,Z487⟩,⟨(R Z1364 u28 28),Z5789,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z6849,Z2404,Z2404⟩,Z3566⟩,⟨⟨(R u46 Z670 46),(R (R Z5327 u29 29) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1658,Z5976,Z1658,Z1658⟩,⟨(R u52 Z2667 52),(R Z7251 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3824⟩,⟨⟨Z869,Z5488,Z869,Z869⟩,⟨Z1829,Z6260,Z1829,Z1829⟩,⟨(R u121 Z2959 121),Z7604,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4750 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R (R Z5519 u29 29) u93 93),Z943,Z943⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨(R u121 Z3058 121),(R Z7736 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4886,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,Z5629,Z1197,Z1197⟩,⟨Z2207,(R Z6660 u108 108),Z2207,Z2207⟩,Z3415⟩,⟨⟨Z550,(R Z5041 u127 127),Z550,Z550⟩,⟨(R u84 Z1434 84),Z5821,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2489,Z6923,Z2489,Z2489⟩,Z3637⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5394,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6060,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7353 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5556 u29 29) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6420,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z3203 126),(R Z7772 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4946,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5651 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2251,Z6741,Z2251,Z2251⟩,Z3454⟩,⟨⟨Z580,(R (R Z5228 u29 29) u93 93),Z580,Z580⟩,⟨Z1562,Z5838,Z1562,Z1562⟩,⟨(R u121 Z2548 121),Z7003,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R Z783 u15 15),(R (R Z5423 u29 29) u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1767,Z6136,Z1767,Z1767⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7452 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4824 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5572 u29 29) u93 93),Z1077,Z1077⟩,⟨Z2036,Z6492,Z2036,Z2036⟩,⟨Z3319,Z7831,Z3319,Z3319⟩⟩,⟨⟨Z467,(R (R (R Z4978 u29 29) u93 93) u127 127),Z467,Z467⟩,⟨(R Z1336 u122 122),(R Z5692 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2321 u61 61),(R Z6802 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨(R u79 Z626 79),Z5286,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1637,(R Z5864 u117 117),Z1637,Z1637⟩,⟨Z2651,(R Z7178 u28 28),Z2651,Z2651⟩,Z3763⟩,⟨⟨(R u1 Z823 1),Z5473,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6208,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2928,(R Z7530 u28 28),Z2928,Z2928⟩,(R (R Z4375 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4868,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1126,Z5590,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6572,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3353⟩,⟨⟨(R Z514 u15 15),(R Z5001 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1384,Z5793,Z1384,Z1384⟩,⟨Z2418,Z6855,Z2418,Z2418⟩,Z3574⟩,⟨⟨Z683,(R (R Z5334 u29 29) u93 93),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2672 52),(R Z7261 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3837⟩,⟨⟨(R Z887 u20 20),Z5494,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z6276,Z1833,Z1833⟩,⟨(R u121 Z2963 121),(R Z7633 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4772,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5525 u29 29) u93 93),Z958,Z958⟩,⟨(R Z1894 u38 38),(R Z6364 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7743 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4891,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,Z5633,Z1206,Z1206⟩,⟨Z2214,Z6680,Z2214,Z2214⟩,Z3424⟩,⟨⟨Z557,(R Z5046 u127 127),Z557,Z557⟩,⟨(R u84 Z1440 84),Z5825,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6961 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5398,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u102 Z1744 102),Z6076,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2828,Z7367,Z2828,Z2828⟩,Z3991⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5560 u29 29) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z6436 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7781,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4960,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5674,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6749,Z2261,Z2261⟩,Z3471⟩,⟨⟨Z593,(R (R Z5233 u29 29) u93 93),Z593,Z593⟩,⟨(R Z1578 u15 15),Z5844,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u52 Z2576 52),Z7024,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3725⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1787,Z6152,Z1787,Z1787⟩,⟨(R u52 Z2885 52),(R Z7457 u108 108),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4267⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5576 u29 29) u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,Z6508,Z2055,Z2055⟩,Z3323⟩,⟨⟨Z477,Z4985,Z477,Z477⟩,⟨(R Z1340 u122 122),(R Z5697 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2345 u110 110),(R Z6835 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3531⟩,⟨⟨Z652,Z5296,Z652,Z652⟩,⟨Z1646,(R Z5869 u117 117),Z1646,Z1646⟩,⟨Z2658,Z7204,Z2658,Z2658⟩,Z3780⟩,⟨⟨(R u65 Z847 65),Z5479,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1821 52),Z6224,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4401 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4872 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5596,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z6588 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R Z519 u15 15),(R Z5028 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1390,Z5797,Z1390,Z1390⟩,⟨Z2428,Z6864,Z2428,Z2428⟩,Z3610⟩,⟨⟨Z690,Z5346,Z690,Z690⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2680 52),(R Z7283 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3859⟩,⟨⟨(R u84 Z901 84),Z5500,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 Z1837 52),Z6296,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z3020 57),(R Z7649 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4779,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R (R Z5529 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6380,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7753 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4897 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z5637 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2238 u108 108),Z6708,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3430⟩,⟨⟨(R Z569 u28 28),Z5206,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1542 126),Z5829,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2512 57),Z6979,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z771,Z5405,Z771,Z771⟩,⟨(R u102 Z1751 102),Z6100,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2833,(R Z7413 u28 28),Z2833,Z2833⟩,Z4039⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4814 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5564 u29 29) u93 93),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z6456 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),Z7790,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4970 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5679 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2268 u42 42),(R Z6760 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3498⟩,⟨⟨(R Z597 u108 108),Z5245,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1606,Z5850,Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7049 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3739⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,⟨Z1791,Z6176,Z1791,Z1791⟩,⟨Z2912,(R Z7502 u28 28),Z2912,Z2912⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z156,(R Z4837 u127 127),Z156,Z156⟩,⟨Z1105,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1105,Z1105⟩,⟨Z2073,Z6532,Z2073,Z2073⟩,Z3327⟩,⟨⟨(R u106 Z482 106),Z4989,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1358,(R Z5703 u117 117),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6843 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3548⟩,⟨⟨Z657,Z5310,Z657,Z657⟩,⟨Z1654,Z5960,Z1654,Z1654⟩,⟨(R Z2662 u116 116),Z7220,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3806⟩,⟨⟨(R u65 Z854 65),Z5483,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨(R u121 Z2955 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4876,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),Z5619,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6612,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3378⟩,⟨⟨Z529,Z5033,Z529,Z529⟩,⟨Z1421,Z5804,Z1421,Z1421⟩,⟨Z2454,Z6901,Z2454,Z2454⟩,Z3615⟩,⟨⟨(R Z702 u110 110),Z5356,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),Z6028,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩,⟨⟨(R u84 Z905 84),(R (R Z5509 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1851,(R Z6312 u28 28),Z1851,Z1851⟩,⟨(R u57 Z3030 57),(R Z7688 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30744 ok30744)
