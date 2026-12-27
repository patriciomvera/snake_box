import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s39843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 765702103586127908) (lf 57349)) (node (lf 10625612834976808796176) (lf 1144000075715149852) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 1144030862041055284) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143526567) (lf 747685507328426016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9740205152083120300038) (lf 3441023) (lf 999895881279586352) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 123151745122344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 9371927874227233570870) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 7113900043) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 136347495612456) (lf 105564995960976) (lf 105564995960976)) (node (lf 117112082825364) (lf 1144024264971305032) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 14564139145) (lf 15436144742) (lf 14564139145) (lf 14564139145)) (node (lf 11732696719620923899934) (lf 1035944469373550636) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 105785658228184424395685918) (lf 9150593983432754987092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 828753600967917590) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3375461) (lf 891802893152731172) (lf 1597573)) (node (lf 1335331) (lf 819740901202378780) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 1117015860944044084) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500754985) (lf 6124985639985762959368) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 80999653353768227677749252) (lf 85764859985927) (lf 111063023288394) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 7113965608) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 116561118134336) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 909828288926007304) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 126453166161972) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 139646433263656) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 119860995244116) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 936849886958714892) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 123154362794070) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 1035951066443415596) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690051105) (lf 1144034160575987798) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506485) (lf 118757322981398) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 909828290939273254) (lf 4630585349)) (node (lf 1351717) (lf 126454307012636) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023300) (lf 900819986804178998) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324327) (lf 6125012661583527231496) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 100064618266664) (lf 1071961172301643838) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 981890277923356712) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 105559827857472) (lf 15101206673) (lf 15101206673)) (node (lf 206716307144808) (lf 7674737322161552801800) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14295408773) (lf 900825483422728203) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 12214255660) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584816600607743361050) (lf 126458467762266) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 87971467575444) (lf 1144037459715145824) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115221553312) (lf 1008906378532012084) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 9150593986731289870426) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 101165405372442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 972891879862042662) (lf 13221798021)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 954863183272247350) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958065) (lf 6125057697579801018376) (lf 1958065) (lf 1958065))) (node (node (lf 1187857) (lf 126452897726504) (lf 8781650087062056714310) (lf 1187857)) (node (lf 12819226791) (lf 14630469672) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 119860189937736) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563860629) (lf 1008916276754251848) (lf 14563860629) (lf 14563860629)) (node (lf 12819259563) (lf 109957874253868) (lf 12819259563) (lf 12819259563)) (node (lf 12839366271999406669852) (lf 16643981418) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3211553) (lf 882786897804951572) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 10469310492) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1035937872303685684) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 1117015860944126048) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342667) (lf 7305766425083811184672) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 882806693040783396) (lf 548869)) (node (lf 123705863954589) (lf 954848888547082268) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 7114244148) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 101166210834470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900799099506311300) (lf 85770966892555) (lf 891820490707484740) (lf 900799099506311300)) (node (lf 22542605918217) (lf 136347495268392) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 109960223064116) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 1035947767908483112) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 9150566955237920948296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 828750301761896460) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 16644104312) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575607) (lf 119852807929900) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195679) (lf 1117009263874310228) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 747680008495218710) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3506533) (lf 999917875538673700) (lf 1597575)) (node (lf 3422871587) (lf 105563585773596) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 136347495727156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731139051561) (lf 7305577260705321746440) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 702640716170477700) (lf 900805696441352220) (lf 122060287705182) (lf 702640716170477700)) (node (lf 11745452195) (lf 954863182198259752) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 12885721152) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 101164197412872) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 864791193073483830) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 139646433312808) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950553) (lf 14227947604) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 882782499758440460) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 139646433148939) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028272) (lf 126450683117612) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348640) (lf 1144037459110920278) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424567) (lf 828750302701420570) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 101166210678822) (lf 2483200005)) (node (lf 29140078370853) (lf 8043735265026314502172) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 900819988146356278) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 7674539163777948139528) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 109960223064104) (lf 972891881875308612) (lf 1433745)) (node (lf 4228243499) (lf 1116998268757737512) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 136905708208312) (lf 8781541966586139164680) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 47832446984211) (lf 105562176667712) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 1008906378532012076) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 15033204832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 972867689397911572) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 136348770959460) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 1116992771199516724) (lf 5570601027) (lf 5570601027)) (node (lf 6778806307) (lf 1117012562409193562) (lf 6778806307) (lf 6778806307)) (node (lf 3211591) (lf 7305649331493499338784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3187075) (lf 999890383721447462) (lf 188423)) (node (lf 56628540153895) (lf 9150593952646429409308) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175256455500754599946) (lf 9371900852629469298742) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 7305649318299359805448) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 139647037456424) (lf 122060287049822) (lf 5435957261)) (node (lf 1450033) (lf 868392) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 13422641224) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204243271902) (lf 828743704692031500) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12416376969) (lf 1035937874786959432) (lf 12416376969) (lf 12416376969)) (node (lf 12752142506) (lf 704556) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701915) (lf 116554944135252) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 891794097059708948) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 55530236715075) (lf 15033172020) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273482311) (lf 136347495776356) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260753) (lf 8191246169420499304480) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 101166076461092) (lf 286739)) (node (lf 15100813469) (lf 85768618278940) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 119853479051316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 6124949611188743929864) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 352267) (lf 109960223064075) (lf 107764488405060) (lf 352267)) (node (lf 57727112241161) (lf 109955995041832) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448523) (lf 1116992771199893558) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 828759097586614280) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 9060401204) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 123152013983784) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1008916274808094792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 972867688861040652) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 116557292945492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117047) (lf 139646433148972) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 9371981933915436531796) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 101165136936982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424615) (lf 828755801064947750) (lf 1335443)) (node (lf 12013838499) (lf 109961632350236) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 139646433312820) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757233557544) (lf 666607518621007880) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 85771370446980) (lf 1035913685262712860) (lf 972885284402790462) (lf 85771370446980)) (node (lf 24741897609229) (lf 100062269456424) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791076880) (lf 139650862661696) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114783975) (lf 8191210127429340741640) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 100064618528822) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503480342) (lf 116553870114860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189267) (lf 15033172054) (lf 52233044189267) (lf 52233044189267)) (node (lf 3293455) (lf 999917873928060940) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521685) (lf 1117012563415990362) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691389105) (lf 136347495776300) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 139646433263702) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244351) (lf 828752501724708890) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 8191210143922015158310) (lf 10000343173)) (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125705) (lf 123157516910646) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538181550126) (lf 6125039683181291503624) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 116557292929064) (lf 1071975471724216388) (lf 1695883)) (node (lf 7449600047) (lf 1008916274136809512) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 1035933474257403968) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 999917873659625480) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044239291965446) (lf 1035933476472012864) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1144014369366392876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410617757850) (lf 139653010145376) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 972868788909555732) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 1144040758250029158) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 105559827677236) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 1117012562409242714) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3416479) (lf 101166479114282) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 1144000075715657756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1035927976699150390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 738665112659066888) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 3490021387) (lf 3288604689) (lf 3288604689)) (node (lf 26941055115281) (lf 981901273039798312) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726246480931749908) (lf 954873078876897352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1148553160883421374) (lf 7453151215494289850380) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416458901) (lf 14228185172) (lf 12416458901) (lf 12416458901)) (node (lf 104465551409306) (lf 15435874348) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690001951) (lf 981901273710936148) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 118757188763668) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 1144000075715117084) (lf 14966579351) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 16643981364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365639) (lf 675614719150833672) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391829) (lf 999887085186564128) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 972885282657959972) (lf 1106053)) (node (lf 12953329809) (lf 8043600157037493141532) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1144034160575987764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 972854494452875272) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 136348502523915) (lf 999907981276201030) (lf 1400971)) (node (lf 57727649128457) (lf 119852807651368) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 1144014369366818870) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 972874285662470152) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 119856096297012) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 1144037459110920232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622493385) (lf 1144024264971419720) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 972870987395973132) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 1035944471588290644) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 119853881704492) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161129118) (lf 1008926169741606998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 8191246163922941165590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3359083) (lf 792724800862027814) (lf 1089541)) (node (lf 15235080355) (lf 10469687324) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 864791190724673590) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355992209000575549482) (lf 7305586267904576503816) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 647185) (lf 1144000076319801372) (lf 8781541996272953114686) (lf 647185)) (node (lf 1351104630041640972) (lf 1144014369366392872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206735) (lf 954868681233039424) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 972885280778911752) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 1116992772206690358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 6711312428) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 16643981398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 1035951068658057312) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624272048) (lf 12214255668) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062288) (lf 1144050653250650198) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375425) (lf 882806692369694746) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7674737338654227218470) (lf 11074117765)) (node (lf 11074289796) (lf 8265123215508996046876) (lf 11074289796) (lf 11074289796)) (node (lf 119311039013001) (lf 136351656640566) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718415) (lf 7674566185375712411656) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433759) (lf 123154362794024) (lf 999917877820375110) (lf 1433759)) (node (lf 16040468655) (lf 1117002666804314152) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1035933474525855808) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 1071931485487693832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985488019) (lf 13422878792) (lf 100615985488019) (lf 100615985488019)) (node (lf 136902151184567) (lf 105560230330412) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 17046683748) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 85765396955164) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 109956934729780) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 123152416669792) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7305676353091263610912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 891809490222497840) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 360488) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 981884781036519478) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 7010510420318724866056) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 6711246855) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1117009263874179112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 981894675970048072) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 666609717644263436) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 15033524320) (lf 14564139157) (lf 14564139157)) (node (lf 69823350956087) (lf 116554004594732) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 9371927890719907987540) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 972865490508840982) (lf 3522857) (lf 3522857))) (node (node (lf 53328528793629) (lf 954848888547016732) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561655931074) (lf 1008922871206674484) (lf 116561655931074) (lf 116561655931074)) (node (lf 108203214782563847118798886) (lf 891789700288266252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 972868789983297572) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 828759099465662500) (lf 90117)) (node (lf 10625756950164884652048) (lf 819740897712701468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561655931012) (lf 119852807929908) (lf 116561655931012) (lf 116561655931012)) (node (lf 127008828350631) (lf 118757994225696) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731907717) (lf 3473791) (lf 891817192172601406) (lf 9731907717)) (node (lf 1035927981531652230) (lf 6711246888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 1008906378800791606) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 972868788104249352) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 136348770959404) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 139646433148968) (lf 1466419) (lf 1466419)) (node (lf 118761551593620) (lf 8265123239698251857992) (lf 118761551593620) (lf 118761551593620)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 828750302433935496) (lf 15435874315) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732696719620923834398) (lf 116555346772012) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658223678075989245982) (lf 9371954912317672259668) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326251) (lf 7305658333195195957270) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3391845) (lf 972888581192892452) (lf 1138823)) (node (lf 2617548835) (lf 9150404801462079504412) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1144037459110920244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 6493920521460625080328) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9887580933094851559428) (lf 85770967089180) (lf 118761215950928) (lf 9887580933094851559428)) (node (lf 10994466657705893576714) (lf 136347495333928) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 12885606464) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 936849886690279432) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 136348502523956) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680279) (lf 1117019159478976552) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 123159530176596) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 118759604977676) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 126452897726550) (lf 14698111123) (lf 14698111123)) (node (lf 9371810785588483047582) (lf 123152416636972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332689952801) (lf 123152013983830) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 1071975468637208598) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 936849888703545382) (lf 1409392645)) (node (lf 29139809902627) (lf 10469851164) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101532526851584983048) (lf 8265042165009354391606) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 61030076833839) (lf 828747002958528520) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 100059182333963) (lf 7674737355146901635140) (lf 1187979)) (node (lf 4228259887) (lf 1008911876090232872) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 1035933474257289280) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775325369) (lf 972886380290555912) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 12885426183) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 954863182198259756) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 14630600794) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 8191075026037589147668) (lf 3277079) (lf 3277079))) (node (node (lf 87971467575436) (lf 126453166162020) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 100062269456436) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 9371954915616207143002) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 999917874867585050) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 936839988938145830) (lf 7231862348606289805445)) (node (lf 30239321546787) (lf 1008892085149630492) (lf 30239321546787) (lf 30239321546787)) (node (lf 972891882211819656) (lf 8486457137089800208438) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040730801) (lf 6493992579054663139336) (lf 16040730801) (lf 16040730801))) (node (node (lf 1140957193) (lf 126453166161960) (lf 999917878088810570) (lf 1140957193)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 123158724870216) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 6124985642184786214924) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805764233) (lf 109960223293512) (lf 10805764233) (lf 10805764233)) (node (lf 12819259547) (lf 1035937872303685676) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 17046683754) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7674737328758622568468) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 954848888546983964) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 14227767348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 1144037459111002208) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178833) (lf 7305793446681575456800) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 891813892295540772) (lf 155659)) (node (lf 15100813471) (lf 85767678754844) (lf 15100813471) (lf 15100813471)) (node (lf 56630687899719) (lf 136347495612468) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 14497022075) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 9060122635) (lf 936856486981271620) (lf 1138699)) (node (lf 57727112241189) (lf 139646432804904) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 9371954895824997842998) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 7231889363602151653384) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 1105972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405347) (lf 119853881704488) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 9371927884122838220872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320429704) (lf 16644137080) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575599) (lf 123151745466412) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 1144030862041186388) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 882806692101259286) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3539301) (lf 118758262505508) (lf 1204363)) (node (lf 6644097059) (lf 7822284264148849655836) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 139646433263668) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 7674512142180183867400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 702640716170477700) (lf 954848891969896476) (lf 14497022056) (lf 702640716170477700)) (node (lf 95668988559498) (lf 100061329932328) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 126456722931776) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 7231979435594699227144) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 100059182432300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 136353669906516) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 7674737324360576057356) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 119856096378970) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028256) (lf 7114358828) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600452128) (lf 126450683117654) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473719) (lf 7010483408616565243930) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 1071957877524906022) (lf 4630683653)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 972862191034384392) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 109960491499560) (lf 936856481612562500) (lf 1695889)) (node (lf 7449468971) (lf 1144019866924613672) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 1008911876358930496) (lf 5704933443) (lf 5704933443)) (node (lf 16711876792) (lf 909801898499457032) (lf 16711876792) (lf 16711876792))) (node (node (lf 47832447049751) (lf 981890280943468608) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 100062269456428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244874) (lf 126458870415456) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195163) (lf 6494001592850987663380) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 126453166194790) (lf 2214846491) (lf 2214846491)) (node (lf 6644342851) (lf 1144014369366392884) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 1144034160576069722) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 738678306798600224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3219847) (lf 8781650069469870669862) (lf 319495)) (node (lf 56628540137507) (lf 1035913683048103964) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328513094792527882) (lf 981884780365398070) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 7674584199774221926408) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 139646432772107) (lf 130856380121192) (lf 2214731785)) (node (lf 35737416622125) (lf 16643981352) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 136352864600136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204243271870) (lf 7010429357724455305228) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14563860617) (lf 109960491778120) (lf 14563860617) (lf 14563860617)) (node (lf 12752142490) (lf 14630469676) (lf 12752142490) (lf 12752142490)) (node (lf 53332690034719) (lf 1117009263874195540) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 972891878654083092) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 85768618180636) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 819252) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 139646433312868) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 891800694129475616) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 972881984123027492) (lf 548883)) (node (lf 106113677893777) (lf 1035913683047710748) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1035947767908483124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 7231754255613330292744) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 614411) (lf 1105931) (lf 909835988728627270) (lf 614411)) (node (lf 26940786647049) (lf 426024) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 1144014369366769718) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 7231916385199915925512) (lf 958517) (lf 958517))) (node (node (lf 3422724115) (lf 119852807651335) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1035937872303915080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 738667311682322444) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 981901276059746388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 1008926169741606956) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 1117009263874359380) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244337) (lf 8191210135125922136086) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457383) (lf 828759099599880230) (lf 1597587)) (node (lf 15235063971) (lf 900805694092541980) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 1144050653250650164) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139275) (lf 85770967531548) (lf 972886383914434622) (lf 139275)) (node (lf 26941055082509) (lf 1035927976698888232) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 954868679890862144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 855758702970912776) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 981884783385329718) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 5771788332) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 819286) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326223) (lf 972859992816402452) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875818004) (lf 1117012563684425818) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389089) (lf 139646433312812) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 1144040757645852758) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 972867689800564762) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 855775195645329446) (lf 11074084997)) (node (lf 55528894275589) (lf 9371900838335818137628) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013061) (lf 12214632502) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718439) (lf 828750301493461000) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 5771689991) (lf 999906876395864132) (lf 1302663)) (node (lf 11879702699) (lf 109957874253864) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 105560230625344) (lf 6107586627) (lf 6107586627)) (node (lf 1007709) (lf 118756383457288) (lf 1007709) (lf 1007709))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 12885426220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 15435874404) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 8191102047635353419796) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 139647037456490) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1035933474257109044) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1144034160576118874) (lf 15504007363) (lf 15504007363)) (node (lf 3424585) (lf 972868789714862112) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1368199) (lf 3441021) (lf 118759605272624) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 100059182366760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113263322349706) (lf 100062672371766) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 6272640657369000624136) (lf 1007699) (lf 1007699))) (node (node (lf 5436088337) (lf 360459) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1008922871206674472) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509764628) (lf 8486457146985404858440) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3162371) (lf 7674512144379207122956) (lf 3162371) (lf 3162371))) (node (node (lf 14563942549) (lf 1106006) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 868396) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 8486484175180238897236) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 999880488116797460) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 85765396987932) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 17046683700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808365607) (lf 738665113934135304) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424597) (lf 6494001601647080685604) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8191237164420267802660) (lf 1138821)) (node (lf 15100813457) (lf 8264961085922410414108) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 123152013983796) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 5534689829625983565832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 139647037456395) (lf 108864000032838) (lf 1663115)) (node (lf 10920688686960707141640) (lf 123151745187880) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14966972619) (lf 109964048269376) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 792708308187611144) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 123154362794036) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 126450683117608) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 9150620998433449492552) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 1117012562409111596) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621381278) (lf 119853479051350) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391797) (lf 891795196571336726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3391851) (lf 855785095410728998) (lf 872488965)) (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 9371810780636921724982) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992207350703931434) (lf 972859992011096072) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 385055) (lf 9328492584) (lf 999917877283504190) (lf 385055)) (node (lf 1351106279510409228) (lf 900825483422728232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206729) (lf 9150539929242110165056) (lf 15101206729) (lf 15101206729)) (node (lf 1693419988264583272) (lf 8191237149027105013768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 7113965612) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 17046683734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 6051252713483388846100) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 123152416636939) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272032) (lf 954863182198259764) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709958062240) (lf 1008926170010091610) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408193) (lf 891813891624452122) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 972886382303821862) (lf 13221601413)) (node (lf 11074289796) (lf 981870487385358364) (lf 11074289796) (lf 11074289796)) (node (lf 972891882211819716) (lf 139650191573046) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718383) (lf 972865489569316872) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695903) (lf 6711214087) (lf 118760544206918) (lf 1695903)) (node (lf 11745452199) (lf 1144024264971190312) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1144019866924957760) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 5534689831825006821388) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819742003734659206) (lf 954873081225707592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 1116998268757737516) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 15435907174) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 118759605043220) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 819740897712603164) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 981894675969933364) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1117015860944076896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 7305703374689027883040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 972891880533131312) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 116553870049320) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 8486484158687564480566) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7231871349203642138632) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 9328951340) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1144030862041055272) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 118761551708356) (lf 1008916274136924232) (lf 118761551708356) (lf 118761551708356)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 12416458889) (lf 1106020) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956079) (lf 981901273039798316) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 1008922871475208276) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 8191075027137100775446) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293663) (lf 85768618213404) (lf 53330676293663) (lf 53330676293663)) (node (lf 954873085387358340) (lf 116554944118836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214755541699262988326) (lf 747680009770287126) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 8191102056431446442020) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 972874287541518372) (lf 155653)) (node (lf 10625756967207516225552) (lf 900805692213329948) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 123151745466420) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 101166076616740) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13490004101) (lf 3506559) (lf 999903583229689918) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 126450682658856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 100064618266676) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 1008926169741606952) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 981894676641169480) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326211) (lf 7305604284502109274124) (lf 3326211) (lf 3326211))) (node (node (lf 972865490509791368) (lf 15436177510) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 96114251527134608588390430) (lf 1117009263874179116) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195727) (lf 1035944469373681748) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 972868789043773462) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3424613) (lf 972891879727824932) (lf 1204359)) (node (lf 2885984291) (lf 9371765730346996776988) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 126450683117620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 828743704423596040) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 819740903148535836) (lf 999913478834339920) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 139646432870440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 119859653066816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 118759604944904) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 136348770959412) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1144040757645852712) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 14227898452) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 101164465848332) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1117015860944044076) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 123152416637014) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359031) (lf 999881587628425238) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 118759605190694) (lf 2483134469)) (node (lf 55528088969251) (lf 136349911810076) (lf 55528088969251) (lf 55528088969251)) (node (lf 12101532530700077023240) (lf 900819987743703094) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69826438324303) (lf 7231817306008113594376) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 100064886702120) (lf 972886384317087812) (lf 1187975)) (node (lf 7449485359) (lf 105559827677224) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 981890278594658368) (lf 1728595) (lf 1728595)) (node (lf 16712122584) (lf 8191246156226359771144) (lf 16712122584) (lf 16712122584))) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 100061329932332) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 6125057704176870785044) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 136347495727111) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 1035927976698888244) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1035947767908565082) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 6125057710773940551712) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3506553) (lf 999917875672891430) (lf 1105927)) (node (lf 30239724216359) (lf 8486511165991677591580) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211803272) (lf 954863183674900534) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1712305) (lf 828752500516749320) (lf 1712305) (lf 1712305))) (node (node (lf 2214731789) (lf 136348502523944) (lf 999917878491463760) (lf 2214731789)) (node (lf 16040583343) (lf 819240) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 13422592072) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310257855) (lf 6272559594774731063308) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458903) (lf 109960491728968) (lf 12416458903) (lf 12416458903)) (node (lf 12819194011) (lf 109958276907052) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034775) (lf 139654620758136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 972886381095862292) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 85767678656540) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 704564) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 1117019159478976612) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211601) (lf 882793494874718240) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 936849888569327652) (lf 286731)) (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 139646433148980) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 122058139721822) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 106507) (lf 100064618266635) (lf 118760410644548) (lf 106507)) (node (lf 26940786663433) (lf 100059182432296) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1035927976699265078) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 7305676339897124077576) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 425995) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1117012562409111592) (lf 3691405331) (lf 3691405331)) (node (lf 65427317907479) (lf 1008916274405441608) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567))) (node (node (lf 972878685320413320) (lf 17046757502) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575583) (lf 6711590956) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 1035944469642133588) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522861) (lf 118759605059606) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3359079) (lf 1071975469576732708) (lf 1335435)) (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1144040757645852724) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 972858892499451912) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79174300680324) (lf 85770967367708) (lf 122058139566174) (lf 79174300680324)) (node (lf 26941055131685) (lf 981884780365135912) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 12885770304) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 7305766411889671651336) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 105557411659820) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 139652204838996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 8191246158425383026700) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 1035947770123173978) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 136347495727148) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 7114358870) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7305766428382346068006) (lf 4630814725)) (node (lf 55528894308389) (lf 954848889621086236) (lf 55528894308389) (lf 55528894308389)) (node (lf 119311039013063) (lf 12214517814) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503516619794991923246) (lf 693629116385280008) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1105960) (lf 999917877686157380) (lf 1302667)) (node (lf 4228243495) (lf 13422362664) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 8486511185782886891584) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 972891877848776712) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 1008911878707740736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 100062672109612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244826) (lf 15033253984) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244315) (lf 828753600833699860) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 12885426228) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1035947768177016922) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 828753601639006240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3375485) (lf 972874287944171562) (lf 581639)) (node (lf 56628540203047) (lf 1144000075715608604) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1008906378532274230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 972867688592605192) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 139647305891880) (lf 1071978764487688286) (lf 3288473609)) (node (lf 35737416622121) (lf 17046683688) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 139651399532616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204243140798) (lf 7231790286609372577804) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14564139159) (lf 1117002667811340360) (lf 14564139159) (lf 14564139159)) (node (lf 12752076954) (lf 15033172012) (lf 12752076954) (lf 12752076954)) (node (lf 53332690001999) (lf 1144030862041071700) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 936830093333495828) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 1035913683047612444) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 15435874356) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 1144050653250650212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277139) (lf 999917875270238240) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 855774096133701668) (lf 548899)) (node (lf 123705863938193) (lf 100066027552796) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821732469624815622) (lf 119853881704500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 7305541231908302716936) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155211) (lf 9060401163) (lf 936857586492899398) (lf 1155211)) (node (lf 57727649128485) (lf 116553870114856) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966989007) (lf 9371981917422762115126) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 7305703361494888349704) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 119855827861556) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 123152416636968) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 109958277136456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 1008922873824018516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292335) (lf 119853479051308) (lf 12819292335) (lf 12819292335)) (node (lf 1008928926708908190) (lf 1144030862041235540) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 882787997316579350) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3309929) (lf 7305703377987562766374) (lf 1597603)) (node (lf 11476983971) (lf 900805694495195164) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 105565330604086) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 1116978478555529244) (lf 8191246185913173721150) (lf 253969)) (node (lf 1351106279510458404) (lf 100062672109608) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085573321) (lf 8043735284817523802176) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 119852807651372) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398212635) (lf 15435874390) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 6051225691885624573972) (lf 3178773) (lf 3178773))) (node (node (lf 10478164982626875817996) (lf 1144034161180262490) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691323553) (lf 1144050653250650156) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 136347495776342) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 8781505954281794551846) (lf 13221568645)) (node (lf 11074289796) (lf 981870486714236956) (lf 11074289796) (lf 11074289796)) (node (lf 114912455598217) (lf 126456051843126) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 7231844327605877866504) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 9060401192) (lf 972891882009526342) (lf 1433735)) (node (lf 11879702695) (lf 1035937872303685672) (lf 11879702695) (lf 11879702695)) (node (lf 102157552558725185994768402) (lf 1116998268758032448) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 208915397509212) (lf 999873891047030792) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 12282159251) (lf 1116998270033264704) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 981890277923356716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 868452) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 747678908983590932) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1144050653854679160) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 13422362676) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 9372063002007264231514) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 8191102054232423186464) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1630343) (lf 3473789) (lf 101166881767472) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 105557411594280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119860593516682) (lf 1116992771199778870) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007667) (lf 6494001586253917896712) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 116557292929068) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 116554944118824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 954873079279550536) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 972858892767887372) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 14630871130) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211759) (lf 16643981356) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 981901274113589332) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408169) (lf 828747003898052630) (lf 3408169) (lf 3408169))) (node (node (lf 8191210140627843104918) (lf 900805692213264412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853827) (lf 116554004594740) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 891787500862357512) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 882795693897973796) (lf 1204357)) (node (lf 15101075617) (lf 819740900799725596) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 1035951066443415604) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 5903624711100845686792) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 85770966990876) (lf 1071965575314260038) (lf 1155085)) (node (lf 10920940892388331929636) (lf 6711312424) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714443) (lf 900825485301841984) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 882806691161735176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 9328951348) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 7114358824) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 1117002666804592712) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 972874285930905612) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 1144030862645379156) (lf 14698127515) (lf 14698127515)) (node (lf 17114325151) (lf 1144034160575987756) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 119853881704534) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424565) (lf 972891878788300822) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 882806693175001126) (lf 1409359877)) (node (lf 15235113123) (lf 123155772080156) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 109963377180726) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176132714901618730) (lf 8191029983444245594120) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647199) (lf 9060122664) (lf 118760007335998) (lf 647199)) (node (lf 1433647) (lf 12885426216) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 9371900858127027437632) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 882780300735184904) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408787) (lf 1144014369970962486) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 136347495333932) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 123159932829786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 828750302298767380) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 1117015861950873696) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 100061329932340) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709957996704) (lf 8486511200076538052698) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440961) (lf 936849887898239002) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 8191246172719034187814) (lf 11074183301)) (node (lf 11074289796) (lf 8486484144393913319452) (lf 11074289796) (lf 11074289796)) (node (lf 7969930299079227113608) (lf 8043735279319965663286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712428351662) (lf 8191075019440519381000) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 9060515880) (lf 1071975471858434118) (lf 1695919)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 116561655005256) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 5682263784414951669772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805764245) (lf 109960223178824) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 13422362668) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 136354877866086) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 101165002719252) (lf 3490079) (lf 3490079))) (node (node (lf 6375858207) (lf 864776894657396764) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1008916274136809524) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219359170628) (lf 1144037459110953056) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244363) (lf 891813892027105312) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 999917876343980080) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 5771722792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 981884781439172662) (lf 5436465227) (lf 5436465227)) (node (lf 111830139851395718072385586) (lf 7305658325498614562824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 126453166161964) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 119852807929896) (lf 12953460911) (lf 12953460911)) (node (lf 118761551708308) (lf 109957874368584) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260675) (lf 828744804203675660) (lf 3260675) (lf 3260675))) (node (node (lf 14563942537) (lf 819211) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956063) (lf 1008922871206674476) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 8486511196778003169364) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 720658410730946582) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293661) (lf 1035913683047645212) (lf 53330676293661) (lf 53330676293661)) (node (lf 109964384813188) (lf 116555346772020) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563297027211302) (lf 855766400827375638) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408215) (lf 747687705076613156) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 792723701350400036) (lf 286725)) (node (lf 10805829789) (lf 10469408796) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 6711590964) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 101166210785318) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13490069641) (lf 3539327) (lf 104465953521726) (lf 13490069641)) (node (lf 26940786663461) (lf 7113900072) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1008906379203444790) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 747672311913824264) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 105562176487476) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 119853479051304) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470487) (lf 981894677043822664) (lf 52232641470487) (lf 52232641470487)) (node (lf 3350935) (lf 6051252709085342334988) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320429716) (lf 868363) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732696719070564040734) (lf 1144030862041055276) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862875) (lf 116555346903124) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3457381) (lf 936838889426518052) (lf 1335431)) (node (lf 2886000675) (lf 7379562406379015110684) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 7114358836) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738601) (lf 7231790284410349322248) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 86321394720901) (lf 864776899422322716) (lf 114361558171728) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 12214255656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 123158187999296) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 999900281473581064) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 139647037456436) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 136347495776296) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 126458065109076) (lf 15101272265) (lf 15101272265)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 139647037456470) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1144037459110920236) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457348688) (lf 1117015860944044118) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408183) (lf 6051252716781923729434) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 999900283486847014) (lf 4630618117)) (node (lf 55528894275619) (lf 139648446742556) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455614661) (lf 8486403093894271664182) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324271) (lf 7305604282303086018568) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 105562444922920) (lf 891820485338775620) (lf 1302673)) (node (lf 3154468903) (lf 1035933474257109032) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8486484164185122619456) (lf 5839167571) (lf 5839167571)) (node (lf 16712122552) (lf 891787499989942280) (lf 16712122552) (lf 16712122552))) (node (node (lf 47830836371475) (lf 954868683179196480) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322647) (lf 981884780365135916) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 139652607492186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231))) (node (node (lf 87971467526284) (lf 136347495727115) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033730115) (lf 100062672109620) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 119853881786458) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 7231862355198526914592) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3539321) (lf 118758396723238) (lf 73735)) (node (lf 56628003282983) (lf 1008892085552283676) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 7231862342004387381256) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 136348770959400) (lf 118761215295568) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 15435874344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995624981) (lf 126457259802696) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203773386943) (lf 6493920523659648335884) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14563942551) (lf 1035937874518523976) (lf 14563942551) (lf 14563942551)) (node (lf 12013887643) (lf 14227767340) (lf 12013887643) (lf 12013887643)) (node (lf 53332690034767) (lf 1008922871206690900) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326241) (lf 8191246162823429537812) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 981870486713860124) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 14630469684) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 1144040757645852772) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 972886381901168672) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 118759605174308) (lf 548875)) (node (lf 12953329821) (lf 1008892084880834588) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 1008926169741606964) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 221195) (lf 105562176487435) (lf 999906881764573252) (lf 221195)) (node (lf 57727649128487) (lf 105557411659816) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 100062672486454) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 7674611221371986198536) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 116557292929076) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 1144034160575987752) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 8486511190180933402696) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 720652913172807692) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 17046790270) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 136347495612460) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612367) (lf 9150621005030519259220) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 999900282413105174) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3408231) (lf 999889284209819684) (lf 1597579)) (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 136347495776308) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757367775272) (lf 8191020976244990836744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 85771571798154) (lf 85771235917852) (lf 130854232637544) (lf 85771571798154)) (node (lf 26941055131661) (lf 1008906378532012072) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252492816) (lf 136352327729216) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130743) (lf 7674701293364533772296) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 954863185621057590) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 426028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 14630469718) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 891789699013197836) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 119855827992666) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 139646433263660) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401323032608) (lf 136347495727190) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162431) (lf 720660609754202138) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 972881984257245222) (lf 9463472261)) (node (lf 29140078338053) (lf 8486457122796149047324) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455614601) (lf 119858981978166) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538449985582) (lf 6051252706886319079432) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 1138728) (lf 118760409989188) (lf 1433739)) (node (lf 7449468967) (lf 954873077803057192) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 9371954901322555981888) (lf 5839151171) (lf 5839151171)) (node (lf 1007723) (lf 936823496263729160) (lf 1007723) (lf 1007723))) (node (node (lf 10256777031044682629126) (lf 105559827677191) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 1116992771199516716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489179290) (lf 136354475212896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 1117019160754192486) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 981890277923356724) (lf 6644359235) (lf 6644359235)) (node (lf 7181459523) (lf 9150621008329054142554) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 7305658338692754096160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 3391869) (lf 792726999885283370) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 9371981903129110954012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 100062269718582) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 3490021383) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 116554004594728) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 8265096218100487585864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203706269886) (lf 7305577262904345001996) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805747849) (lf 1144024265575612488) (lf 10805747849) (lf 10805747849)) (node (lf 11946770586) (lf 819244) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701911) (lf 8265123246295321624660) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 999917874464931860) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 1116978477548240924) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 868404) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1144050653250650218) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 118757994070048) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 7822239228152575868956) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 1117012562409111604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 7674476113383164837896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 126452897726475) (lf 118760544862278) (lf 1269899)) (node (lf 57727112224777) (lf 5771788328) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 1116992771199942710) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7674638242969750470664) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 1117015860944044072) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 1117002666804543560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260681) (lf 7305658327697637818380) (lf 3260681) (lf 3260681))) (node (node (lf 10671595675) (lf 1008922874092453972) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 1035947767908483116) (lf 12819292319) (lf 12819292319)) (node (lf 1144037465621479582) (lf 9372062998708729348180) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326257) (lf 7674737329858134196246) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 972874287675736102) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 8043645207327418089526) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355992209000575549514) (lf 7231799291609604079624) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 385041) (lf 1116978478823964700) (lf 891817186803892286) (lf 385041)) (node (lf 1351106279510458380) (lf 1116992771199516712) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448521) (lf 8265096213702441074752) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371723958) (lf 7674728314962298044424) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46732801122309) (lf 1035927978913873974) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091735) (lf 123151745187884) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 868438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7010456383720266088468) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 123152013983755) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 864791188308672564) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 139646433312854) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 882796793409601574) (lf 10000375941)) (node (lf 1351842) (lf 85768618557468) (lf 1351842) (lf 1351842)) (node (lf 119310502109321) (lf 12214681654) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 7305631303900850290696) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 119855827861544) (lf 936857581124190278) (lf 1695879)) (node (lf 12819243183) (lf 109958276907048) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1144019866924908608) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 8781650052977196253192) (lf 2089087) (lf 2089087))) (node (node (lf 12282224791) (lf 1144019867529101376) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 105559827677228) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 16643981412) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 972874286467776532) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 85764860084252) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 954873077803057204) (lf 15235326147) (lf 15235326147)) (node (lf 126459072495778) (lf 1035951066443448416) (lf 126459072495778) (lf 126459072495778)) (node (lf 3490121) (lf 747685506053357600) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 3506557) (lf 8191246178216592326704) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 109955994976296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 8265123229802647207990) (lf 119860392116362) (lf 119860392116362)) (node (lf 811091) (lf 828753600028393480) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 123151745122315) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 1035944469373550632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 15033491552) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211743) (lf 17046683692) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909938767) (lf 9150566961834990714964) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 7305631311597431685142) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 10469343260) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 981901273039798324) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 891787501265010696) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7674593222366639472676) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 8191246171619522560036) (lf 1335429)) (node (lf 8265006124671624773776) (lf 8486322014807327686684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486173379) (lf 123152416636980) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 6051198663690790535176) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957921293) (lf 85771235426332) (lf 936859785516154954) (lf 24740957921293)) (node (lf 10920940892388331913224) (lf 126450682724392) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966972615) (lf 900825485704495168) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 891813890416492552) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 126452897726516) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 136347495727144) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136903762026697) (lf 14227783764) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 792710507210866700) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 119855827861590) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833775) (lf 123152013983788) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 1117012562409111638) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 999917874599149590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 891813892429758502) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 10469802012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 7822320307239519846454) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 675614717875765256) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 9328558120) (lf 999903577860980798) (lf 647215)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 981890277923536960) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161204) (lf 7453376393276635529224) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295474325) (lf 900825487650652224) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841255) (lf 139646432870444) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357895706) (lf 14630551642) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 7010483405318030360596) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 1117015862219309152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 981884780365135924) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709555343520) (lf 1008926170412744794) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522881) (lf 118759605092378) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 891803992664358950) (lf 13221666949)) (node (lf 1351812) (lf 981870487788011548) (lf 1351812) (lf 1351812)) (node (lf 936859236700815496) (lf 8265096208204882935862) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1958097) (lf 720650714149552136) (lf 1958097) (lf 1958097))) (node (node (lf 7600842271574581133446) (lf 9328951336) (lf 999907975907491910) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 704552) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 13422477384) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 5903624713299868942348) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416376981) (lf 981894678989979720) (lf 12416376981) (lf 12416376981)) (node (lf 136352328261814) (lf 1008916274136809516) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 139653412798566) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))) (node (node (lf 86441664369572614550798358) (lf 900805692213231644) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14161633475) (lf 109957874253876) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170596) (lf 1035951066711900256) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293515) (lf 101165808025632) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 118759067811888) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 119852807585832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 9150566945342316298294) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 7113900039) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 6711590952) (lf 12953460881) (lf 12953460881)) (node (lf 972894631594852500) (lf 109958277021768) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391))) (node (node (lf 14564139169) (lf 1138788) (lf 14564139169) (lf 14564139169)) (node (lf 11732417495893667069982) (lf 116554944118828) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 1008922871877861460) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 828752501456273430) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 1116978477548273692) (lf 53330676293649) (lf 53330676293649)) (node (lf 954873085387358340) (lf 1117009263874179124) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 1071939182941552662) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 972870989006585892) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p39843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a61938770a4cf045c932c32723c9498e3199108a4c31aa48844475892211d292fc03b01491cc6060873124bb20444248650a48303b42429240a4b311f403383cd24b1496e0339259886a104a8bec0c122fa1ca292bc0ed091617bc920525581821cb438a807ca4a716dc2615251801201ea927c44d09851cce39980c0a49b1b641c3524b80ce053a924c63508d9491e190827ca48b168c88a52438e2a1f9a920c299086e1bee03386faa47f1ca4060523d84be09c2915d22b0181214643888510cf948ee2cf84b2a4730f4427c83faa46f019c144803f00f148d638a8792a46703ac14682c10ee148c60338041087a01ea917c3a705f548b62d184b2a35b1b64328477180ce473c408877104de004400391aca39f019c38c8745239d48ae39787b3908e1eca8d9c0c123660812914d1c90e9946de00b80c1236e1bda3c0c8110f011f1642c87c48fa31edc3e852278f6a20443a847698ed20302912c22f04a91cae39580c0a37303048dc8190a22b030425991150e51488e90683aea443479c100521f845a46fa90ec06701c6028403d921b8e2a1c8290cc1170299485e2aa84cd0aca14f290ac5651bb9465e03991968547024415152038d1a480a909c2ef075d48463f587b70e4d108603a849307a21082907c0fb060102a604a80fb0151483642f87bca4170b5413e46bd8d7a482636a885d10e221ba903c79f0eef21343bb470b8e161fda8cbc2d5232d48168a385a8a4071a5c35e520190fe2016438880490bf218442f51ff8e6203028fec357077547ee25d85bea3f3167424a85bea3ef200440e88848fe321c43f851f5842e0ef236fc6a10ade1b7a8f9c5c323e31864883487b90fa21ec8c151ef899244228f6c49701bd1dee434877aa3d7089c2fb8276a3d321643b651e78ec61c5642c8714a3bf01ac14691dea3cb01a406091c702a5478e04d8474a3c31a4c18c91810d791e4602780ad812a02b23bec77d0f220bda8efc03d00f11c7e435871ea33b467417b51098cfa1b54884884e8e1f1c3c36f51dd8d1a1c3c8c151a78cfa469c41040a980b202a28eac76b10d61df28e2c06b23a927f60e581ab0182028c3b4c72910d21c72383c9fd1426094453547038fa2030438387328deb1da43b886f50e061c443e791c4a3b71cb406046fb81821ca439686f50df61c443e591c5a38a01f28ecc8590f95475e3b888110f9d47561138270a3a70f342858418a3a3045c37f51cf80f200140a6479190d61e428e6c09b2397124406f46ff8dfe03028e4c8590e81471e3a088590e591bfe37f872e8f2b1c0c3ca51c58012104a39ec8690e79470e034803f01d6470603c919b8182466c38851bf85c201cc19a827c8e9f211c3a747438f8e1d7a37fc6ff0e860532055c095015546a68d48768a37b074c0a651bb90d21da23a5c86b0e951f1e43487c6a3731d2c8dbc86b0e5546d63af8202a367466c3af51b1818e0c028d7c743108e1dba8d6c14d00f246ae39e91a990d21c4239bc86b0e6d469e43e884ea34b1c0c3b851a390fe20ee438883aa34303cc100425f8ee20304381873084af095c00f825ea33f089c137519d81821e3c8cdc8690e51466603982e1232f08b413e5195a2021aea8c9c07507a210928c8c021006a095222ac05508a91c3e43d870f10db21b436a518f893e16723d6c6530dd51c3638687ac847308dc11c868a9f0b09a47c2518d8a46462e1ae86c8a313147c362470b8e1621928c3c6990c3e1aea8c2c12d0309460e34b879ca30321743cdc8710f3545fe17483a8a2fb1bd43f184aea2f71a942058510a2f30d6c3645177845e016412c51758d461b7a8b9c3ab065a1ee63dc87a590fa1e928b8c52b0d8945be3f88871102d45b60fe83aaa2cf08348b3516b8b5245a60fb9167827e07023cec6cd0dbd1c263ce83ab0e121ef28b2c87b10fa1e628b1c31b04671b54119879c8d7f1a3435f5161860a09a4195485390a619f23f9c8610fe5457e35586eaa2bb162c8a7515b8762199a401c87d1005456610b85bea2af1c243d4832ca2ab14443f787fb90fa1fea8a9c36b06da0c5415545d78bae1a2a8a8c8610f39453e17f82fd01bd175e01880330bad453611e82df0555452e16d82aaa293169c8a3c85f10c220628a2c6a306f20caa8a1c691098e13aa8a0c01d00660fea89fc36b06de026411782dd055544f61c7836aa277026c24c83d908f144e656e8d2b0c4e349289bcecd08663b0a89ac0c7019616523d7c8690f5d44ce03a8420a2631f34897c8470e8544b606880d7006d44ae36a8825046721844394231846208cc345512980ea1264210512780ea1b143568428a24b128c06f5123823e1382890c495223f079c2ca511d88fa12c288dc0c501a6087a88cc5250d95445e06c821ea22b21a43f1447181360f4c2384597892601d422383d10845164e2cb80db0b251156037810308aa0222889c1e70b6a12542cc511180de124c227842288e31244238510f8926113c210510d8daa0ea443788710f75442e36a8803221321f443651078d1a1af42ef910590ba208e4388822a207182487944bd8aaa14f225ac4b5097a037a880c85b21ff21f443d50fd8d0243ee1ad85290d9143e609481a4a1ef1a3434e86be89b7136426d8036a1eb1a3435f866f063143ce11a82db050943c62aa86d10aca133429d50ef84d20a7235dc68d0d75) (ReplayFast.packedGroup 6 0x16d410f52ff803202aa97ec2c90e921dec97c8011054d4bee02b80aa80b303ec02c52f983aa064297bc3a3061e0dba97ac74b0ec20802979c38d01bd4bc616b81f3248d4bbe0f99124a5db0f1420852a983de01c495452eb8406028c974c71f0ec14b9e24f8428a5cb0b042f6864ca24b0b9489252e3893e109a970c7390e414b7e39b813aa5bb127c89952dba21643c296cc03b00f14b5e389871f014548e602f9238a5ab131c95952d3892644ca968c3190f361eec1d452cfa35e09da966c14f259744bc37e52c98926130a963c3d122654b1601a83fca587142c0a951b5903a46d2914c14f2452064a960c13b257f1cec37e52bd87a210a295dc79505f54ae62f38428a56f1b9c2ce42318462097295ac71500f94ace3828798a5630f1420952af809e02aa94ac7bf0da94a1e172927b8942037a936c6e70b35499e37382e50745497e89585e2a4b703e405652578a22492e400875ca493045c0e5871d0e920642920c0fd01590f5e36a87bf07550f561eb83d50d1548fe0eb881ca47b01e48d591bc80b301640565233890612ba917c1a7015548b6195921d8f4a1e623bec2bf055a08943be82a4a3d7215440d85a686a7041c261434b86961a0c1a951d7a3ae104a396c0730e5915de0ee8576a35b123c8d64741811a1d028eec06b24791c3e366870ea3a7024c92051c38582495a381c4850e051bd603686f4a2eb07348e1487d81de49b243cc481245921de161922e90eb024c9244873812649ea438c2cd24cd21be03691ea90d7121c8e948698d9a4772430c08d243921660e6929490af01d49434853839a492a427c1cd2465213623f925a9097023492f48498d9a45d203ec06700f901e6033807880ff019c03f407b80ce01ea040c067010118f6367863c8c771b3c31d46398d9e18e231bc6cf0c6d14fe368853e8a771b4429d45e18d1e17822f1c68f0bc50646047819084df01ac13740a5811a0292152c0910549064e0478192832b023c0ca441580da1052209c06d0825028604680a088d7024c235441180da104220cc06d0831105e036841684e701ac139427780d609da138c06b04e109d6035827482a701a40a9414f80d2053a0a8c06902a10536034814c88d3024c23440a3811a028a18ec69306390c6e349831a863f1a4c18f44ef8d2213ba279c69109e513c634884f089db1a4427643198d260c62153c091054d11b6049846c8db71b3436d45418da2150229ec6d10a7912f636884bc8d831a3436044eb8d2213aa36ec6cd0db91b8636686e08bcb1a3c2f245dd8d1e17722efc68f0bbd211e43088529063218441847ff90c21ffa3e9c8610fa51ea643087a8904b2184412484190e2213a3c3c8710f0d1d5643887548df3216437c473990b21ce240ec869247d1bce43486f28fb321a442047c190d21f623dfc7c10f7d1e8e3e087a28f1b1f043c647798f821de23adc7c10eb5077e40e81de9037207440d4809903a2022400c81d10011fde40e87f68faf20743eb4759903a1d6241fc84d107d20ce42688328fab21343ea4827909a209a382c87d0e0920e643e8838905b21f441647b78f6e212a41bc7b7106d204e3db88128fd71edc3f548119022212241ac8111069135642384d4901f211c4074765908e1d9237bc86b0ded1f0e43587c28dab21e436a485590ee1b52427c86f0da9202e43a86d48fdb21cc36a467d90ae19f23aec8550cf91c16427867c8ac3202c2b044d58fda13520efc75d03bd005e38280168e031c0400b46fd8dfa005a37cc6f9002d1bde37b80168de71bcc00b52ad83aa0b241bf519f80d6467a8dec11700d246f2953c1cb254d482e039920aa42f1b4490b46df8d9a1b7a8a6c0992299452e04c914aa21f01d488740b1812a02c2881c073220509f6039827c88e7026c2394477813611da142c07305090a06039828084ff01cc13f428380e60a0a155c0990555108e03a842282b701c40ad40af812a02ba044c06f011143e604b90f8834b025c0d2442580ea1092213c075084d4aae35686c4a2530f6489450f380e643ca954c2e523d94a9e047811103520642952c2b925471e7c3c5c84d0f15477e07691dea5430b0c07883a705e948ae14382f6a43307540358327243144862da91208af71f8c25845778aee47940a9857b0e8a1ed41c345778af215dc915838685f30b0c17c442980ea10a294fd1c90f614a762d981e70b354a6e8e787b590221ed23b6c76d10b21ec294cc56f17111f863db87e0a52f1c743a4c8690e91097e12f8276a52b043c0a65293812e07b49235291823600da947c24d220d4a360f180dea51705540954259845a0962944c0c701961672397c6a3221114e60378053011114d629c85352211030639780c093fb03944fe52878212124c06f524782121da624a80de8e831da4052473b908e1cea396c0670182019c39688590e82491c0a65285874e0802941c09123c94a063e387108e07019c049870324b149fe3a587c8a4fb149c2dc4475813611d293dc3cd2491467e163919ea4f3042493952778fc612ca93ac7c90fb721ac3ed527381320b4c06f472980ce030439488690e2201f4003923ca38f03048e3814e8f970304394872d10d2216438887cb00f60024208527181f649ba23cc09b08f149be03982d501bd49b621d84aca4cf07540479266a4a3019c9284a27874e289a935c4950b39)) (q (ReplayFast.packedGroup 6 0x39c8ed54b9847209f2a5bc46b0c9a20443ef54b58a6e0652a59c091011e3a3c1b28e48a49b0774168924ca963074c08b8152a95f01a40ed91fea95b151c89d54ab858e09daa54c05f07fa100427c8462a94f04940ad545183b2054a914c1d3022e06a4914478381ee0222152c0930c6a089c152827105e351443b942a585e20a943c194518f6e1932178c2f128a21932a52c2150d81528e24e83e108e55286233854ea93f202c41f8636a93b01c4037821d0309526e039827f005a037aa4cc85d10461772a4bc5c50b96354aa4ac6530d621ba29d6c6990d7513be1f693ad09de19dc33d85e328b20c6a9d6c7f50ff2209c3d193aca9270fb4a48c5c50bb9511e336866f288d523e35983910dd952360f293e6a777156c9dd548b83864c240e054898aaa15a429d548786f20eaaa42c51d2741520e02d80b0a90339dc81e8431207d51fe3f69151063151f629186c8a6474c8c03e547ba0e23c941579074a8f31fec28954778d4e172c884547586e61eb635887aca8e7092c2f254718d561b1aa37c6ad0d8d51b6016827ca8d74fb42d45469a5962162a33c75d28cb1fdc27554638b2a1bbaa30c31b0f46219c35f545f8a3213eaa2ec69d220d516e2ef9459904e1e7aa2bc3050635515609f81c4a893025404b9448a8a704b40e25451902247faa27cf3b03563b8248ec91d0492094446f491d917e092c48e544d8b8a177aa25c09b012e161c2a75449842e070a9a4c09b012e4d22a23c4ed288b0c6ca21c7a30ff14d2626b8550a2af202c41385dc9f7f12149a44f0ba8861aea781cf0b1e053cfe34e94449e173efc79f81ad1e153eae8ab88809e073c0c7d54f378f463cdaa22c32d0d7e510e3868866a88315a429e521b807601ec90d884aa87f083c1dd543d908e2202a1dc4c927174e2c3f65439a74a13aa79bc8670d753c0e79b81af1e053efe0d481ab1dd53d6e7ad8fbf035a3c8aa1bc2db046a09faa1ad231286746ac0a6543185aa50a2a17c23b047a1a2aa16c68b047a0dbaa15c091057e47faa14c22d04fd49d624283cd083249d4236542780d6088c3795425820a0edc180542389120f342fb8418a843045c8e3541f8126121c40e541d85324122a0dc2cd03ba476aa0cc0fb0159505e34f86dca82b0414a09c1e501bd5046082940f83ce037aa06c4a1084d502e16982aaa8133c940218f5ca80f0eac3dd87bd0f36217c87a487b90f6216aa02d1050d75500e2e285e2a8034f9c06f809706dd25ee4ac83ed12f54ffe34693fda41243da999d33308214806900853ca503041c07c8ef2866311fc21a9281082d0ca6194866f06614fee31a877ca7f300ec05153f78a6e11a29fac7b70f054fce0e9811703214fc616b8300a7df490c25753ed903621529f5c0ef08fa471a9f4c6350c9d4f9e04c82dd01bd4f962388ef0a7c70b8413e53e1821e045c76e53df8dee1c4a8e3c069238d4f76157822705454f6e0308036a7b3089415882a2a7af174c35a868aa7ab12342f58412a7a707a4090815aa75f12649d753d18c720dcc1508368a79f19ac36d53cda2a21ef29e5c389061e0da29e2d3c507814f2687f86daa78f14a436553c5a5e216fa9e1c5c30bbd4f0626384eca777131c9dd53bf8ade1b7c2d493bd903622129ddc6df09da1fcc44053b98a5216ea9dbc6af0d8d4ed616e83a2a767161423953b189ae13ea9d7c3d908454eb618e84038cf2178a1fcc3f90042100a9d5c06108054ea618293a78f460c629d2c7f710a94e8e0fb85baa743135c27e539f8fe2208c2ee867709d54e7626b8500a7370c141bc832ca733202c41f863a8f0b20e43c25397a71a13b29cac21707754e4e1b9836aa7230f9427d538f833a153229fc5690a7d4e363fb88650d7d4e2e3f984eca7131a5c35f538790ba1afa9b3c55d26cd4e1626b854aa6b7155c9ad53838cb6196406f8209270313042de537f8cb6037a9bec69b0d7e085690683aa8413085410480dea6f714742dc5379827e13f29bbc37307554dd60bc81c0a6e71b5433486bea6e308bc155536f812602449ae536d90be20f29b5d2090d7d4d869b08756a6d31b941b55367811e02340dac1fd03694d9690b9363900e4d8642f86bea6bf125426080dea6bb171431d535b899215029acc06b0f9e47648d291db001a09c29abc093091220729aac09501f2037a9a9c01d04a94d461e8844922654ba610092e901414d3e02d80aaa69b017412d534b83a64d2a980c10726014d2e0eb81d51f254d261e68437268f104c940d28100f94d1624f81e12662151410a8594a687079c0838768a68301a4285886b2262054a99fc04300d2039499e88590e7a1c7299ec1af01414cee16183a706fd4ce602080ed053210f403e533785860e9c8ff87b506fd4cd6020843108264cce940807aa663151487c532f83b20c9c0a6532d80b602b2995c52f0b294ca624a859aa64f17d4428411f8066047408f8429264b17fc302868a87bb0f741ed868aa373024416491b8a64746a41385219864e48648d7826ea6431964374531f85ae04141da8300a63b1d3c39180a2a637088c91b91a904dd4a8e95182b4a63306ac100531789022072985c03b26154c5603881ef01bd4c4e1d88300a62300ec21d9306a61f01ec986c71b0fd612ca985c1ab01454c2602b80aca51b01c49465307a5ae01ea982c5c30bc54c0e2978194a603) (q (ReplayFast.packedGroup 6 0x26046fa852d01ae034c2ca84d7112e14026fbcdf71f5a06b47864df7835e06a47824df5887e01d486d4981864a10fc204807502f2436a48fc73d029912a634b86da864b102403780751d8a224c6fa80731cfa37dc0388e39095212ac06b80d300ca00a4761817902fe38a472b810f039a247c2ca859b0a5e1b5c4c086ff0e561ccc19283270fb61edc75686e71d92193c32885cb299e133c23484731d7d2606039807500de39f416782cd1d921b9c756491f80de01d40388e39039a043c0398e7d01ae034c8e382cf058e0b347648e8d1d5a1b9c2cc852f06ca48a47234409886a10cc25484ab00de437c2048ea8912f00a400c83fc881301bc2198073086a3a1c48f8ed301ae034c2cd817902fe38c4204810f039a535c44b8eb30dce3b642fb8980912f019419382cd0dfe4d1c2058896a9af1ac4a6b54f781ae53d60148472a9e30f34234542183a65082a77c1430305539642e94df8f360c62a6ec2510bc94b8605192e102754d1e44a91c6a66b536474f50ed80ea01bc74f84331d51438603a806f1c6210cc7144df38fe2205c4b0c55b0b5124d600a8007268d247e03a807100de38fc2198e38881301d40378e5f0866395a14dc4090536437c876835b126a247c4b9892d119a535c4c0826929bd24d6204829b126a437a14dd4e521c2035c06a80d3053651c49db83a312c225bca7794f1127d258629590e092b704b4361c1f703050a6ea7290e108121b0c295852306b624fc4b0895b1256257448488c90d22156c18284c729ba0c643d087f7103613ac2d4879901e6242418283190f3e1ddc35488c9112201d4039806f00ca006401387a50ff61444289847f02960f1414d8967266a184c2e0825b1be61c1214dc26906560dd41d3881d21de0a6c3889230a9e700a400c83fea9cb0d74876d0e108121b1c356891f21be539487694f4a9df14ac49550ed80e643b482354e58a56259aa6cc43508764222876c5ef21590d6635783590d8d437e03a806f21da437c21f8ec4a1db10d42198ed4a1c343b487054d1a46e1c44136881ca1c3102403a807300de3b4483290d9086a4384253807500de118c46452d1860a4b42a66c3c52669230695983188813230420490eca793516418c50ed923e1b1249ac0d701a6166a48fc0d701a6247a460c93506ba1024039906500e23e7c835893501aa034c1ad90e111820c9c84290baa1c30a4487443f18f860fc2842c951074541ae0378ed09eab0d6c46a893112220a341448327064a4b424e9c37920a1254635586c4926b102449a90a8929b268c498826911a924d606b80d30d92247e355859a923709dc8d7815291bb2374834905d0bd641aa46ec8dd21be17b487048dd8bde17dc87644099eaa0354069807500e614ac291891f06ba1b0c1ad817902fe23741d18951126a102430a891b0c7e269c4d086a327911026a68840892371aa403a80730c2618542e0863f123627044ce892713a61a442ad84c7060a539248dc06f27922534842891aa79301bc36d88851036169c2ad8947121e42161bc94ee926b01d40398935125e24c449e89370ab61a8430a85a70c7e4f2440a49518bce5364204491f8a4614ac9db946f123e533449b491f9eaa51bc9db80d301ae166c291852b01aa53d448f83a3210a2544a7986a7081653daa79c96f06f224fa4a8c95106f2274248fc0d31eaa035c2cd94f50a4614ac36386950d5a53cca7b94f9081626e44cc855b0b4e205c1dd87f1041e4f044588135123d53e6291852b12b625842ad85a7102e0eec3f8820f278222a409a8908a9ef034c06b859b00e6269c4d089a31322156c2d3881521fe1b6c2fb85eb20d153ce06980d70b360dcca7b94f90816269ca7989a0a9f32744a7989b8a9ef25bca798960a9eb01d484c54f38d2a1a043ce88851036169c2ad85550aba264c9c788aaa9e30de42cd9084a9df0c14351884910fe22043cd87a906320cac144828b1d6553b61bc884929d70ea4a74c7bf110d3a6e1438e9aa9cf06740e054e58d9e4422a70d42729c2207282cc07500e610dc14890589cc70a3c73154e3871e0ef2a6dc07300e20e64a6ac30f06a93fde7fb82911cd545ee146828920053d5635586c70a4614ac355807500e60d741ad817902fe2374a6d94d5081301cc037840912ce26e44cc89a3126e156c26386a90b4e205c40c87f10ffe13ac288842f08623a1a204c07500e601c48bd895d134222544c8893112922444311855b0d4e0c147eb8f8920be3d542d381ff03f6043c2048819238e1ea4a70c375065545eea6f896112b6156c8bd85a6a9bf01d403986230816417a8bdc4c7102e20643cd87ff22f624ac4848305063253761268962a9b72374a6b94d129b309a4a66c92b126a24c4a66892ea9af01d403994d58ca61852a69c2891d9d53464dc8999126e254448f855b060a169c40b8819103e1e6c3ff87bf06320a1c1d489a3098e1aa4193851291bb236446a88c911a2156c2d388170fe2450c1f688dca99f1a94925917aa99b156c263917b0b4e1fec40a54cb81ae031426152518e2e1f3421a925108214cee0e7933aa97f0b048ee46f58dea09c28b9c1d303aa45ca94bc0e903ae06b429b80a3252e52faa64c2cf04e1531e25692b5a56a1f9aa62c4a10845452e11a914aa987032c06486e70cb953061e98478a97f04440d68192a97b1acc37554bb858a) (ReplayFast.packedGroup 6 0x5fc72b89b90b4614344de87d707ca385a3ebc7d70c5623624dcc07500de3b0c204812d0856035c0698ec505360c942cd85950a5a26f426b869b0a020f943eb861f29ae26e23ebc6bb0fae110a713c07500de395472c842d1cad385e03a806f1c2e3ad476084391d8d385e71b8ebd085a3b3a709c42d1d01185670b842d1c2512ae749842d1d2d1026255840900ea01bc30a8f2d1d3d1856255861500ea01bc71381791c5138de21994fa92f710ac4bd4e27881212ac71386149c6301c40378e37085e38fa713ce3100de10bc7134e3180de05e47184e2782f2389a72dc327109d12ae72d843d09563c1479980751ed13c1620480751e093d5e15980a49cb712ac204861500ea42240bc8f5e9c57218c3604e1b8afe204c3a344ab886e10c4204861500ea3c140bc8f6088131854204842b01ae0314014801909560fec27c8e1b086a10dc7b6851d0985386e037842b005200641fd84f901ae03140388e1b21c238c42858e2b0986146c4d2862b11a912ae03a8e5b09563d8c03a806f2a0238a27a8c7eb096112ae2558f3382f2185272dc6151ca710ac9a3950e895710ac014801909560fea4d0c7a3063d12ae255842b0c2a13e44d08f3d1c4b16dca6549a180e201bc36144ab80de12ac4d08ea3086e429a4d0c409095601bc30a8563086a38940b98e530b4616f40378071134238d2255c075212a01bc03a84aa9c771a6c35f4e2daa1e01d484795028c2b10242b18e2d0c2a483c7b58e5b2a0a16e40b88e3a9cb7396c03a8f729cb701cc038843520c23e74a8b907a8c2b10242b1807120e6543c72d86151e65396e2048f650a1638b47b890732a1e3d4472d95151ead3d462b180730c2a3d427b2c40920e6543c2b18f64a3031aec8c0831a9ecb01d430a8f64aa3303b414682c1103a471c388800500f141ce7b880751c5a10240398071212e3e3482290732a2f142ca8ac28d11a93dc60378ea51ee2543e21594ca9ee31024a878e5b8ac61852716c06f1cb638b472d9515086e3dc2a8ac0751ec93dae03a950f1eca10d47b5550f80de38b272dce5b0cca483e03a920f212e10d48514e5b9cb61022847d50d211d396e2b1842b00ea05c42dd94cb2a06543471dc07100de396c7668e3b0b46268628589a0aa0b01d40378ec2a11f01d403791371da51026204908f2a1e5412a89c22723b9544616393d8aa1f10dc218842b112e433aa86c437086a439aa82c409211e536e215807521b610f444b90c4a38b0b1c8e2531b85124c6a97fc87b2405483e0378ea4a11f102403780751d8610ac7698897085e3ae2845c0192481387614394be8c2b05c42dd4409881238740378615211616c40bc8ea6a117387420486152116423c0bc851d085a01bc74e842b29e515ee40e857aa11f387430a806f25fd25ee4bd8970a1171854a868e1c9d7f1acca6d4e478c2e268a30ac4091c3a1854218843b07ca01d472385b11d7d391e03a81791c8d18562048e1d085601d430a85b102f21474a7994d921153afe0bc90988c2b10ac28e94f302f2423a204ce1d241e185475f829b00de10240bc8f2d9d5210bc74e44098856102275fc29b085601d40bc84091e09185690786151e5a10dca828ebf13713cb630a829b137a01bc79689b90c3e3b4a796c0d701a63cb4835550588162682907d50f1c3a483ca82807502f23c12a87ce1d241e543603a806f02f23a7a907c07500de3b0ca82842b01ae031403a90c50876483aa82d5051c39542e337831aaa132174a83c79b28ad541621580d7018a130c014801907f613e403a950380de3b0c7b9d0d5087e436a70ec07500de38747148f731ec6540621f8f689ee7185470e80751ece035c0698f691eca16c414d89bd0c3e3cb44dc4e1d8856035c0628e1d086a10dc7b88f6d1ee616c426153478052006428e83fa845308ac11487049c5f1c1442d4e1d80de38947178e1d02fe38b2717c06f1c5e01c40fb81852a0216c49a3550180de10aca659347a1c238aa30ac42b01ae0314037859f064a18549a384c31c5553fe3e691d9225e476c005814ea68f167c9a354fd84d22392a7dc42f1d6d53e636b859a9d373a6c74353478856035c062861509864d1a3ebc7d710c9533e45a81fd12a54d1e192806f1d9a01bc19292ff82f23a8a4fec08f13f94b863ed876aa453170c2ee50df859a49a27acc28911c93afe7ac90e88c2b185475f83250856035c062807521be05e4907c4c321a9437e21b86151d7e0c9421580d7018a05e426190e68c2b0c9421580d7018a185421b84c31ed941de3cd831e9eb3035c0698f2c8c2b0a6c06b80d300ea01cc7a78f671ed20a4430a88e11e5b535c2cd46158c3e2392308c6150cfe184275fc3250856035c0628ebf09863d6275fcebf02e60c9421580d7018a3cb27d6d097086e42aa75fc07100de3afc0c54f2d8986428a75fc42b053614b427c8ebe9e0b3c1421e843121353c16844843721213afe03a842b064a532c723d095130310c4845440989f214b2192c32500ea102403784ab9d3e10fc03a909a864b102403a8071064a10fc7cd8409064a260421f807509563da26fac0c525fd12ae215829b095610241928df50a5a138c0bf80c500ea006401e810f1c8e3fa40e68eb31e5a48bc039807520ba00f406a813b0e721cec3b187170402477c1d2920f20ed3ace0d792e09c8f0c94215829b0812)))) (q (q (ReplayFast.packedGroup 6 0x42bc31a90709477157c51d4ebb886a1102755ceab226d3abe7698eabaa1a3dca74bc13527753a4e1f68acc9d1701bc07b91249cd7088c166826e9cab03dc9574e5389ae1532722c68b07aa38c62ea80369c5b1a5c8ca86da9c4f0f1c2344e25809a10e42ed83f293e7126c2a3859893af275c71289f3049a27ea712c249049628424ebc9d713d609444ec4e1d85aa09fa1c0c6cd0701385e16180f52229384e047811703a646da6fcc6990b86526435d4df5860a44224bdc5f729910f9e0d78e24864b0c941f3842b12f610c421b8071112e3e524dcc71100f125ee19283e70856225c71848bd8aae132427548938db6223e88086be8c2b010c4dc458184463872255cf510ecd10262d8932a864b0064215832500520ff21fdc54703490c961fd85811bf210241f3842b01ae031470b8325098605fc44988bd021e16c428e897b039a01cc0378e7b1d263aec16080f10a16122c8e34407839a03c48e3432587ce0fec709806f1c2e12ac16085811bf205fc71380f1039a10240878065064a101c4478e2d0402069c0d78df50c29223e0378091011e223c7478e4906ca0ef2203ce13058203c403783a71d5e52cc0378eb700960f140e68e13021e0194203871f1d2e1bdc74782231cd639648bb8614880f1cfc203872a864b0f9c1fd8e1300de385c25582c10b0237e40bf8e2701e20734204810f018a006421683251c8a0e9c7558e530406069c0d780ab0c29391616080f1039a01bc03282050ec638b48e48091011e4cbc7458e4506ca3aaa729c1cd021e01bc0328e2d0122023c74583651c8938b63b1875f23922074203c407029d38a60d780e525d1385e1fd86651c2d386632883b11c51384e039806f1c2639ea45ec06f1caa10bc72f43fb917a160472983fb07ce10dc21885811bf205fc7f243fb917a0f9c21b84310812160421580d7018a130c075810f005200642cf85b10a3a38641fd81cd021e38b48e48763040606bc7944e198b3e073407580c50032225c70c8e2d8fae434a70cd1c90ec648bc10148bd87ce10dc21a84310856225c865489d8032009c12a489591a2227409a88bc8b030f9c8478409025a01c40378185081204b4716949d0b6a07dc2cf83e71c3210dc0878df900ca3c140ed848b0a161f5c761889512921d1c40986c10afe160443387bf07560ebc1bc837b01da15da782c3e7086e43a2761c0d501a601cc0ed848b0a161f5c4d289490e8e0d6c40989310b021b5c1bc83a31eaa413a725c6810d893866204812d00e201bc0c283e7211e0f9c204842b01ae0314261810f01a6031403780250032167c2da8ed103b6122c28587d70e8e084440988ad0afe14bc0d28e4b035a02ac70c4df99bf201bc76190ed1d4537e61f38437086a10ac06b80c500ea3eb485392531bf13b0e6fc842b01ae0314929806f081204b4759c07103111f5e0ed83ff8a16053a1f3c3e70fae0ffa712c2b301411f5e215807529b6389444b8441888210ec21e90d68883430c21f90c687cf102403a84411fba0f9c3eb8fda9caf031400c80ac8faf01d40388f77021e01cc7e780d5018a1f5c7f081d9059a0c9c99787450f6a0dfc1d283008faf0354062931287cf102403a807108823ddc08780731f9e0ffc8ef82c10e221dec39e932f1fc20f9c3eb8f0d1bee0d949ee8fd88faf10241ff84410fae0f9e03a80711eee043c0398fcf23be1c4438987370e3e03b401e842b00ca04ec27194f31fc60f9c0518e971e1a3f648bb8fc91126509a220c441064a0ffc21f843b1cae1024075803d085601d401480191d66043c0e682030ec61ce409d84e31d850c962cf83249d870fec8634eb380ea01c47cd44419cae11041ff840900e201d47cb810f01d600f421580290032435c21e9059218601e41fd871309c64b7a72bc4410812031403a8019034e06bc72b80ab1e55395e20481a707fe10fc0d780751bea3cba6fcc409025a01c40378182888311040e6807100ea07447cc840900de04b4a8785b10309110621580d7018a110426148d9860a0c64a2191428883395c84583ff081203ac01e87630e2a01e43b0871f094e04b403a807300e201bc03281c711b222240c2851d0a5222ac45688b50d22131c34d862b0d76218c42d87d50ff6110428a83e7021e396437b8f171bf208a272bc59f07fe03ac10188d980ea10241ff87d7035e10ac44b8f27087a3cba3ebc1a71be90ffe03a806f081201c474f8e39021e0ffc46c8e57039a053c8e487631d661f5c7608f0501ca3b0a782c59f00de01d40388e39039a080c0d78ec3a11638523ebc59f00de01d40388e39039a043c0a791c90ec6031400c80f30fad3ace037807500e238e42048e9f07fe236472b81cd021e053c8e487630856532c76080f3064a080c0d381af1bea3852192c5a3064939660d78e589d2f024411386f69cb303940514e298dae0e8a46cc07500de05fc76143ff80de01d41ff8ec28a1b012c94b43ff8a1a236428e83fe937306bc97543ff885600a400c83fe91b314342cf806f00ea01c471c8409025a10ac014801911b2395c0e689b90a3a0fec8458eb51c2a012c0d780e525d526f602180e51d6526e646c806f00e2061246cc06f00ea16dc76147d78406069c0d780ab1c29143621580d7018a130c03780751d8610ac01480190a1a148c1ffc3ff1c2d143603780751d823a7c0388e391d86) (q (ReplayFast.packedGroup 6 0x320aaefd14b1ec5577618f831b0cf619bc27885db0d75524e3129492875b07f40da82af0759576e35586e8abb31a9c8f855d78d4e1a3c30c86bcabab149436255d3a8ae2d2aae8d45718a5573e09a855f2a5d55a65f88beb0d5655a437455cd97da4eb45f555cb9a4a570462555c98d721a3469282512272558aae3c6970d76189c53d55c585d2199aae1ca472b622902397c3050e5d570612895bf860a0c62adec6cf2b2556ee6b182510d9a26864d086d4ab731b3c6b28d5d2b6f202c41f95b0a9b712eca6d531190aa1fdc36a87a3262156d6128831eab2f2dbc901831f0636176cacb55b396da07f45a955b18b96190431b507382120c027f0c69117e6563ca4f863f0c1911be7f08fe320e6452c04d8fe5033a070c06e80db08de44b42a681c522a608ec340815d02e2083c1a883a2ab5f217c8a8855f13ee094487a55ada7521b52aa0cbb319320944aa055ab861e0e241b555a9843a16ea7f0c03100663f82ad3d5a3146e56962ae8d22ab47156c2af8a3cab4307f41eb559f905220ac3d187f72b2e0c725e2cbc3178a4eb630c93acab3b04d4a97d4472a5d566e34b86cf0d224daaaccc3792a4d565e33d84f0ab2b0ba41d655938d221b5442a884126d61e8c3fb885d0cda1a5c36090f509d6176c53655918c325272ac7cbeb17da5636320949eab170eac31f83730ddd56263d2832aab0f137c0d1854cab0b09349e15583860a5182ac0c683227955fe248847299b337e466c557d873255ee35986ecaaf31a4c9b54df38ade37cc7b253a5a74a13caabbc30f27ad2a866138627154155d62b7946aaae70f64ab8c49908e555be22d805508c555b60d292f69ee33dc4376556b98ba0de46bc55698c7e527aab3c6272ac555961af8182aac71b3c2e29561a256177aaafc30529c9527e36785c5293d187e315861f163555760fe8feca0ef41dc35f555b8cf218eaaacc6a10af21c3a945c13d2515555e06d83a2a28f16a48a386baa523026c27d84fd07a64a42aaac56f1b35554e1e9852309f55546346868f1851553e192896eaa9b0c944b6493f864a24faaa5c3790429552634686931245551e34d936aaa8b04b418d5543898e211aaa0c305063954fe1b9879ca447488c35f5537899254daa9ec69b1b6154ee0c7935a9653189c59455398d460de436e55378d7e21743f8880509da4d6c096818f038954d63fb8828aa67442c9ad53638d2e4d8ca87553183d204840d2552f8d7e54b642e879b0fe24c42a95d44309d948361b9920d0d7d54a6a7286c0aa4f1c24a2b55259bde3744366951caa470dcc8b6552190ba1b02a8fc8410fda21748a8950b0d755476885950eaa371ab430655178f320c62a8ac52b08b5330e66390f1198541de83b885caa1f1324a44550d89d6144421685a69d5f1aac9904eab9d563abaa84d0ff0dbd4a3e313928ea9af131ca6b5505898e4e5aa81c30528ed4a5694a83ac90f721ec35f463d8b96190431e55018dbe4ef44b054fb826a3d92a79c3ed2285536e29285b8a9af04d49cb520da41a45b29cbc69b272d532e3d1831a911f223c36f54c9aa1243daa63c7f90f46515aa5dcc310dbe3022441c83f11061b7210ac21521ed52de8a8831aa96b078406f54b38bde38b29ccc6cf273152ae1ab834aa93b1b34420885d240524261928908a6db4db49d6549985be199aa0dc13509e6510c18f54158d1e4c029eec1fd03654ee60448182a6a7113430853478d561bb29a0c11b02854cf60f0821ea6031b3c980531189da19ec18d53018b8a4e62975c6cd25d31a5c9b552dfa4121b02957d0f717954a8636686cf18614a5e07794c6a4cf1224a5b51b983aa46e26fcc6191bf10f9e07883e68c2b039430a525181de4942929c08d297548be07a82faa43301aca0d433181de0cc2907c1db2681477e16483869eaf0b3490c411f8942047a381c0ef0e0524d608289349d77129c75d4e8b812a3a2a022c0451ead38de21b8e36a32b075ca5a517784224ee289bc0e90145449616b9414a1db010c99e453f8aaa14fa870c0e92621434e16482a290f303cc43c487781e221da43ac48910e921ce242887290df0b2c437486b80da21aa430c03b10c13cbe11b8f2e9c4f11f471349f383da27ca847c1ed07f5422e07d934e9cb3010c72c508986f2212282cc1f324cd3d962ad93c09377079c980485980d22162425c0e310951e0e0278782936f07b499848f7a0b2023404888f7136e3d944dd507ba0e641ec06580af015a3eb40108476a0f741cc8f184731f5a008405850739f2e3f8c0565061a3c611cc26b83d30a01416647b8251136d3f968f1847307be4e3a7f1c01f00423f8615580dd08e53f6e37486ef0d020d942a64fd98bee1bd27e4c19d0a9d3eb60ce8f9d8a9a1a241b74f978192032c486c2ab006a11ca479c8f312193e5625182df01bd3dde24f93509ee704fc2804f718d060da27b6c25105713dae096831e9ed314642dc4e53842e16f24c3c19d1ca525f6116827c91e725f4046809111e609444c38f6585721e149b74f63861e0d327b0d36321e13d7e1c894bc9eab187412593c29ea30b541414f3380624d4a3e5c7cb0006003c9994f2f86660a0249ac3b7043d09ce49a82729e5b1a1c3094f2b81da1bd2794d1ab00f53c9e07e80ae9e2f0ab495046f5926a1bd2786c22729553c1602e81429477155c51d4ec3a142) (ReplayFast.packedGroup 6 0x13244fc835918b6540c6af4567836655b423385671ac654949b18d4c8acf119c0d985672ada1a44acd8d452b9e543c6a7559baada566aae1d577074656f61b4868323e709f430b456788ce2fcc8f180dd01b611dc0198035055647cc367956d2b7a4f2cae18d471aa2159c6b255c38d22570c6f651f3834e100c8f98bf2ac030fb467455258d9a57ec34892e91ba14d8e34893632a4957ee2ab855b1b7d56ee2ab855b14b118f626486cf0d22172c320869f2b6218f441e887f108e56ec36e558dab1a3502af0cd3f1a92354c2b4869f0c7a21fcae955d9842216f2aebc55717cd36362ab8d4693f31b3c3488d8d10aa0a84404935b031e4bdc1b6463d8b9613243678691100a20ec428935b13f218f2ae9c6410d3e1b6aae8c4c92871573e367910aab9b0c14ae4c851270d210e2bc8da28ad7092c883456789921b3c348949f282a1fb443682cb10be1fcc40193ad09da14ec9ad81330ace15ac32881910e96210aae1d3fd192556f68f180dd08ee00d415580db2ada1b3c348809b08ce351c436880326b6063c97b9152ab770dcc1818368ab5f155c2ad8c0eaadb155c2ad8d3caa83189c54c4dc38aae156c6e1553b806a0aaaa6dcdd31bd655043688232a87707f4acc49f9854227e29ccc18f06d949f60d28031055547ce09a86cf0abe1a448f987ed10da454440194572b6a324c6e5953b2b5547ce367869128762e7283dc2512ac53636a0a8d5893f3063c181836e88070694ab6836c836706cc20194952afa4c447d68d8d20f627e45048a4d149e285c52882510b8a57626c6cb8317fa361c6c68c651b26094435391f2a0f72f8c69594951a4a2d9c6938c4b0d4e41ea201c1b31a52582c0d98403146d3f6e2858ef6880749f47ed81b31a4a2d9c1288d2b273232841ac8c4b060a536c20195a4a9b71b3c349947ea73317143678add04a21a4c177939910561b542ef95a50c52536c66e55a384922bd293ecfdb03662d9c6928d2d0d2e41ee12885c5220e189466e95c92b4a3f8625d927c9fb72f8c0d9c1b326223eb47ed8bef1486573c6b04fdb83663eb49888fe12b4656bc522957d292a41eca7b809b2b76171412895bc9f5b3eb47f2849d1fb556f652095d9142956eeabe95bb147d56be5ba907b29ee026cade86cf29ee026cabe949513ee2dc45a095af2bae156c5b655bdaafa27ecaddc19d038a56bc09695e0ab474c44a4a84672b4556beb018fad27063f6aad1cbf117d6281cae68fad10ba0a84afd5597a9ee026c3778f71093a196c7cb80dea6231aac9a38eaf0dd211cca5183df0a9a0d8c3454fe18abe1b3c0d9957d0d22119c7f081350fda45449889569ab6a5742a22c30518b14c4609a855f2afa1a44ae9949f0c7e1ba435596009fc3157c36794950d22210442e95cd2ad106ceb0581b31486157c3488d5517de04d4add8b729f3b14ac36544efa88a13ca201c5292b510eb64eb8318836706cc1d6960b1f3a28fc12886cf0d22100c7f08a45063e13bc3d18a310daa536cad14fe188ce3f8451f8251148e56f451f85c508ce56bcac9883d142a18dc31f96069fc328fc52095c3107a20947aa89e0880728fc1288a470d9e1a442338fe108062914955852b0a5228e45188a3d2b46543442a4403947e094452386cf0d2e100a7f0ca470d222904ae18641107a527c41284e928053e761d681350abe1b3c348931083672dbcb0583ad1fc253dc5bb89f7026a157c36786912b0e119c98088550fda0a843ac87f722a2217c7ce818f0366565c2a495b3a8ae2d02acbc1f7026a157cad995970b7614a45ba4fe188ce3f845b75609849a2a2a7f0c69116e22ddc4fb86410abe527a1d6d60b165e3f841d68beaab1f007c90543ad88ce563c503855f075a5824b088bf0ac131a44ab3ca930496559a1d6c55f17e61b3c3488467179a4c0442a87ed10820de415087590fee217c3dd8f9d031e0eb45f490f717e2536c5f294f317a9563e3488bf3140e157cac74fe1ac122ee4b058beb0d6a55cc2338a070abe3f84a5196068a931ad404d95ab279615247f1942f2aee00dab04d609165d5846356960f86ba1b1ab06c56f0db5582e2378facac132fb423396090b9618dc41e882517d63d54549560997e619045f65607aae61844b03914b2795581e35a95730c1a18441f0827b08e6032c24896058602199ab01c1a1073a153434086ec98c7319c5a18c6118c618642e282510d32441a96ac30525a9580609a855f2c02515c3d087a30fee219c9e090f7171d580609a855f2a5e2d3aaffc5c30d3247c2afec3050d4e1c125e2d0f7178954261b586bf06e6542442d555b8f3620ecaad831aabf720ec9ae53998f7e1e343d183af2bf60aea8bfc6930daa1efc3d183190cf20c0c9cc8637054218fc1b4866706e645faafdc1af063d57e6a2c831eabef1b3434b9578ab2b18fc366885510361b543df85af28d6129c36c95950ccd57d63138afaaa1b206c40087f70d425432af9c56f0e1d5436263856f2a1957c618795ef8d6a0d42a63d4c71ec957b6263952baa56515aa80c56f2a0157ae1ad93b6a8731a44a1c55e9991257045d255938b8a1b3c34883050d4656fc3cf8799104e1c1427294028807564c35f885d10461e6c18f831909d2100aaf3c2512abf557c87b55e584a2539618294e50d7d578e35f885d10461e6ca0184e9063d5786a97855b2992))) (q (ReplayFast.packedGroup 6 0x18948834f6989763da241ec4672b6220f442f945f07a611cc2488f69230d517ea2f9187a6b6461c67251f19142525c6ac8b771abe09448f852918aba4a446a853d9871e565a948d5b70aba2db412886972a524e1a87ad5790fda19bca5b48a18d2e1a646af47078366135c2a689870e0e228494895e0914306cc4c38707148a1c1c65781b309ae153494888a10e0e2fc42338d4f0d261b3cae581fd1082527c3dd958a9143355c383c1b3130e1c1c9ec90f487d3171426b88230f3620eca94935d0c6e091c1288253059622844fa82a30c4a1dfca4883e507d2140437c812d06120c6aa94c4d72a514fd61248b10a7b3135c2a6929127ea56dc26b93d909f64e841f2812d13ae5656afc9402a7b356dc2e2852113ee28c412893d8aa53208c3cd94032c260c7a9fad5b70b8a15745b6825127ea4e84b0b812d2bf14fd62908ce327b31894883866f2a5143d60d984d70a9a261c87a516d84962a6a87ad29127251c1e0d9898727b245b434686cf0fda217c8a893f5275a57dc87a82510e0e525450053f58d9e57dcabc90f514da1a64a4a8706a2db4f6423381b30d9e135c2a6929122da32a4346949f0c7e1a349fa86e90d2a4daa9fac68d25d232c28b6c68d0366135c2a6818f0d9e119c3f688551082454442f87590f7645b4a4f863f27ea43d487b959504a255f45a4561789ae13ec1f294912806189c1288a80ab2b57dc87a8251174d4fd60fe93dd075e04b417490610922199a8b6cd4909ae15340c7916d03fa06d49ee8373075e04b4830849d2bee43d437782b3175d4f669ec81b3130e281a9ecc1b309ae1534346818f0d9e119c94887ed10aa217c412875917d22f340fe81b527ba2fac096949f282a140483082cb07ca11ec9d69595280619449fa93d8a523585423980350052008428e9290ac2b12449bd561387ca04b4280560ba8b60c7ab03d28f15855786522855d1a9d572e367869310821eec42a881b03fa16a46b2856f1b5e527c36c83aaab8f148427e554b86f20c1487b954b1e7e217442d8867039a1e6c41d87a50f7e56fc31b914507521914adec0f10b0156ee1bc90f72a96216c2d090ff109156de6a4855d147d566e2e2928f13c1391635a8e44ab1b35442ae8a46aa6f07f4a43539397d215745034bc5a306063c9c945678d2656b20d9c567036634a25c0c37922190856177910c836708542b381b317c644ec8f1847707a612741f0951b01ba00d4248951505561a4c75786cf08ce34b45c08d270b961a7cad88bc52a7620f41b98369060654da5c0cb812b1a361457b862919e5563634986cf2b6d54de42385311a412e0634986cf2a6e56dc3498d8520f62e02a9dc6412b62468ca0b55378d26362c83d8b86aa4b032cb02536da6da348294ac30f0d5e1a2a65ed1512b7d317662e855518bd318e1ab8f6294972dec2aa8b7c842b0854a9d8567036644ec8f1847701ba00d4019802107c20aac69593cb17c6312c34e8305093a4f2c06580ad01b603742338a4b23e61a0c1b4836f06e60694631879b063604b49b14c638f4e0cac1308610949744e435d885d0f36572c5bf8b8726b62e0210ac2150ace328210ad295197a159c0d98214949329242aa8559149529266b7855d14910856abe949523c6127437783732a4a34ac24885bd18c607dc10a5525893a124434986cf1a424db4ae2910c997b159c65085671a5654940d98cbd0ace11d489d846723c611dc06e849d006a0f7c1f08d2d0d2e4d6c69385bd03ee1afc42e886710761efc9ae83ab05420dccabb95bcaa4b159c692550f861e0dc28bfc37925a13d86a029490997b06cc2b3929508ce478c248917f196a32f465d8cb70d2e3d84659517f9a4a45fc6955465899a35aa8bfcd2126da1a4c367886d0fda20e442f917f04a2571c5c3536d8aaa348a9add5b10c324db294ac56717c52f16ad891a32ba5159e2b381b32b1a2f12895c2ef25a12f162b381b323c612449908683178a16f423b803523c6037415580db00660dbc10881a4978b159ca4a8bc50366478c99086830d2a11dc01080cb015a00d406e82ab0066036c233836f031e06948958d612bf64a5430c95371b994a5635d885d100a4d6c6a1512babf6371c368950e978b159ca9d8bc503665632414d49128ca20a25e2c1b3225611d42b391e308ee037401a82ab093a1bbc1b993210d2a1b3cabe8bc50b7a07dc94a8557189e329410a8d44a52b1b3c34895250cce0ba494a8cae978b4c84341957d292a119caeb836f031e1a4442a8841101221749ad8bc5182d563675791e2aa7706cca8e4a7584a2093453a55338abe56eaa8ec38f0dde3dc424e865b2a7611e2895c5670366119c8f1847701ba4c8475780350d061a5489582ab06de063cab6951d2a4b1b3cabc551daada1b3c34895331a89543e34888551082202442e935b0d7e3722895c477006a478c06e956d0d9e1a4423382ab10aa20241b7818f26b62f9a4fcc5571a7d18f689594908acf06cc8f1847701ba00d415584910ace16f406d821d0066084420145678366119c2b38d630d9a55b43488d4d2a3a350a2b3c1b308ee0f848f1849d2276159ca8d80dd006a0aac23389f90c7a5782a81c61b1a8118f6ab695030c7a1b3cab686912a3a352aa81c6912b1927e64fc8bf2a6c7083c0e349f98d9e11dc1f091e3093a44eca8d956d01b6037434884671a8e) (q (ReplayFast.packedGroup 6 0x3582906c2b3063d43d6adf8c96a03f1a5c34e8c989bbf1a6cabc4dd9a1ea19a433a946088ef480c23ad10710ba19e4a6f43e18cde4f221d6c1b307d211d41d68bef0d260fa423b83d307c2008401a91e3093a124489d83ad0366119c12e920d262254746ec8a5f1a861b4496d8d369bb336fc6f08ba31bb2378ca8d951504a236946ef8d110af2102c80f53118d26478c6a68a5f26223abcabe8dd1176237a464b86d104a256b2988d1e308ee0f7c1f08d4d14be037434983d301b6026c2338d61252a0e8c2809153025a063ca6d8d430a7e1b34885520d875a0fa40d9847707a60f7c280812d1a9a297ca2e86d10cd22e64aa58dc694bf15546a1475b8aba155452f4757827e140a1f4c1b307d206cc3ad875719b7148c66cc35d0d951d5e0d9875b2622261c1d68bef09ae15340c78d4d1486157434987570d9a1fb48a8882519b6135c6698cd916b2094418e86790bc6148c9c84cdb8aba1a4c36688550eb233649ee47578aba1a4c66d8bb31bd6094466c875727b93366096852327411d6e0d983ad19b235346b089870eb6290a7b5cf6b27411d6e26b854d03424f642ae920c8eaf1d5c3ad91510daa19d418e520d9ac620f6366883c99b30eb45f781b3130e0eb4aa98d611a9a290ca4a84d70a9a063caaa812d20c2140424e932107ca1bbc34a920d19b1554e1d695531ac155562ae955527ba32b2aaac6930eae1d6c8a886d50cea0c6aaa9c1b3075a261c6a68a430aba57dc6b14cd999b2334a9eec55d27b929a6266853a875b29a40d983ad08ee0f7caa9549784a2525a9bdc5692aa929a60d984d7075a55ccaa98473092229a460ec523252129a628f93a10d9605d4231470786b63d8a2a0c3790dbd100e128824d15010eb60d983ad080611d623a937a8807100c5f883ad08ee478c383957d26421a0c201959b07be00d40d984672b0e063c34986cf0fda21b48a88803183a1714af495b10a8243c433d8a69171d56c65cd95c118fd30766e48c1d1bb51c1e201870717e1566e6a285551a9d1c1e1d681b30e0e11dc1ef83d31ee529a6128945e8e0f0eb420184770066478c06d81a514d200d406e82ab07c2127489d84670e0e4f2c8f986932b7154ee1288566a6b71ad42ea868aa30f09441268a8894d3461c6e0855914d1461e2aa855d14c130768788dae88070eb40d991e308064c84341847707a60f7c019803523c63dcc06d88f7834a561a201c3ad08ee0f4c1ef91e3092223dc0d9840326b63dcc8f180dd08ee00d424e82ab27960f8401980db2276026c2338c3b034a454c8f983732b36461ca9d8c1d182615a44345187967e30b430c9186ab3730aca9d8c2488070eb423b83d307be00cc01a91e301ba06cc1558f7301b60374201558da2960da2a5bc6850d0252da8f9d5870d06185c8f9914b05c20db2ac3c36f06d6560e16e82aaaa1730442aa8c1a987730ec5078559181d30ee2aa855d141923de1d681b311ee478c248935b2a3a30ea9adc21d0b7930ee23b803523c6037415593cb07a60f7c280812d18761b3c87ac68d21e930ee61d8ca70d2e41dc35f825110ba1e6cad94ca79aa215546a34c3b9ab21a5cac18c830aaa31e247bc3ad0366478c23b83df07a623dcb0a957d2642127437783730d2a119c3678c3b194e330e346936a9877140409686cf28ba1afc83b950b10ba219c3cd87bf06360ea418282ad169215545a348f7875a478c0d99615075a11dc1e983e107be478c24e80db01ba44ec0d984672b1a171447b958718761a5c9ad9387006a20ec9ae82a12b8620146614c3bab361a5434e868b061e30eaacdd28f159523de280812d0d9e517447b85551a8e2dac34b954b84a241da47bc5c511ee354434b935b20ee552c1288b492aee2e82ac6c3ad2b1a06ca653cca72b2f1554652558d88ee0f4c1ef86cf28ba3524ac5c5551a7d2aee3128abaab0f171466786972c0d55a61288a7eaacf1a6c6d0555b8cf6517aa94c55513cd542e280812d0d7e556c42e54b784f2185a35ec68d0d79527e1b9836ca8bb1a343f691510a0204b4a859578a82b1a0c1b7470788ee00d48f180dd055600cc06d84028a93481435f43ad875a2fc434983ad0366135c38386cf08ce51746ab85c50a921fb4a0a82a127962d3c1828a89049a517a2a4c1b30e0e0eb4ac384d70a9a06849ec8d5728ba53dc12885c50d26135c36784670fda56e4a2f85492889525e3f6945fa2a2209418e96130bc551764c395e107d33da428e9290875b0fa43838b2f075a2fac3469566a30f1a34ab1824b15490fa638383ad03660fa4367883c91434a3c539483d8d1a4ba21f4c4d70a9a06849ec8d590d1a2ddc83d862715d90eb60d984d70a9a06844c383ad27263da45f585c527b22fcc5978bd50d2e189435d885d1046177c1258a92875b06cc26b854d03424f64a7b88f32b0e261c23388a1230e3da441e8549148e1a5c1d683e9270d0eb650e83050d7e21743cd83aca523135c27d93a123e30f4c02f83fca30f22840d984d70a9a06849ec89872b6e563434b959a914306cc26b854d03424f64a7b9587130e4a447b4883d0a92228434b918716de2d745a0862524063d8442e83e50f3614040969456a30f135c8c383d307fa017ca4251878a0204b435f885d0f3655a2450cd5916ee33b462d85c504a21894a2e483d89ae525c45091f1107a354c5b8825119ce) (ReplayFast.packedGroup 6 0x23646548d5926f634cc5f586a10d261c3c1b983790e0e314a9ccc8d92d664e64a44562187da34b2a8ec25105de0ad29ccd6210aaa1a3ca29884110fe54742b490892732171429f85352bd6313229ac55510da200c420887f0d421b7c90b96c30a6959c63569670aa3b155434794531016209c43688030daa1e8c5f98d3b1ac62ddc12892172b7e500c0c78c5b07ca0c3c357951d2d255886a298cb10ad215543478cad1946171435084cd0e1e588488496c386e6063c181836aa9132364b598ca52912351aa75c3e52a3952266978b6b17ce15bc12896bb189e1c1c1b98ae10dbe0bbca7553cf8ad215541b4836f06e6063c387866d09794e6669b8c5729121b7a370c5690d222104370887f279d1b862b48555108221b443f880310721b84a20863906e64e62b60c3e50bc55afe35086a318dd5af612882b898bb156c62e52998ad24a62b5dd08922cb4594adf56b98d421a8c5de56b7827e148c27e52a584a24a92441c8832d6b171431c56b391b205760ce96b10d021a24ac3836f003e452c0e2846f2aa6166c9da80cb06b602b41a8815d038550b6a169586836706cc2a7446f833a11bc2a756b1833a4e3c2a895532c5d18f6367863cad5f156c2aa8d70ad5b156c2aa8bf6ad571b443678b98ad530944b53d3c928995a9636886cf1b8d5a863148828ad3b442c90b45f984d217e2ae7d5cf242d59f68af84a3268d59d624d8594a4f701d493d52db84a251fa92dd67d24b5236696d88d91aa930761248b1c91b34b6c46c968f2cea562c60e8d24aceb59ac3678beb0d2659d296dd2db2d3a5a460ce9690ad3b5a549b64c1d833a135c60e8550a5b72364b47966b0d725a74b508d291a86067426b855125b64a42b50c68f0da22fbc3f691512d415a8e0c79216ad432dccae08c56ad3f163c2a8813f20c15a7646c966b0d9e1a3c3f691512d2a2f8c62595c116cd4dde2b19377268d5a56291895091b35a3c46c8d5511b259acb4a569bab7e092456956958d9e156c3488beb2ceb314c5b796950fd923662ad966b2cea58045f78b7318ae094446c8d36aceb59ac2ad969907da1b3c34887ed28724544263967517c95a6636786910fda45445ae8c3d2b822f52b4bc3ed17a95a56572915128b9498618284cd24c15a4eac3836f006200d4270942eaac71a3cab1569192a24dd4a38568f8a562542b46d2412686070ab45c6cf10a9440635f91010db95a260ce838d0766522c0658f970b363f22b43c69b26c95a1606d84c2ad07102c86d546381ba0b7ca31568189461652b3fc8030a79583e341960eacfb201c3f988bcacf71b443678d42acf314ac66c56778daa1e8c5b58c4f2b7e0924570567596d23134a2e8adeace713b4a8d946aace30d6c363566fa76a031c0f2948aa76b0dbc9da836aacdb00c401a84e0a6eb05fc9ba566b87321c1ab34c2f305d60302b33c2ef29d959965fe8bbb0d9e4ff2b31c55b17c55986065859aacbf210443f86daac330e3cb0c565d8746454ab2dc6cd0d9e37bab2cc49b08e5595e09681c0986b32b4b268c349fc71a4c0ce8dd926e604b43df81c50382007c0fb958707561a241b985511fc60db2b2ad2eb18314afe95f8138aca70c148b1565197620c3c1b583730f3a19bc18c8249164d592e349945327b2592aab6d2171a75322e34993d925d6322a9b6d56d26d9593e9fe8bb8ac9b1b3c9ec564ba5d632029c6d38d117959260c8874f0df945268a486bea4b7132425e41c58382496c0e25647a796452c35995b8ac8754540cb9642ac8b1b443678dbeac870e64abe94bd2c8319642ca54538d9e514ab1fd3730f460c6433a866f26d55106264944092b30c944ac52a5a54a0c626e0c55b0aae3702b1ec2ef075158ee6e084c91b0158e63c18182aaa70334aa943e987d2554cb1783e8ac6f025c011962a855358941b4423f804e08fc15480deac6b025c0169586a2cf04fc8b3932d038958ce36886cf182958c634e869b177958be24d859a8427561c0e081c5003e084c05652df8d1a4b7ab16c55517cd58ae1b5836d01325892b14c09701320db20ccc1992b0d577e1cc86b32c260da40b295deac4f2e6c90b8b8eac4b0c5418b8036a7d7043c04993ea841b08340e380f7030958661b6836b01321a0cb0c51638d26458aac0d5812c0d588e1c783baac431b444368803242e328ab0fc3730dd9587636886cf1ba14dce4339372ac3715546275619871e454c1b6961785be1baab0ac69b0d3a31b2b09c30f07321accac68354a29b0da48a6868aac0f0e3c37655e987a611ca8b4c6d110da200c2b2921728d6063c8b454178d9e377a8e8c06923a14f462e5864127a2505a9ccc2a12731574609f85210a055516262867b2a89572e0c7836a89eb1a0427a86c4ab8753ac36e55b98712318aad9c249063156b6309860f2aab1284899555381b207cc8a9549faa720de4a75548986e61c1a29fc5550d9e21b4401880b107e15a429f9489031e19dc336863b0e1e0a84a4f554b825a5182aa2d5450a011c1e357830f0e0d0ade3c487bd07520ebc1b981f706d2071c150809d056d54762918756a8a71b343688dd285731a4c3f6880b22a21e2c18e82b9013a514aa8dc12d03ee0702a8ac30f07320daaa6dc30f07320da2a2ec2492b7d4f6634e9578a7231b44ae8470786d2452c3834d758ab615546ba5311a7960e24aef52db8a46))))) (q (q (q (ReplayFast.packedGroup 6 0x3d94b64812d026e04cc2e785d103821be40fb83ab0b520ebc1ba83770ada0bcc8ed4da586e644341778b1e9b3b1a3c6364d81a42212b26bfc18f05420c76b45886d101220e429e831d0c7123c62ad868f2c7e21049c885db2a4123be2648916861b5aac2ad868f166a2cec47888ef165613242e2869d21ee21743f88851117a13b4185830d07d60fbc95f4c8981ea12ba610c68f184231b6128963e984358cc9fe8bbe94972fc4ae08c588c771f0438e45d9904e38aa18ec5630c7e1bc200bc5d9063a58640ce80172c8a591c347863b2c2a292c6d28c0518da36642e283050aae47ba525c31d2c8e005cb0c819d0bb218ecb22868f098e292c6108c770aae551a610d6450d1e245c2e295fb27b1292e2ec831d2c320674b2380170c76585460f8b3712272a6c8b68627220918eeb22868f02ba37846d38c212c76370464485c52731176618e9619033a005cb2296470d1e05746bf8d8116fa359c6b78c5f0b8a58542668dc317f1005e18e96472c3206741c78a4b0ab6176400b863b122631cc6ce86d127b1244e34786cf0b8a244c2648917168a41ec30c87ad18e1245e34e95cc92274f64635463b8ab658640ce818f0d364d943479417173231f4128830506321e8c9b94017ac8e58640ce818f071e1a3cb199631002e302460185c509924e1c402883b10a212f4181856306d21bbc150863f0c71005eb199365182a2efc2e284c70ab60e3c3478913122e43dc42e87f1107621447b284eb06060c2c08983eb07de0da400b82a10fc218e431d8d7d891211a2677d61d0d1e30d42e2969d1ba130d63f688552d92202490b8c7e932b1554a3f431d986a05744ca831d19de265c64386cf1c5e35f2643cba32bce321a717c6d32c2a1a3c2e295e304a22e2c5a484c72b9936de71790f69afb1a3c3f6954722a22e2cae08c6c99df30d45f4431d82ba37845d28da71842094418e8c89132f54540ce9642863b131c2e286cf0d1e0c14354831d1be926566bf8d81196e26544cb8b7d17f2359c36785c504a21a6c88386190c4a35f467787ad0ca652541b9839d07360e6462f8db725a2163c174956d01bd30d661a8a4b0ab61a3c2ec93a72a8658fc12896ab27b2551cb218b44aa87292c61a85d9274e590cb1893a72c66156cab453a78ab63f8c2ad8bef0d9e0674a8a90f58d1e593a2ecca4b274e1a3c2ad815d2c3a2fc43f691512c8656c4aa193910b8a176487a55438d1e156cb0e87ed22a256c42648c592b7e5b241288b8ea74f05746b0815d14962fc40ce95150ab61a3c36785c50fda45449d38251171e550c5a753a782ba0674a8a95bf18b130d6b048a4b274e156cb218c34ac130674a8a8a4b274e156c61acc35179955b625f8666a74f05746574a4b82ba34ac9d396432ada5ab452595e718b9573e37581972c814e9e0ce95152ada598c62583050d3a1afc4338b6704a24e9aab6c68f2cca58fc1288b832c9a2d0a3c5c78b05420ad2882c6bb220a5132ab4c68f26d554d63fd885aaa17325c63a95cf18fd510ea2184f0a9d71aa4182875ca8bf0fb467152d5aa6a500a1f4d6192d6105761f48d4907d205746a652018182203c2bf516d84a245b28c6c30f2b1a3d8a6e1c25111830c14460431d8b8a1b3c34784c70e0a20843cc940309d20c726c1cdc31b0534c635084cd0af248043ce415d82ba0fa496a918d0e0e0dcc6a8945f17d24db4a858b6d1a62094435085790f3a21fc41194eb2805542e0ae83e91a79517e6a8868f1a7a5564698518d87d22db41f4815d231906660188198a5ab5a5496a518d8b8a1b3c3478be918a2094418295bf0f3234f48c68d30a5671aa495995bea5ab0fa436785c502ba59ac6db868f28be4b5435591712d165a6440587f707da209ca01914304a23012a2fcb3717262d245c5855709924e66b6487eca5ab1a3cad7855704a2366463b95bf0d524b526dbc68f1ade2fe46b38c5f1b6e133497ac6a9060a4aca8c6c4cd0d521c126dbcb7d2b82317a0aec19d02ba5864b44415dad22057246cc2512c110fa69cc835907d25ae40d388d91b6e4634b5f96b326f65abc34996c4a31b5afc9bd950b06ba083cb5983bb17f60dcc348870e9b6f514c1d28db11b9637ac6158c93099a15942aa8693060a21b4a3b88031bce485c35692f5231a362a1f4d3992d660fa26b6c3050d1e5b24262945e87d34e641f48d6d2d724db46db543f849a55a26dbcdb70d9a1a3c1ac88410fda21fc8a8956d0ad250fcb49556d98fa57045cc4db78d9a1a3c1ac85c50fda55b429f853516d236dc626556d8d9a1a3cb3b42b984a20c1415c4d6d87d24e6446c96b92d6635b26dbc251197935b6a29868f06b20e940d396c710da200c6db868f2d8e1fb443688030b8a5b0c6b6956d2d964bd469d56cb8aca34ea6dbcdd31b6e365490b856525eb1fb43f98841102e3d94a3585a7254e072c07992f49adb35b463484cd2d930c143548846ad8f156c2aa8d78ad8736846408d792a870c143549542ad734e6446c9689833a5ac4340868906d60dbcb4486c687d35b0c1f496b8ad8b1c3ca1fc373287d5ae65f38bef0d9a1a3c2e2853f0a6a2f921f4d39906b25b0cb5c868f11b20674b58868909ae58d41b5837307d23f24b3185630e1d5b0e46c8bf2ad67463434096b6ac13582459f56938dbe212463954899eaa2a62a1fc35d287d4e66b5993992b16) (q (ReplayFast.packedGroup 6 0x45f42d64abf90d21744afb82b8911f0ae42e886970d9a21a4447936d2ad1223e15c819d06d60dcc55f8c0b0d2e223c5bc4abf833a1a5c12881b30ab630d465c85c5251e2afa61ad4072a3641da0d9c19d0d2e1a3c38785630365174643482b90b9e37b42e88b991712171434d8789a51e29fa2e8c5cf1bda21a42e882b90bc6514c6d0869b194e55e22f1c2510732536cb0986b3027e577c150918d038e05b404e85031eda4a941f287890cf2178a434c2b90d1e30d436b88691bda58b4b2a4c97a8f2216a434cc350dae0ae434788692d5a5952434c2b9033a0dbc150836b107f0dccb3186d70d9a1a3c420880b10d221fc41f8563297652849ae4c358ba2173c6f696431831305e61a8b7b1817156cafb45d1982e0ae42e88c0b1bda325c5aa8b472b76271a64bcc212bce586a605c5d10dae1b3415c868f181630d45bd8b890ab6551a61acc210ab6369a617d5af1841305e2e886cd05721a3c60b8ded179e36bc5df4c178ba21b5c15c8c0b17ee56bc6108b34981706749da9553036517462e885cf057237b4460c9c70da62dac6358251027e302c2e288c1098a19ec28083e52792500a605cc6b1737579463e48c18d1e230462749c798d63084b5595788ba3173c15c8ded166a58b461045358d1e09443f6882522a20c7c18c812d0cf25b0428044bd84a20c1495942b98ba21554368852f0a7e057434782b90a6a1fb44368803138e15a49e782a11736063cb1384bd04a2131433b955a97371a3c368884110fe0dac1b995590f3a2e3c33796bc938f05742e882b90a6a1554368853f138e063c0ae85550da214bc347886d1006485cb218db8938f1a3ca8a836f176a0a8436a878d1eda0274a2a45358aaa1b443478c2f18161714b45880921e2485c29a818f2a2a30ca15cc5d102ba18e44e3818f0571271e2aa86d10a5e1a3c5cd89c704a22e3c2668c34973719dc2e28cef1b69271e2aa86d10a5e1a3c3f68cbd2a150ae60ae85d10c721554368868f06de0a8415c85c5138e09445a79261171d0ae65d882b9192d271e31c85550da2057434787ed22a2271cadf8b4e938f5114b5e45d1999214fc0ae8ded2c3a2e6c6e88d9f0b8a271c60b82510ade35b463f93cb0542452cadc86b51b9e19042e895d29adb17143478d6d2b361fb24e3c15d0a7e37b45cd8ddb1baa094489e838f2c8e0da463f8305041e271a684c42f0a2133260ae853f1992067460b8b9b04a204fc6844cc9999214fc0ae868f06d637041b98d9f0ade1a84acd870e9993370c6644ddb8a7e05746f68c16999333240ae8ddb033a590c6ea4ddb8a7e0574a8a8dc11ba9332629f815d1bde067460b961d173637446648b0d18fe367c6ed85c505de35b415b4def8a7e05741b58dc106e6305c5cd8cc9161a31fc6ed912a9bdb06746e04ddba87e305a6e1c13f0a7d37061b584d7130e5ac4372942c9b5f56ec9fe4c6b8d361a7463545e3904a178a684c15d1ba22e6c6648b0d05de0adc412944d280618a41f295d11a11369e2aa8c5d2b7632d2370d4530dc12d465ce84c911e31a3459f891716a11b863138aa5157254ec545456b8c4e15aa2e7c53f002e173ca2996c70dc2369c4788bf29b4f2e746ce8c189b4b1a34420885d255e4f646ce8b508dc35b1c3468b871b2a3004afa907a8b9f14fc34680171a5a156c2e78633976631b461845cf8a7e005c696855b033a0dbc150868d0d9e1fb498087f308ce15447e484c50ac659ca29fc01702ba596c2e78ded1bb636246f4855b0d2218cc34483030d0e0c541878c910d46210443f8da51b92132429f92630dc1369664886a31bd206749c785510ac6574c36d8de50c7e55cc8f946338b9e057400b965b1bda376c6c486911bd2156c420887f1b4a372429f86e10c6614d46d74da5833a0dac1b986df1b5d3356ac985668b9f05742e78d4e99830c143518846938f0a841b283bd05d24a8c18c463982ba2fc22e7c15d0d1e005cb2d86390b9e2ed45d88b9b0b8a14fc29a8b8e8b9f057400b85cf2cb6271c187855b0d1e1b543d18a4a938f057434780172cb6173c2ad886d10061b543d1884110fe18e44e38def185e3744ae085692882325c0c79650938f1a3c0ae80172cb6173c2ad886d1072200c36a87a3108221fc31c8d6527a2292c6a28d5d0dc251049e786b50c7e063c8a5860f047a561a31cc639132f005c336c6892d6118e60ce9587003e0dac1b9815d002e173c6b281c5025a4eec69c45d1a34618e22e7c15d1a5515b6128868f2b820c1435196bb0f321c142b184c5271d005e00b8d490ada005c2e79619031e0674b5285d12c8e173a2e8c5d118f25a1c63745d1ad5e1a742e8936527b2301a2e8d5791821173e2b680171a4a156c2e789c72d4a17443368997191d19b62ad93fe8ba35a942ad868d0ba20e64359951529b6063c150954726d619ac336831d1b351746346855b0ba1271e0ce9515138a3f8c61349c58d1a1b3c2e8d3fd1786377c63745cf8ab61a3466986cf2a8e33022b6c01702ba376c6c48de90d22156c367856d2c32063c0ce8dc92216485c6d7456d82ba2eb46148de90d9e376c2ad869110aa20242b68dc90b9e5454b518dae8b9f2eb46f486910ab615b46e484c90b9e1b3c648830528ee1eb46f245cf99aa1b3c6d2456d8d221b3c2ad88410f76215440d87f70fda33544e389c5033a54546d78c91098e) (ReplayFast.packedGroup 6 0x14fcabc95f72a7914fe34692e91855119e187958b13890c760d9831d2b160bac0d986cf1a660fbe3469546863b005c26b83ee85d706cc0ae8d56836705740d9830f05d60c7460f8c871bc10c7629f831d08ce0bac59b891318450c7618e853f88ce0bac0d9830f178a2db218ec1b305d60c74233830f06062f0434e8c0f0b8a1b3c34786bf10ba21442668c04863b06cc0ce831d0d1218e218ec53f002e0bac0d9830f063a265c2e286cf0d1e1e2412885c72abe317c2ab8c768f132df45a488ef1725171e3678c8a863b14fc36782eb03660c3c3478bc117f2265cad793fc85d70c7417581b3061e1e242e3888f11fe1554480cc7d2bce2e6247fc1b305d60c743c485c7111e0c3c18188f18d1e4dcc3d1831904a25aac15c488f861e0c0c344819d271e154424d9061025a518434d869d18e5171e3c4831d05d606cc344815d1762171cb2d888f0cda06ca2e3c78905d605745d881b3063a1a242e3961d111f37442aa85348b8f0c740d9868907df067431c431d83660c3c29f82eb002e407c34781a70f1223c44cb9453063a2e645d9890111fe2e0c5a684c90ad2245c35f85c70b92217442d87f1100a43fc45e84ed2882460c1f78133111d0c76a29953b19320c7463e4997932e06ca478c55b18ca57945c148c18d1e0944aaf92eb1931223e0ea96488f130bac5f7467b8d2e178e9478a7a861b453c1e042eb88ce06cc187868306061a2418683e90bc62304175867b0f121714367868f111e1a5c9478b41122e133453e488f972213344784789911e2e7233dc5c50d9e19ec2aa8a5e85d723040d98683061a1a241f485e308ce1714367830f06061a3c17589950d2e4a3c5398a7d0f1229ea4cacb51170d0bae367868f04a2265463582ea918306cc186868907d2119c2e286cf061e0c0c347963111822cd45998b2b099a36da460c1b3061e119cb18856b1525176626495c8861b0c3454084670b8a1b3c0d9830f06061a242ec88c10aaa2bc433dc68f292d17661868a8108ce06cc187867b2c5a176233dc67b16691766540846703660c3c2ec8c20861b2a0423381b3061e005c18689c72d8e155460b49c7861a2a0423381b3061e0c0c4e38af10d9e1a3c96d430d802e2a0423386cf03660c3c34781a72d5a59946d2830d157e30ba540c1b3132e1a240ce96b10c735a7c9c745e3871e5864ae7960687d306741f4446788ce05745ba44678c7206cc344853f0606094418c879f104e500c1f28f72836706cc2338d4c87c30f842ef446796f2119c34b8b470b8a4a3c0d98ae288cf2de45a381b30b8a119c5c5869b251e2a02233c1b31aa22d1c5bc84670366178c5e2d5e718a12e8e2e98e3096f306cc0ae8d4e962b21fc44088230ffe513468494029013133442a955910120dccae5853c88cf2d1c0d984671746094429f80171bc61a5c23b86271629119e23385c50a7e2d1c0d98b790d2e4a3c57986cf0d1e4dac2ab8c0a96f3119c29f8017168e06cc5bc4467802e119cb5884c50a7e06cc0ce95ab2c2a17143678b470d1e4a3c48b8aae88cf06cc5a3853f002e119c5e28b78981735bc5c98c0984a2578a5e2c5c50d2e4a3c2018af32bc657da5bcc68f174e360c6364467802e14fc5a381b3033a0dac1b7837305422de434b846696f32e9c6678da904a21a6c61a49138d2e244a5a3c1b317d12c663138b188ba347dc289431d8aaa174215cd3d9169906ce18e81b305722de45a347678fd61d9a5cdc8690d7d2de62aa95f6968f0c740d982b90aaa1b446ce8af1168e15543479515031e5a1c53e824d2c7d2d1e6ef8b9095e31b4443dcddf27b22d12434c85d10b6201487f8bc50a7915ae2e2856a863b06cc2aa86d105721a3c18e88551012155436893fd178e302490b92e9031e545461845cf8d2e21ea18ec1b30aaa0ae443485cf063a1a3c55f85550d1e45a4606431d8b8a1b4434795150732536cb0986b3031e463409f82a102da13f4262831c8b9f06cc15c868f0b9e2afe2aa92ea90d306cc2ec82b88cf715545998b2b0aca43dcb438865031e206c8b545d98aaa1b4487a454f8bb2177a175c25129ca3174b2541b385d60ae40d98ded0cf621a444793cb229656e435a854f1732373412895fe911f1a5c44786970dae17149478a7f14bf579cb0d964a90d30ae417581b31bda19ec4348dd31b42171434d928f161d21a615c82eb036637b433d838f2c8e31ac434888f97362e62434c5c5251e29fc12895e7220a18643d68c7a8cf719ecb168c190d1e5504a4e467b982a2cd41c7964706d22efc15090f710ba208c41d96b50c7e1bac3589489182506ce17582b90d1e173c0d98be70cf64f2c8a595b90d6a153c6ba95911b99153e34b88692532153c5cb486984a2441430c8d408cf71b3433d8d7527b231f241fcb7b168e2e243c4c4c7122d19ee34b85c5251e17442ad8af08ba31a3c975454f8c82186471641b38572173c0ce836b06de153c1b980172d62131434b86cd0366156c694819d2b561a3c2e28917251e2aa22a7c19d054220fa233c6bf10ba216c41d90ff26ba460c23385630a9d0bae15c88690ba21a5c4478ded05d62e642e2878885d72afc43482510ba2223c6f682b90d2e565c35f847720ee217442d886510be1894096879b107643fc3fd881b056e0c6417582f30cf6297c9b78d2f0d2e15bc36f851109520df41d3806d0c8a))) (q (ReplayFast.packedGroup 6 0xe3660c95e719010ae600b82170e0d08f611e86970ad62aa4af38a94847b3004af38c68838b067423341b3802e512410b88ff071e0da41de82fd0cca0aac729802722b905760d9815d061e0c0c10481c5120208f447885571a5108f63688bfd1676155c52f41b383661b3c0ae830f04121a3c0e2823d057209445b5855710f50ae6b1f955f0aae313a11ec6cf0d1e575cb2741c5802e1a241c6853c83670574187858482bb08240d9815d1a52071411e82b90a9f155c6a142b9abee2fba11ec997047905760d98209057207140ae854f0aae2cbcafb8b768a9f2e7459a86972bee50fcaf1415d841206cc15c86cf0d1e153c2ab8d9d17e605745f2454f841206cc15c81c50d9e1a3c2a786970ad64ba46048a988a9f1a3c60c82512c7e559caf142b98b8a06cc10482b9170e19ec59842b98b8a082435c8be304a244e42a741b3841206cc3198809138e2404368855714be0ae459d4a5f8d1e4ff46368bc69203240460a49c78c6606cc34786cf138e155c52f8af12c9d297e2ab86cf0d1e4ff46ce8bb8938f1714367868f138e20fe41f8b34938f30844e38bbf04a231acaf149c78d3a271687b856b10ba1e6cae08a9891072ff45c195e718c9202631985858b0a2d9a319c8ff002e58d4b0986b307323afcabe888f231a0844404458584122f8c128955f18950fa61cc87ac847b1a3c31942138992131c65f4209802e082434483030d060c3c4418213042e244cb2d8d2b061a0fa45f88d61042e351426485c50d1e161411e946704a227145da458587da33ac2b6c52723f50c360ce855129ee512410b819d271e16242c2948b061a13042b64913871e0ef43c4c6610dd5084e18786890d1e1e24b2d853d07d2244c5f88d610b8a35142648213176a1cbc5a742138b8a31646b28213195d244e5c28bff2a76319a3c4c017071a58744898bf11ac217143c48b750992171462c84bd1a71244e4898bfe8f13367c2638788922758746b58b851b26319c6bb84cd122522f629486c49107005c29486830d8914f61878689002e06749c785510b12026cb2e80c90422522a237c52925550e362c3938e863b2204a9c423da5aa22f2109c2510d1e1a8c2b395c12d760c143d185310cf90826104823d071a11bc1098d61002e085cb2d868f0b8a35941f48d451a722fc418e85790d4214f462c8707871247f22b6d3750b7d084e00b8209047a0e3410b819d042511be104823d1a55119e00b82170427561c10981c3003e506492083c102f216fa1c6c38d038a3514b2d868f1aca271c69c41c5833a119c9da8017033a561c00f81c506d60dbc16e914b006a009cb1a846f04221614b4685bf08e605840bc85510d020d42233c01701b616247f28fc8871b596c3478d6b1b2e0e341f4815d1aed0e366c985c51b2e35ac3508cbb13362e14b2d9635002e06741b5958706de0dcc00f82a122960b740e288830c82363c5ff846f042215b4b4685bf18ce05840bc95ee847b005c11e8217071a065c0ce91770a5247e21c6c017042e58d41b5958729160e3401380cb06ba0c3211ec23d033a514c2338d431a52358c69b868f138d119e11e819d28a6005c23387071a3e155c69d8b6917ca09449c88cd507da31345408cde8e0f08f40ce94530d1e297c4e3870695031abcaea47078af21a84266801715021abc38395d506e61e745b38be319ba094458a4a81899a17146258b67097a2f8a52fc4cd0b8a08f40ce9453002e34b46c68b7717e612f462d86af15da575467683ed2d41119e69785c528a6005c6a38d21098e297c35782572baa0fe423394392bae2b84670943f0c52407252fc4c70d42297caeb8b6b097a313a52fc68f17ce37d4627423d802e0dacac3836f2cde08f487e9294900f065caa9475dacfe21b229ed6c9060a201c3ae853d0fee063cb2b84ec94971a842e886da938f155c0ae49c58d421a8c63a49979ba6155c6ca453f8d5a5752104c1b30a7e08241f4cd450aae34aa104c8ff036658d400b86ab111e265c2ab897107d2162c9af82090a5216fa4cbd66b0da634846a18c4f1a5e2dac2e284c7097a2f9a489c5c5097923fe1ce819706d520269af8808897b1a3c25e48ef87da33aa447c39b0cb61baa404c16d0b7d1e263478c7f25ea56c2336c58b0ddd14fe29f86ab16ea06cc355961d0d621a3c6ae880b104e3d54575453f8cda2dd429f866d063a1b443478d610b8a1b543d18a4b2a2a536c1cc8d7e8cdb18e400b453f836614fc6a246398a52254229fc53f0d89171e10485be8a7f14a400b446787da33821f4d3830dd10c762649464856f0e6cb0b83688367005c2c38fad1f9105762bc8808802f06cc6a481b3056e005c2aa855b1b8e0c746c3401783660adc6d6815d03660adc6f4869b184e005c18e96a52af10c760ae81b3056e37a4613888f1bd9005e0ae81b3056e37a400b8deb0d2e361c6d684c70ade0c7418783e91736371a1f4c31d061e0adc0d98d871b5a131c00b8deb02ba37a40ce836b06e65404a8d9396863b05740d982b71bd22eac6478c27183a557a15bc53f063a1a2415b81b307d2562a18ec53f03660c746f6958a863b06cc29f82eb8ab6349215bc2eb03660c7415b866d08cd0ade18e82eb036614fc2aa85c71bda33146e58b950d2e1afc42f813f056e0bbc58345c78ab606ccb578d8b1ad2067434b95088a7f0c7417586cf0366) (q (ReplayFast.packedGroup 6 0x37c4a308383007a1ec438a807e87031a5435986bf10b61fec28a885d0f361a341d289331b4a1db434a80710bee17d41c087050dc637fa3b6c07300e237ec38285e91f110e06038806f0bea1c146fe8df106320e04144876d1cd5369635986810cea4e3c452855d07dd14164bb85650ac614146a6807500e201cc7c186b3126609a446b4d4d8d0235326d0c4c70a21367e31f87069b2f17dca594c978b9e0c9c64b8e3a9b2b01c41938f8e9b2701c4037812d026a060c10788b49b1f01d403780731cfa05e40bf8f4f1f9e363609a81371b0f03ac10091e700f5360e60f8e849ad735ac4c4496d898e156c03a807300e201bc8328f9f21b235d443f88850fe2206ca8684eb0b4e25b46bfc3e5094e11726bac6950f3a1b6c19385f712721ad44e64d6f8d2a01d403980710f3a1b6c1b9863f0c2252ac35b4d6b92ee35ac14d4d6d8862432a319c9770c6615bc2b4899e9ad71aacb3c8d69864a34226a8cf8511d13536a7b854a9a8701d4039856f0a162744474826920b534264ae856f12dd33be2909044999f27542b789a4999324c42b7893c8a93156c2a44cbd831606241078142997754e429d9144997301d4039903f1933142c8234c8b80e601c4343867f06a1321e9ef807c99031ad45be868706a931f616f942f05551f2e30487ca87cf010c1f34c75858a48ba639c55f2b492926a998a4898db07cc745404581ce0112635c0e521d93196349955098bf1abc87d4c5d8d2637d262dc06b29a115de0348576986b0b448d646ff80d21bfa618c1cb22e530be0e79336984f01a4a7f4c238bee475c4bd4c21839a271a60fc43b008201ea429d251086a44bc4298013000a4cca60ec8410fda1eec8a8920d075d30663478840982f169c9de879c982b1a449d24c0f8ba644ca605c58d0b79302608391ec980b1d2c9f942b78dd60b7c15b836d024e06925ffc51d09f92ff632c937e8b17162c9904bc787722f1616c941097831474ad44bb58b0e16f25d8c1fd0aba16a25d3c097013615425cec6570ccd2e6e340868302552e5604b8099019a033c97b9636968f03dc05649959f663d248098b471ffe40a40eb899497271d2c3894b918c0e1a2a5c5c217038d2e162b185ba970733742ad8ce296fb1ad43094b47a0262d1c8164b798bde2b525b6c56f23d52da62b193a307552d46aeb8be2969f15a45b64b41968242c233dc67b1aa12a8604d8aa0969b07cc1b54b49969241b478e82b120092d265a482ad05663c625a4cf11055e3ffa5a3c6d920512d0e06180cf06012d0686686d921a12cee06e8b149667031cb424b3181b246c258ac0cb06012bc60239136957f0a3483e4aa187a600da54ac68d2939297e005881c938f043c0a749c587be11e24cbc99706bd1c26384831893830d344cbc16d06a9265608892f9244e477a4c3cfef1da641fc7d0884f20cd2406351939a91ff142ca104207ab7e48749cd4197832e0e5c103815703e923c635a883f0d15230601e807a8b0b1614732917b1fe92286124829c912f049434548938a3a16fa41fc311107d220e02d924090f70324065865c8c6f2e9c5ce85651721161631b8584907f0c4c01b4809892a130a403ced51f4a3fc4840884f20d11f2e171827e8eaf1a5c88042a5859e0a92383c69711251b8603595188cf7156c696463785260a1c73b4633938226d42b289a68bc73aa483a828d20911766344834c8b8f15bc2b48afc8b0b40cc8bd8e908a7b01b43e5453b8f522202233c46720660a4474844c993aa23a431089d088ef4594a9c4467851e0a6473b438b87164bca1f5c019005201bc03a840108c10e36128960a861b127c231423d8c4e2a420ccc25108ed05760ae823d03321a249bc420d833a15420ccc19902ba005c106823d0422005c2dd85bf100e12e42ce420d802e135c0ce9587006a083215cc16f08b908364c393b30aa1082606480c7074506660ae8017047a066410486890d060c5427e888f0dd60aac32f82b906d908260cc82090d024de2104c3692c6a005c44786ed0dd60aac2c5865f004e171a0ccc1990d120d8c8b384fa83330e741cd80172c6a1d5c0cc84fd041206dc2dd85bf23f6225c9af4209873a0e6c00b9587285a009c37282090b7106663ab801707320e740cc815b09ee08440c2820d0f22071a15cc1b70b7d08f600b851d02b9082625c84c1280107162e28636836712ec231415d82ba0ae40ae81b3038a514c11e80170412407c44189010aae119c7298563071a0c0c186853d0992155c34786bb1c5a217442d8805273e214487f853b07d6170c8c182d124cd14f63138aa111822a1a233c4bb2c024e321c6d01f1202155c2648b9b061b30c44608bb2838b005c0e28689061906ce00b821703661a0c489423d8b8a1b3c00b815d042e082434784670d120c0c341830f12260c3411e838d132a1a5c2ec8584871b1714367868f071a155c264853d2bce442434b8c5a8a7b13242e286cf0d1e14f45f9423d8d06085c489830f0b8a08f45988b430d3a178a29ec6972b91119e2e286cf02ba08240e281b30572119c4ca86970a7a161431988a1165518ce26485c50d9e1a3c48b8b2e8b0b1714367868f107d14f634b85c50bc62cc2233c1b3038a1b3c347823d071a155c97481c5036608f41c685570d1e1b8483d8bf2871b1b3c347838d0d2e119c5df82512bc64daa233c6971389) (ReplayFast.packedGroup 6 0x15bc35586af0d5a24f41928d090a5615bc4e8807300e2350c6a8450592ee254c14d86ab12ae15bc4a441df87021b9448381df0ac625dc34a86810e6a25242b789570d6624a449f830528c204b43b68505128d1db609a938f114d1cd64bb894b0aca2522372c1df12ee1b942b289728dcb1b940ef890b0e6a1a5435f88670f7e21743cd86b9070224cc18295bf28c20904096835f0ed920162ad91431afe16ba3b6c07300e201bc0c181f7075e0ba42c288d68e6b1acc31946e592ee077c485869507021b940fe8735060a5184096832103ee1ae4038806f2ac91cd64bb86810ac622442b7873513191b960ef856312ee1b942ae876d100a22463408888900b25dc0ef856f125a158c39ac6b30e6a22e23b6c1df12ee1b942ae855b0d2a1afc43387bf0756217440283250ac61a0c3408321111222443b6938f11511db648583810d2a1a043b64891932622aa444d38f11591b9634a89770d7e219c3df83af10ca206c2d780f500ca0eac16181dd09021a042b1885d0eaa1b94192917c8dcb4d9c44441df92ee0e0406b80d312e6077c359859b128a1b9435986950d7e219440d8bb111720c8442d87fb0e6a26d426696870a2621a68de8c050e7d1b9634a86bf0b5a219440d8bb10d6a0c8442d90ff0b9e0df41bd86b70dca1cd445895d311651cd6340938e8dcb26b4ae989ae8d6f1afc432881b10b61fec42e88050aaa1334b4390f10b4e144c047847d23a1077e34a86bf10b643fc37281df0d621adc493908912091ade06b897301a6077c358859b12ee1a5435f886510361b945d8832507021a0c34086b7125624f4452876d125e156c263938f10d224ca35bc6e503be1ac44bb86950d7e219440d8bb110b643fc19286b907021a04038806f21120c144b794610eda04b435b899c83bf25dc34a86bf10ca206c3728bb112e6216c3fd87a510ba1e6c19286b900e201bc4af89091256259c44883052b7e5184096873b03be16b439a84e312c214b40fb81848b5b219c3df8865103607fc2d680f5075d077e0fd814b06ee30c40ef473b821e1344289473580920c9403a807300de019409d87350e761c5c03d89710a2239f4267942692e3103c20694e092bf25dc34a86bf10ca206c3728bb112e621743f883810d02257c45189711b1e243a4b8c6b900e201bc7b2838312c1257e4bb869512e61b9434083810d7e219440d8bb10eda257c09686b900e201bc35b89770d2a1b9434083810d7e219440d8bb10eda25c24c9c37306d6063c0ce9217132523462c288d092bf1afc42e87f11eca5184182892e8edb01c4037852126f2446c4528185060a552a372c97312ee0e0434a868100e201bc4838929127e0c1437289470a424de488d918528c11b9635c86bf10ba1fc4038806f1eca15241c1c12d07051ade4b0838383ee55921c0cda901ae034c1c1859b0702242c4bb8d6b0d720e9434a86b70dca14b4215838912be1afc42d90ff1ade08ae35f88651036216c3fd885d100a1fc43468065134e26744da96c711d23d9426385490da243c490b85a7026e245c289851101e607341e68485031e1db411582651c251b96038806f004a0064372895f06ae32f24afc93d125e353449846e580de3b4403990651b5a42a42e790bb07622afc47446b781ae034c2cd8681018a01d4039807100de01940148025003236bc35b842b0a4241947cf8ed121b24de423c80ab034a438c7988fc301260f34242803b01c6074c03d87110f8e1cf440e841304da46f235bc0d701a6166c4bb86b90d2a01cc038806f2a9e0c9435f87070b9e257c42e885b10ca0b441b98555099a5a1c40287fb10361b949a590f10a2614442d386b71256179c19387031d0936be4d38daf0a420c944ae4daf80ea01cc83290d91b2e268c35a89310b9e36b6039807120ca0c9c7cf4da981ae034c1c1859b0d0253d42a54da786e6173a6a6c6b90d6e179c1d286950d7e1d0e263855b10ba216c43287f121fe1fec40d950d1eca450c8c184a90a22169c2d48135078a073c24680f304021d0c20946e580e601c4a55438387061b9434180d5004e0aac1b4489580ea01bc76285f71dad1db6039806f1d0a3edc03d81a924410e0e06980252b02353400b81a48703242c4bb8d6b07021db44b986b10aca158c44a83829b4b04d4a2b48958d2a1acc35f885d0a1615940ed8563112a0c9434080d3004a56046a681a512be264c6c7c13f2b8d22563f88f65026a22546c74889a71e22226c7c681126626369c788a4912b138c19283a50d0201d4039898d112a09a46c7905a912b138c44a938f11ad2636096807100de32e40c18269041e22524a6c119021e13b23b6c977064a34243b686330ac6242c6b586950d024e3c456838919920c142b89460871301cc038838929551db64bb856f13190e0648589771ad61a541c089730ade38ec42d87a50eda0d5c66488e9060a0cbca72807100de0a241458e3e8edb25cc6b589771c7621743f88381064a34242b7890b00e23e34371c52112ee01c4037899d1eca04b409a8183041e22e22b8c135025a2644282c52127410e064858d6b0d2a1ac435983811262268c18288d5129a1884785832e87031ac42b189770aca0e041c1cd4d13590e064bb85650ae235ac36b856312161a341d2869500e201bc28286bf10b61e943fd851508160e04182832f1e7e17d4134826d122e)))) (q (q (ReplayFast.packedGroup 6 0x53411492ce881f0e241c089770672035c069859b1222103c31993a11322156c192895d2712219440d885d0fe201d4038806f030a07dc2d7952f094e15c422e83e509d61314444440f864a01d4039807121b241947cf8f6f0e0e173c6cb848d082e043c0ec87cd225e053a1c4c97707020e242b7840e8713077c36289a487071424350856f0d9a156c2d48817102a1fc487f822922861b7c1e292cb265d0e0619c81df00e201bc0c281f709520c944b789a712ee01d4037869b1c76217443287f110360e0431993a1100a26721c0c5a90a9215544ce93a113690ce60ef8339124e0e041c4838289531b144ea4389934e04b44bb807300e204fc45c86c513aa1a6ca308e3b06060c14433893d0f7e0d5c1aa952312ad0e0e19c89a701ae034c2cd873521510e0619c89a7025a077c4bb807100de009400c899d02863d943fb87f110ca205c1c0818b03ee1cd44b04381934e035c069859b01aa38ec4ea829b23160d6c31983a3271e0674344836a867304b406b80d30b3625dc0398019004e0ce41c0856f20d60a6c83290a902e23fb407583831b5a0b3498d825520510e0e2b785cf2776266a1c0c33912ee04b40ef891113220e041c186c5199d0e0e2ad952e870325dc2ad829b2a5e269219cc0d701a6166c0ef8977067218cc14d8381122226944cf8555070624c41c484a88a0b365482344a9825a460ca83887e8713267c2aa838312621a5c09680d300ea01cc0128373027e069446a945706d61e643d1868721fe219c25486bb0c7e1884723438380e601c41c1838906e653521c4c32512ba01d40379183110a206c231813f06ae129c456894903fa16aa1c1c07500e601c484c90470696322c1b992ff0c2617bc4d14381867218cc14d80d701a6166c1c083831362035c069859b215225dc2aa829b0d9a04b409f83892ca624e21c4c29b01ae034c2cd897702e20d5ca678fec87070e0483586a1025a034c03a807300e2009486c90651f3e142464b8383034e06947e191bd0e8a46942e79077051239aa1c1c6a100e641940388f9f00ea43642848c9701a6009409f81a510d23f0a1c0c6a1053601cc4918915099a419464b8905070204fc451438192ee034c01281a7034a56ac282433992ee035c069859b00ea01cc03884d707020a6c19c86a10706248c86c90651f3e142464b890526f2228c1c48505a2365574483438383be25dc1c1840f853626221c1c6a109ae15340c7812d00ea01cc03890d920ca3e7c2848c97081e0e0ca3085cf06120b340ec932f253e0dfa207c07309ae01c49bc88a5061e369c1aa43398536135c4bb81df134a222434b84d7122215340c786cd025a01cc038855d081e25240fe93dd2b320ce43a98931060643fca9f8354881f0e249ec893087074d849ee438192ee15bc4b94339863622243d0875927b9077e1c086950d0225dc06980c503be1b9414d954912461db419c86b10d662734aa68939060a0e0c36d899b0ab6103c0fb821f12c222c49f6440f85361a0434a89770a0a1ac44e686b32a9a24e418286db1336131c2ad840d081e10ac44c807300de019444894cf03f607fc45387a70ffa205c2d388b10cfa144c0a485f48cfb0a6c359893911321a54341897701ae034c039806f00ca0cac1b98375115220741b589b10b2a1c440c78e85183e496a2fac30504da09ac2fa91b70cfa519c02693a891531a0c34088a891631a0c34086d1136222a60ce9369271d229e182807100de1e6c18d812d0306061442086d1136206749ba4891898e156c1828961102e206440f879b0fe21ffc3df95bf0636450c289873b075e0eac02683271c023944428829301da229a36dc29b12ee01cc038852126f25784a67911b1ef216a47e98e030a124c9c40b438383be1b9414d83812a9a1a0444881df0dca0a6c49183390d6624e418283810eda25dc34a807100de266c2ad84c70a221ff43ff879b10320c6c1c185a886731db41c081df0a0a1b9414d889912ee1a5403289d511520ce4458899b0a5a156c263842b0a2220043ff888510321e7436d85a90b4e0dec1be848303fe45f2459c5212a990ce61c081df0dca1db4454829b2a9a14843b686e50536077c1c0850501ae034c2cd88b312161ad44e6840f064201cc0388f8711522754491889912ee01bc4cd833906e60dec1be834b02fe05e47ea8f5303fe04cc37f4339aa024eec82881f7025a0ce40c1490b93aa0354069807312720e8c4e948b381ae1db4069859b0dca0a6c0ef89d50702141449188992a9225dc34a80d500e201bc458899b0ab622cc49c83a306f253b4b5d8eb11f26540460b828d0582235e23f91749167131c2ad86cd11321a5403283210d6a273420685f70bea1b6c525887f110a1fc4428881b1eca253418385a9026e51a2458c38103be1b9414d876d2a9a1484454c0d701a6166c14d89d512ee1414340807500e601c44b690d920ca3e7c4cd8d75110a206c5d8937911691db60ef86e505362692372c38103be14144bb80d501a601d403986e5134a1aac35786ad074633244d189a706f20c94684852b2166413c2f790bc8dcb1b940ef8977199e1acc1c086b1139a1a041af876c914f1734643489192ee01d42909379299e446c7f3476d927225dc2b289b10ac601d43b6938f299e446c7ee476d80e601c428594fd1f011cd603a8071212e142c7c646e592ee) (q (ReplayFast.packedGroup 6 0x249c45188a4925b1e4c17b492981320b7c6044927835e229248bd0830bde40ea48ac2cd04e9176634085d8921712347ec490981c601f2483c493084d23a6474901120ea0a1c82448e991d20a54145903291d3400c1478ff491af53a4a4348b98b72041c2dd48b38a361b12453c8a71ddd22c696988a980420222453cf4103563ce2452cf0903523c02451c1ad1f51226e0d781ad1f5d226658f8aa304a22a2244ac249049630a2448c891178609245a54891849a092c595488d9392240c1288924911351b406f4753807e1d4a442c299010121a601f807a902b0a0c13f833d0471201601d80a08fff045c0a74777893653023b6c1cd1b0d1da629781a485eb48d417a4759858646ca3a9c29300f11d0e166881c8e6b111c210470b879a121420946e5807601ea371c69d0d36310236dc4912bd11ade00e803307f919f650d89e904d22992319c23505b609f230bc49907b210a22fed359082617d6007801523b90cbe034806b065d17068e486f9099e271a2d6c5870a9911d6171828287c311d433583e088eb11d435d45ab8e1638ea2d4c85b1c7515c634989168a0b194c306445d88ba2dd4264ca790c4e2dba254c47d095d117653c845d22e22d743148b6e88bb1ab45b8861d16dd103ea1e879c881b018455043cf908251ac3dd9376840f1a8c10343898a6e3ed21c1c5f70bda426a1c0c2c11e550ce63518fab10910a760f08097020e472a133c06724a9099601e8111035203ac0c98b9300f5098e081806f03e61da212fc09905b6037a121c485079a1042115c1110396064a114c1db258507fe22c810303f716c440441378bfa098c197413381da01f206bc97701ae034c2cd833903fe25cc09989271c76216c87f86df0ade1c1c16889091116219440d87fb10ba1fc434d807300de0194290890f0ab6131c7b291430a92169c28985110e760734079847f23b61bfc38a8c971b0504ce11581df067207fc4b9822912ee38ec43387bf064a1a6c0398071026605e40bf8137127a25bc47483570a42255c4ce855b2b3a22e418794e706aa18cc4da83730b5a15241d481fb05da1ada09bce3b10b643fc19286b900e615bc36f870706e618fc12f83a50b520d7a099c22b03be0ce40ff89730452035c069859b12ee05e40bf81330ade367c1324133845205fc0bc85e712ee0c9435c8065113624f44b788e909920d5c2908957133a156cace88b90266539c31941339c7621743f88f65026e04cc263855b10ca206c42d87fb10c61ddc34d85ad0a92169c289851103f611fc42c840d0dfe1cfc13382ed0dee090c14e4265864a01cc038806f0ade1c1c1c08f871faa3a141328f52870301d403885f7112a3fa47cc8f6704cb03ac42c803d1e5108ae0ef833903fe25cc4bb8e3b10b643fc192869b0d1a035c069859b00ea01c4182822b0d9a15bc36f85410e0e18fc12f8265064e17dc7cc426580ea01cc038905d1f0e17c4131c5090e09097e2b7869b00ea01cc3a1825f1192259c30b85c1251e258a12fc07500e61484308899884570c840ef833903fe25cc11483250d7225bc0bc852102fe0d7c4bb8e3b10ba1fc44ce8f65026a22e4192869b074a539c06b80d30b3625dc319822a845325dc71d885b21fe21743f8832501ae034c2cd822904be0994131425f845225dc71d885d0fe20c9406b80d30b36097c131c6e312dd097e71d885b21fe01d403980710ade1b7c3839099208e0dcc31f8d970696184449b422992ee38ec42d869b0d1a035c069859b00ea01cc038806504c60e04664888d127a24a470687070b9e3e3c84c90470b5a0b44246837d0a12365c114825e870325dc71d885b21fe21743cd869b00e601c4037830504ca255cadf9461048204b40c181f724460ba42c288e884cb01cc2b785050dbd098e039807108b907fe0ff8389134907fe19c80d701a6166c0ef897700e601c40ff817904c60a6caa4892304ca117449c426582f204b425489d50ab6103c9dd8265064e32e2131c33912ee0e0466741ff8672035c069859b03be25dc2b8832503fe0a6c2958d0883ff0c940bf80d501a601d4039807100de0194aa489d5199e2264491954d0d4214844cd855b0706099413181cd12a607fc1e785ab06420de4b5d94ed0746305c14382c1216a235c75845ab92a65534290899b098e156c3508899127223942d586df182e21fc44088870fe21ffc3df83a905da2534288847f0dfd16ae03983730b530c3c4cb43cf92a601cc037890b1d0a3d4c190803d00f604cca1942638ab6099444c832500ea01cc0378065074a0d5c49c88e50296098c1938e851b1a3d4a131c149060a131c2ad8e97277604dc1314265898e1a8403a807300e201bc2898a4b1c7a3e1c7cc87fd091a17dc07587f1299a450a131c14b1b0e3b14742814b0d421b34193826504c61b7c60b887f01e611fc42883cf236d0e0e72e8f431faa3fa47bd803d02660e0a2b8c33901ae034c2cd897700e201bc0c181f7071255246678923081e12a6459899a88bb0c3c1a8440f93aa1a8444c807300e201942ad84c70b52205c40c88150fe21ffc87f91431eca144c28886df0096364c39d837312a60e0c1a5890a87130ce44bb829b070314ac6b443398672035c069859b12ee01d4039807107021b341c4868d0d2e4e2442d90ff081e15bc36f90d920ca3e7c7b78dad059a14246cb810f03b2) (ReplayFast.packedGroup 6 0x1e3e23f806d08661e3c6ca8c7505320a3c14a8e0f1dd23b8c770817b243e3b7c77581cf0f2e4f541e1800f079a385c77885a31b251e5e3c78d9518ea0a5477082991c1e3ba40bd8edf051e3b8c90f8eeb039e03d4162847f00da47648ed80910f2d36566ca8299051e0a547078ee91dc63b840bd921f1dbe0e9c7754d958bd610cc23f8d95082647646cb4d95886611fc6ca8d978fce32226cac3c51dda005400482c501ea1e3c17b85eb08661c548f4807d04e2383c771805504b23b841568797a2963b923c7c5eb08660b1407a847f0f261e3c3cb91d90fb21fac9ea84170ca212cc1e183cd0ade3bc46c9d6591ded36367748d8382da3bd26bfc48d29463bea6bac1651dbe072c6b7d3d31db935ae0b48ee89ad317dc1e2848d08313546b1e93cd2b6535364518f3c9a8703bc95a84a89a130f149ea44af88fe12ba667c4a10f96182401a84289993043c37f41bd837a32e265ed1bb0e2248da65cc0570285017e02f8142996f1b646764c97859e0a443944c8ba7de01ea620c4a1085130c690884ae9853123c8ba4c0585964fa25cac0130821273e4e5901120920a2475449cb93960a441458e6493973fd414b8e768bc7082c2dd446788ce178a4e1cfc50522393a4abc29705163942073c9571386039a4e4ca8f14ea2b124e1c957052a0a5c1458e7481cf2474073498592be166a4bcc435085a3af24bac055011125ce21c90d491db157c69348e3842215b246bc68d2219233e09a95dc8a0b1a143408504919714648fd48c792f215544ba4023804625fc31388ce918b146427e48bf91ae4222011c98b00460344017842901a200bc0119133114f1ab48b848378d061a1c3064631807618c448488370e3511062ae95a0811710dc22040238116008c4c5489fa89e3cd2444cf071f4e06b479d4023abd625cc06780cd130a270c46388c51112227c01188a7074623b41bc88be914f25cc4c289c30046222444f8095012e1aac4a8917102fe232c21b88a6917f025404c809706e23c0c341817f0d8922264e48023825a23144638023019a034406180cf111222fc182831b02f21e644a890ff0f4a23b4a9c91450c7e17b430888e293930254017801b012e06fc0bf89511729270e01180cd01a2030c067888912e6006c016830104aa24724c2c0cd019e25cc04c809728e20e8c363868306e125ce04c80972c1e0dba48ec29105320a5c7f948fb81c6486a473c5ef1d91229e6fb88a68117022c47d891d1392239c4e780d1019e033401180c30132025c444836f12431a0c796491d819e0334061801b0132025c04491712cf21a0c35583a306e123f677085db1dd923ee045898b0d5e030c00d80890a5645e2406c951030251c212dc099012e0e64a87408b811625cc12d80cf003600b412e880d0bde23f447d891d04fe398247ec25b0bde006c016825d12e61874067802d04fe22fc45d82511cc1203600d802d013209749e580cf0186270c49088fd04a209fc471830101cf398c730408b92e6096c04580e70bde2612073c0cf01a21974067802d050a3a242f589848117033c01682850136026404580e71cfe301474485eb1395022e04580e78bde270c4e789510bde14ac4b4862911c5022e01580cd019e00b4142808b02b638ca045c0cf005a0a1404d8e7f090a025470880971c82026473986d700da0344066808b022e074c4068e850dce39e41648e831852165429781950e9e030407380e91cea198c7404c298b6216cc7408e5101d206ac8dc480d812e39040e9809b1cfe0f34242802f0036142c29b8583101a4764208842b085e0ff473d4c059ce618d474449738132025ca0a8099012e25cc343836e92e758a4067802d0c2625ccb1a4bc78356080a46fc86b24fe465212dc8df13161ab4363835b0bce033c016827d1cfa006c12d80991d1a0a2c5e391d523892f1e04c8e8d012a544470a48df980a30c461488df0c3a186c06780cd005600b413f88cb1cfa0d6c0ad88c51c720c9c756852b2cf2421246fc0cf003600b45e388de98632724473c61d11cd30a6a3886c701a2033c01686af0cba0a1476485ed1cf9301647180cf003600b45e3c27f1cfa0a2c12dc25b1cd12f16a488f61105619bca654a2b996e157451549378c4a24da4b6c62712d9299e2ae855b14991d6e3ad8a670ab236fa097c309025e0c6a5c9c55d10812d3609a89da968f537c33c85e0966f151c88f4b2ba46a0bea1f8c3f10e252afe34e8f372b7d2a2654d8c1b04962cda201c40327ea2e7a525c6790631275690493ac93a7085c2dd49d1a34e17724e6c71f1cb126de0778c1e936313044d849b5826a27a24d8c21b0b7d26be3ed8468935b1ad41aa45f98d4e17e24d3d0491f220c9c84348a1a40e22824d1c1e703c256024cec38f2cfa4d1c4ce915e933f0d9c4db914c933b2f1cb114999849651324cbc2e129710f7e1ef854308f1264e12883e0931b007c9624973867e09f24b8c2e1066a52e24b6c24d07c1258e2518bc492bf07b45a6495d907e39124abc9531d3639c24a9c953051a0a2480349539ffa0a4c81c494b80ce03b415f80c0855300d40168027003e0aa217ac75305260bd24a4c4d7061e068c94541998d2e066236fd5db25e2457a2e8c4c70d421b7c2b785d0928f1474281493f809e2d1a49ec2b116e524dea0294929267017c27d4927a286229626391549147))) (q (ReplayFast.packedGroup 6 0xcc47454b7996f2179c23a4d8383de056a5bcc0b716f23b9c8cb8e2d1dc12de615f8f068eef0b0c1688ee71df6042424b926e84e70c8403b806d08fe03bc6c187110e2a1f1c8dd877716f23b6c1398ee3066a50dc7758ed71dc909ce21b82910bde09ca5bcc0771b061c443e38777094e10dc202833b02da3b8c231829116f1360e21a80ef110a02044348ee705223b84771822d232e0cec7808eda8eef11fc70780ef0bce53347768435109a496420b800900263bc403d87110e7a1d246c18edb0a163c0c77b814b0eee14bc2a381951db93c1e3198ee49e07053477a81cd02fe3b7a780c0ef05aa10cc23f8321066a09fc77585e703b253347768f011dc221a438887c70e7a2134009814c9e03018412a4ed783b23982764c105251922a622788a92221108e215843d08460f447764ec5804617bc2f68eef250e3bea758c5e71d523bcc16d8ee501220b5477382e31df601a415e942b103a20443af865101ba036436b86d91dee166c2cf85b51dbe3ab61d382049d530b6c772809105aa3b9c1718efb00d20af406e80d901ea120c399872b0f6e1d2c32686510c6a1b5c36c8ef11dee167429785471dba4f840ca401183b201a4193891b23b647948f4801104ed246e005800d12353a6e1708df11dc53a3613b91af29610a9624482a49c6707340e788979db60d14775433181221824777806d1df2038406580c70192030c1988e0f020603fc7348ef31dbe3b9c23f82bf055a0a54719919c866318247778ef901c200fc21b829700fa1c4438c83310f2a3b9c316c2bf055a0bda198c1091de60cc423f84831dde182477d4331820a3b7c0848ef301c2032c063873d0f8e00fc2f380910c5a3bbc21a8331109a384400987170eca3a3405d82c905963bac77d86010c0e225c76d850b029a3bdc19086e720b2166c1d28e918b3e081244bc34502b6048c44b4e8d80ce45d440e8edb0396073c76e8eeb068a4f4a316c1091de6032c01f8ef9087e38442f382410e3220d477c8297087e18b447e93511de93a2e0848ef31d1a03840808e0f02123bcc0828edf1d163b8c0648e9b1dde3a4413f4e9b820a3b7c0808e0f039a024403381091de6038406580c7086a214c28588691dee1c4438d8715103a1fac73082cb1dd63bec373923b0b353a4601a80cb08513a3623e847f1de2185c7774e8b812207341638289263645d486f83210902120c7748eeb1dee3bec73fc3b120b139ee15f82ad054535be2858e2a82c7076c0e88edb1dbe058c6b78e0e9cf312049224e758856038477981031c1e39ce4428ef89cd73ba490f8ee08f9f1f343e7912f234a053c00882709cd301bc08080de9cc7073c161881c9cc3024416491da9cbb02e405e847f08fa12042418eef1de23bdc77d809b0c2e258c6cb8ee69ca70b041638ee724f23b92728c4970dce16c42cd4e4f87ba443a723c2911df139168d480809c830f549ed4e3f80e61d4c03c8ee1007208b4020803707aa3bb271ecee91c730cec76d4e33839a35ae6b58eda9c5f4cac7134d758bde3be26b7ce0300da3b9c07a8293007e01f438891bb1aea3b8c16082231b2609bc77d83210946127477b8ef1283e076c0eb8d6f1db535d67018ee701ea0a4c01f807d0e321e5438887c71aea179c7178efb0946127477b8ef10486142c76d8e3182ce3bd2717cee7052603d4162943705ee0ab47724d75a4b23bc424e8d751df538b614b803f1f7d38ae0ad8eda95073b947708ee7055a0a545414e1788a2385689980cb0111384e9778fda84c7122c1318ef69c2303bc03e4e0d81ea12ca701c4351c03377c707490d85be12744864dff855a48aa6fec33b1dd137eeac780889bef0cd47744de9a2523bba6f0d1bd1db9370622589749b5f0d8489f4c238122544a130c10304c210ac29c426184c203c46f042619df20b3c24685f71bea37a442286510f26040c03782e90bfa0bec0e4837d1dd637046d78ef7184612541e693e704c23bc26fac28f1df137c66c98def9bc6383a6f6c1811de937a62fb848d23b247a4209801512f5378e77a8dc383023ba26c9c0f5059e0a3421a890a84c33b9c77282c704c2383c076890b08620b9e36d8eec84c312447738ee5058e089c2fb827123d21e4c3b987b7091a18fc130809b00de040c77c86511b263bac17388770db2037c76f81e71ded364e2468d931dee370c6f0cedf1bbf05f477a4dc381e207446df4d9389220b1c0f98dc31b263b7c0e58edd1bb7151c8f14d938f6e12346c94dd3a5de373e0118ef884c7121423f8ef11de6026c1314dc3857e089c2f7828f04e21dcc3db81f301221e3c2468db51de603c424a8edf1b2716d46c94dc1891e36fc0ed81d11db6058c76f4dbf8bda0a3c6da8db98122023c7728db786ca3b726dac2c123ba36be11082272b063b9264bc5ed1b3e325a6d6c1dd03aa3bdc2a38edc9b3f000c00693229b2f179c0f3849f00ea18247718ef905820a3c01186572686037c77980ff1c1e10fc3948d971de11ca6049847d0e51365e77c8ef301fe383c21f86091dc60a3c2f381e71b5a3bac6cb8edb1b3e0c9c776891523524ce26cbc28f0bce365c190891523761c444424dad83ce127c373821b0b3536a605a81d91db6058c6d3c0811c1d367e1e896589b2f056ca538123264936569348eda9b2717dca7c86509aeb1e3c77c4c759aea3ba23cbd4371dc9) (q (ReplayFast.packedGroup 6 0x4bb211bc1591de611fc0a38ee3039208dc76f80f307fe142c77b81f303da17f67758edd27c20b3419388ea87ff056477982371dbe11fc07988531bdd08de0ac8ef308fe051c7718ddf03c2079c0f28e0f1dba3bdc77580ef0a1621c20accdef1df2051c771829107fe03ac76f81e303c2079476d8edd1dd60c9c0ac8f570e8a44bc00391a50e2e08dc2f3891487ff3a2c0a38ee3052207246f08eef0bde10dc2fe82cd1dd60ffc8d580809bc337847788093028e3b8c1488dfd1dee3a2c0e480db1c2e3bec77a8f0b24623c5e9a88eec9e17051c771806b03921c44785941e9bc3051c77182911d160724894842b088e3bb40208c971df63784785c2c11e0137860a38ee300d607248e0808f1dba07a40f58de0992f0a441678c969d17051c771829101b602e46fe8ef70916121c7778ef107b211ca700c711010137f60a38ee3039207c40f98edb21be3baa6f0cd951dd530d62268ef48f974c0c23c453d81e203b420ace011dbd0ffe0e481ef03d607cc76d93e107fe3bda1efc2c505f508de03c807f01de10f421b8ef31dda165c777415983c607846f08eda828f37bc0ac814703c63b7c075806703e23bdc0f78eeb07be072406c80790e321c543ca823704fa18cc1168ee51dc23c5c7308ee7091e120477d83318cc63bca11bcdfd028d05660a380d901a6033401f80411dc23bb4116827f04fa1ad41a181591c81051e6f18146829f37dc77541479db6053c0a38ef4829f3b7c0f28eeb03ce3bdc0f08edd07be03640a7827f04fa10542f383211df646f43a288111869053e76f81e503c208dc11a8370828f383c1ef80eb028e3bec20a822d1dc200fc03c87110e7a14f40e481eb06624f840a741479c1e03ac1ef81c91e12051c3e58003000a00fc37f8ee1058a14f47458ee68f970f7c0a380eb03921f2c03c800b28651f2e03383df039203ac0a3923d23823b7416881eb1dd50f7e6f18ef91c1e036414b82991dc23ba4773897d06760cd476d83df284a3b7a20ac7cb1dde105477a4151a262054220acef901b209f40ab8edb082a142c77b81f303ce3b7c6e183de882b036413e81571db63be4190827f0bce07240a88747225e1f4438b8dc31c1e10dc03f800908293c26246848309123bbc7798ef11bdb113489448fd8a16105a0a3c63f0642031c06c827d0c660a0c1168ee51dc202441658ded11fa051c7074ded9dd237b429e48eb811e1bfa37dc00f1dca10642f394368a7b3be41efce0f01d63bac0e480d901a6033437d8efb11d60f7c14b8ee11dd208b44be94311e160cf419983210bce1804777868b086e14f477b81ed1dba4f848de94350e8e44bc77687d10e2e390403d84df001221342098ef3090a4f921efc8eb0df63bec70780eb1dd6072406d80d900ce3c2419091971dc200fc23a827d0c6601e42f386070c123b9438a82391dde39847df848b1de20f7c77b4f098df63bec70780eb0392036c7848ee1007e48f403c8edd0e221c4c0f6873d0f863bdc0a8814d0a16004c7778ef50c1250349a8844d1dda38947794f098df63bec70780eb1dd63c2c77784370a7a020477b871103da297e39e8de091d7383c0758eeb0392036477382c3074e0a6417a83212576473a17ace0f1dd60e9c16180eb12fa3b8417a82ad1dca08d415546fb9c1e03ac77581c901b23c2437d8edd03da3bdc36c88eb1dce0a641c2887706421e4c4be87150ea63b82475ce0f01d61bec76e81ed1dee123c7848eeb0392036406980cd00ce23ac14b8ee11dd208b44be853d28620c8419e83331dde180c34581291c823bb4918943514be1c42475cef7091e23ac19091971dc23c768ba8f198c66024477248eb9dd63bdc36c848f0c7e03ac0e491cf102230d42f386ef286223ac8ba8ee0870b03ac1d3829925360e12785c0d90c1250a229ec0eb039210dc285848b0a7a214c16882c31de63bec780c6631dcd1bee78481c91c1e023c7808eef0bd6123421b86fb1e160a5c1168ee09e0307dc0a2818f03ea023c78480db1c1e3c0401a822d1dc210a414b860b22ea08e424483df1de13c0608b8f0901b2383c785848309123bcc7788f0107b2072406d80d91c1e25f419094351dda111c8994f0b822e023c0e480d90e593c2606c8e0f016e0b2c16882c51dca3bac773823503de07ac76d8edd1d163c06770803f052e48f4762c32104f93a2e1cb91969c2f019c16785ed1c2747744dcc81d000e26e2614c0750046037c9f382bd05c20b5c7728ee31dce089c76282710ee61edc9728635184f55cc7784575859e0a4423d849f092612643288ef71de63bc421f80ef0e5215d42594a8381de099a47ec1e503e63b7c6148ef6828f08d411682e1006a00b400f8ddf0112051c7778e17083a112c77c931511fa061c9898a82828f007c044842b046a3b9477d82cb012209e411682e1006200b42f3848d028e105c6138d831db5309e3e6912f1bbe3b7c0e68c27029e03c407993e11dce3bcc0f584b724dd051e0188d831db6051c28581f31ded051e7708edb1dea142c77b8221005a009c06f849509363bcc77881470e07370c7074147879a01b401f92590e061f240a386f6866308d4772822d1dc200b40138e8b0c120cc47098eee9d1708d4772822d1dc200d4016802718823bbc2858ef71dea128c97786e703e63a2c94e8e5102153b5e3048c409c5b0b2c77d82bf1dce) (ReplayFast.packedGroup 6 0x48c4776414f8906053c77d47b38062051c48a82d50f6504ce11b8e0f0aee44bc38b8745234a10ac09281331ca63b9c05c89149ca710ac0928e471ca601f2099c28d0266394e003826e8aef10ac6c68edb0066051c7298eeb1cea02d405e81db039a074c48a8ef71dbe3b747738ddf024e04a470785771dc60a342148f39264a4a047988efa9e73049401981470852179c99282751df61dcc3f587b7096619442cf94f88aef0b842bb4e759b1a3b6c086814c9ca7363476d810d03b205326f0c6090ccd24566c68edb021a245416c82d505ae0b4c77d8ee31dd63b9477c85ed1e1a46943a2932e9b2f46bc78649159b1a3b6c092810d004a00ac0a380df10ae39a407081051de6383c76f81cd029a1bfc89780030e2e37822bbc02b004a051c06f8d8d1db600c40ed81cd03a63bdc76f8edd268a049c305827e854b02446c68edb024a0434018814703b20a9477385771dc60b543b886ff0f67385c77d860904fd1dc616a874f80623b122bbcd8d1db607640488069024a0c9c2bb847b093e12840608ef71df61ecc92645779b1a3b6c1938227054a3b9c0ec809100d20494019802b0aee1dfc3d891db054e0e1c3228efb05b22454707837f9df2394c3b842a59b1a3b6c0ec809100d2049401982a51dba1d3c7788d971dc60c9c73a85770f62476c1bf8387267611f424383a50dae3b7c7798ef71376066c8894e7588f6127c250942b1dee39d477d4d97854a3b7409481271b1a3b6c0ec80690062182c6cb80dd08f6127c250828528563bdc77d83211ceb1ed49264d97854a3b7409381290c163cea3a7c2a51dba04a4093803309321d3c79c8ee28e9f12641528edd1b1a3b6c0ec809100d204940868033044e0c9c2bb877f0f62476c151837f070e0bbca56919f1dee1dbc2be912f28a115de8f492b91e190a966c68edb03b204343a781950a5e39d40868d8d1db607643a78195024a02442978f411e7a3b8c19385771dee01a401984290bce0a947868efb0ede365c3d9933b1dbd3d0624f84991dee14dc7784f3d824a363476d81d900d23cf4a15881100663d0477d8f3b0bce44ec77886350c993d0e19082809e7b00cc23d8f3d1e8318242144f3d9df6122473ad13b1de11d3e6c68edb03b2024403481250e9a1d3c38a80c10ea23b8c79e8e749e7f4ce477c4f3d85c63bec2418ef308f600cc77c910f2266383c21588849ceb11ec01980250056051c06f84290c123bec2418e7522651d463a887b50f021d348f48227064e434c13782ef25593cee01984289e73182c2144df185323be2130c53d0bee16047708df104c23bca64bcc971df13cde040842b22653cd60a38f3198523be2796cef10bce185a795cee31e53394c77c4ed785220202729c147051e0a447738e691c1d37f6012802b028e038420a80df092e3bca63ec5ed1df1182e301860b0d151f26779810902063b9c70784371109053e0198ed6824b394c15e803104fa394c0928efb05a2053a32ecc7d02a5049672982bd021a00c432e84970942128c24e8ef31dde3bdc77887c9050a0c8478b81251db6142c1148c7da262090a092c0311ca60af43e48285024a0d241a28eeb18fa37f278bc4351bdd1f2632e84a11dde127477883cd09463bdc24b8ef31ca602fc0868033003a009401585e71df210cc20987c90e9658948ca8b9102523b7273cd20f1db5197601582bd004a394c019801d0062589432e827f172318045c8465d806600ac012801d2c4a394c15e810d0062051c09284df02523b6c23c8edd1de219742f386091dde0dc446f92b71ded0dc68a583708cbb0a1432e83990556543a729c2bd00623b8c16382ab1dc938ae1678efb028e125c7294cbd83b6074476d8e311dbd15d60e88e7884ef17b4167829104e21dcc3f587b70ae9009e01881471c56120c20a85e7006a01a401382771dc608d47728091059647fc408864d0c6a55c47784277804e1054110802d028e0b3c13b809101263b9477882d3045e12647708e691c1e0a2465e827084ef0b3c0348483082a08840a391db23fe47a44088277064e3ba477582d71c313c2e1d186d70ca1009e016802703b607340ec8ef71dbe3bac24f91249d1b0c44a5b935a9d170b3c28585f71d19385e241848d09123bcc7778ef10136215a1c2c6d71dbe073419080c31dce051c03b810b1dd20cd47758777070a3be26fec2c91dc9004e0ec871500d210547308ee50e221f1c0058013103a0b347718de31c1e50dc2f38609109a3bba3cbc1d900d210540048dfd0e221c543e3873d029a002c0098c271df6333c777847f109a39842f387969bfb10546f0c07b1ad710fc77c400983b201a420a80030012001401f814d1dc21d1c8e494310fa2179c4268eef0c123bec613c48305a2476a099c28d02652456250814705b2373c73448eb85b247b2438c77323761f443888413001201fa0f7c091055a46720acd1a51e19051e6f7814702b23bcc0f78eef01b610ec78b8ef48bfb1144894414782b23bcc0a381ef1dde11f461341479dea1c0c2fe8edf02b23bcc20a81471dc63be41488dfd1dee020438d87eb10f117f60ac8ef3082a051c77181c903c607840f285fd1db5105607780f3082908de2288ef483df056477981471dc601ac0e482371db607bc0f481f103c63bac76e8ef71dbe0b3404780f310e2383c21a8e7890e308dc6b543ff885a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa747788e470f9e21aa204c3871dce363476d81db02663bbc2858125021a0b646fe91c7054b08dc76e803305490e1e6c68edb03b604cc777850b024a043429e83871c1e377c76f91c70122102477245838bee37d41304409846e3b740998eef1b1a3b6c08683651dd60c9c114929f26750e1e29e8d8d1db6076c0998eef0a1608dc76e812500660a3413085f71df6098c152c0931de212740d1847884c7363476d812503b604cc777850b021a471a130d3590bea106211bc1331dde363476d8125011e160c773853d046e3bdc24588fe846f160c13182371b1a063c5cd81331dde09842428ef11afe184a130c2611df60a9477586e70056160c7738409004a051c29e838701be363476d81d3011e01a4092810d0e561d2c0ca852f25111d460c08e0e854b160c77382371dc6363476d83270549160e1308efb046e3b8c6c68edb03a6023c0998eef024a0434012802b028e0b646fe838701be0424779847f1dd223fc37f8ef706420c9c73f8eea870f098477d8d8d1db6074c04781331dde01a4092847b093a128c24b87331de23bdc77987d1070d098e1308efb1b1a3b6c0e9808f02663bbc03481251dce14f43a887330fa2098c24e84a3092e3bc477b8ef3070f0f342858f170821098e0998eef1b1a3b6c0a382611df63b9c2048263046e3b8c1938eeb0ed63bdc285802b004a037c29e81d3024a023c03487510e66204c019887b0dae160c2978537070d1dae01580252986037a3a8cd8d1db608dc7718263064e3bac773840904c23bec0998eef004a00ac0a3847b0916037ca618ef684c73b9c20482371dc604cc7778d8d1db600940158147054a3bac3a8847b08fe098c06f92811c1e213c76f47519dce0a94775853d04c23bec6c68edb03a6023c0998eef024a0434012802b028e47942858ef71dea128c97786e71ca24a746e1810a854b102429e82371dc60a940998eef1b1a3b6c012802b028e11ec23f80df1de6040c9408e0f1cb63b7a204c53d04c23bec11b8ee31b1a3b6c0e981331dde0494086803301ba0b9416f8eeb1dca0c9c3a882a5032a1214297838788f23bc2130c2371dc6363476d81d3011e04cc77781250bee123446f84091dce14f413083871c1e0c9c7398eea8813237c06e81331dde08dc7718d8d1db6074c086814705a60b5c7728eeb044e0c9c745886f070e3bdc77a876b082a1d2c77984090329237e0998eef046e3b8c2fb8d8d1db60434012802b028e25ec070841501be3bcc24a84911dee237c778497b82663bbc24682371dc6363476d81d3011e01a409291ff234a36d47738df504c225ec4dc8e0e9b6b363476d82371dc60e1c77483271dd604cc777848d03a60494047806923fe20446da85f7028e38621c3c133070e3bba6dac1331dde123411b8ee30bee363476d81d3011e049408683210dfe0c4e0998eef1b1a3b6c08680250056051c070841501be3bcc24a84911dee483c7784237806208dc189853d1c3a3b9a189c18f046e0c4c0188f43054936be24a85b10b290c4e0998eef1b1a3b6c012802b0062051c23d848d091611fc77d8ef71de60b8c6049247050a037c18981030256383c26f8385251108de018823705c21f266fb827c8e9f1b9c9444237846e3be21c3c48d054b363476d808f03a6043409286fe846f3bac0c781331dde363476d80250056051c11b82e31bfa0a9423d847f01be3bcc94087c90212040c76f87111dce1cf48de832105e90a966c68133031e08dc1718dfd0c023b6c0e9808f1dde01a4092810d00660074012802b0062051c8ff80c10f6a44bc3a782291dee128c1c386d70b3a137c478827c846f2e6c41b860d0d0a04aa0a7c4931de504ce6df8e0f046e179c0998d8d1db60494019802500560a9477183271dd6053c05a81db039a074c77b8edf1dba127c1b291251dca3b9c113828d04e246ec3888f36829f0a947718dbf1c1e391c0158d8d1db604cc1938eeb024a08dc2f3814f1b7e383c73981471b6a3b9c42b8ef3082a308c77283651dba023c8ee82231b5e3b826dac1250a7a053c11b85e71b7e383c1468c231dca363476d8133064e3bac6da808f1b6d39ce16b82dd1dce3b9429e828d18450a9609983210062482c319827d1dce3b94170853d054a3baa6dfc2370bce04cc1908d8d1db600c46ef8edf039a36fc77583271dc639cc13e844f1d523bca6dfce731b1a3b6c6ef8edf039a053c11b80250056051c20e844f010e3bcc77c80df082a0b9416b82e11df63b9c6df8ee29ce700cc00e8e14986b032c899414f9bde053c23d8133064200ac0188147186a032477c829905223b9c9378ee2986b09f47238ee2829f053c05c847b00663cda0a7c07708f604cc1908d8d1db6009438891bb186a3bcc24184811cba3bec77b814f1dc63be419382911ce63bac7748e7f021530d6019847b186a44ca739c2370bce04cc6c68edb004a051c19391c51dd64f9c7724e539b1a3b6c012802b028e394a11bc033046e10a2729d2f102123bac93783271dc51ece0208d43295a3bc22bbc3651dc908de2498ef3082a363476d806908f6127c77b81db024a12647788093103a1c4401984251dea11242288eed183e383a099c133093e3bdc6c68edb08f6076c2498ef3082a043409284991de2024c37f4133806644cc2158577225e1c5c11b8e0f02663b8c3d98ee70a7a39ca48ac4471df2) (ReplayFast.packedGroup 6 0x54e77a817f1dd102e6707853d1dce02e416c82d505a63bec7718ee50bda0a448e281531dde10dc43841539c1e03ac76f8e311db614f477382d51dc60b5c775832705220b6477d85ed05a63b948e291bb0e221dbc89784151de602d40a6800500fe10ac21e84211dd904ce16a87c8824b10dc9ea410d828e01cc12f8ee50e321e5438887d900ce008c06f926f05c60b847738efb1dd614f414c848926ae0f7c1be8c0481670744a0f402b821223aa008cedf1c1e00440158f008023373c0a3801105b2491a015c0b9017a051c0398ee3109e396c146832506423bac04090590e2e0e943b282050b3e00aa008cedf1c1e3b9c008847b028e037c0598ee3021a04941c2935f08f6051c2cd41259c1e004417a410d9dbe383c23d814700221b9c2cd814726bd02ce00881471cb63bac9af802b8dce11ec2cd401185c60b947718e5b1dd5003e01981331dde08dc76e800f08f6122c24282291ded003e11b8edd1b1a3b6c092810d004a00ac0a3800f1dee066c0a980111df60a9425180df01663bcc94092931dbe101c77340b38166056476f40b384c2054c0078ef7016604cc7778ddf1c06383c16e87d10e36020216ec1331dde380c0088efb001e3bdc0cd84a3046e3b740198243045109860088efb08323b8c0078ef7004a00ac0ac8edf1bbe258c707828d1dcd05660a980111df60a940078ef70166066c6c68edb024a04340e691c68023003c77b81530166066c11b8edd02663bbc6c68edb024a0434012802b028e056477392931de6004476f81cd10a6383c734849b1de2024c8e3401182a6003c77b802502b23b9c0cd8d8d1db6106477180b3024a04cc77785f700223bac0159411076a2cea0acc1331dde106477185f7001e3bdc0a980b30336363476d8125004a00ac6fa8261039a3b7c6ef93431c1e364c77941538336106477181331dde363476d81250626054c2048efb0bee004477582d705ba3b9c7728df51d36471477987730fa2508c6b48ef108e23bb20a9c0dd03361064771800f1dee04cc7778d8d1db6043405a84150a7a3bcc7738e5305b20b4c0a98efb1dca1d142fb81588813066c20c8ee31b1a3b6c092810d05ca0b7c7758ee503b20c9c941431383361064771800f1dee08dc76e8d8d1db6049408685471de2024c18984091df60b9477581d924c9102618982371dba003c77b85471de214bc0cd84191dc604cc7778d8d1db604942fb801124ea3bac31a82dd1dc90c4e06e819b001e3bdc6c68edb021a02d420a853d1de63b9c72982d905a6054c77d8ee50e7e1f6c2fa419b88323b8c0078ef702663bbc0a38ef50336105429e80b31de63b9c06e85b11ca60b6416985951df63b942fb8f0d25c217d20cdc1331dde363476d8ef508323b8c0078ef7046e3b74086802500560c4c0e681d902963b7c7758ddf0b66102470783871df63bc42fb83cd03364d0c779884d0f9a44bc7818ee8833716cc06480dd253a447c1c9819b26790c4e20c8ee302663bbc37d8eeb06260b5c16e82e51dce3b9477d8091044e17dc6fa94be86270c4c6c68edb08323b8c23c8ee906421bec77581331dde3bd40078ef700d204940a391db0e661c543db87030e5a1d447738e7f07623c2c77d4751851a1d42396c4191dc608dc76e8125184615da381c2690816020438146fb9b1a3b6c20c8ee3064e11e66c68edb024a043418986fe845308a47784419801e3bdc20c82db1dca0b8c77d8091024a0b54773853d1b1a3b6c03482e11dd6076439987e10bea20743af80dd028e11e476f83a703b23a442ca45f5846e3b740998eef0a5e151c4398ef088f3106416d8ee50122049416a8ee70a7a363476d806905c23bac0ec87330fc20b8c77d80dd001e3bdc11b8edd02663bbc77a85b3070e447c778852f10e510666f78d8d1db6003c77b80b3024a043401883130e5a076477580310f91102625186e725390e1e24d8b368627003c77b82371dba00cc0498ef104c7126c114c54708f102ce012802b028e038420a80df092a3bca007c03101663b8c00782e11d8a02cc771800f05c2363476d81db02663bbc28582371dba0494086822923ca02442bb4229806208a2007c0b31dc600c47758263001e14f477382d504530c4c2f3827e801f3bac1c381331dde04346c68edb04c608a43a387d1239202cc77181db0a1608dc76e812700d2049401891e51cc2003c772841905b6179c15282851df60d3c35986d913510e1e0998eef021a363476d826304521d1c3e891c901663b8c0ed850b00d204941c391e51cc21bea1c3c2371dba04a429e8ee705aa20542f3831284c702cc77187711dce14f41908d8d1db6076c01882811d6209f2059cd8d1db6098c19380b31dd5098e1c38ee702663bbc2048efb0bee17d46c68edb03b6142c092810d0626246c8f240b381663b7c1c38ee702663bbc2048efb0bee17d411b8edd1b1a3b6c092810d003a0094015814706ca3b94048826301c2105407580df1de6383c25b808884c7076c28591c6816704cc77784091df617dc6c68edb0a1608dc76e812504c602440598ee50022184e1b28eea8beb04cc7778d8d1db6043416982d71dca3bac1938d970451098e2048efb070e3b9c0998eef1b1a3b6c086826305ae3bac193924d253e08a2131cddf1c1e04cc77784091df617dc6c68edb03b6142c11b8edd024a009413184151de6)) (q (ReplayFast.packedGroup 6 0xb0429e8de31c1e0a346c6819b1dd64f9c77285e7238a44a48dd8711122904960678ef7004e005477182c10a7a378c707828d1b1a066c77580291dde01d46e940cf804e005477182c10a7a378c707828d1b1a066c77580291dde01d40a38481091e121c7798efb1de20b948e64029819e02f46c68028819f00547718d751bc6383c013828d058214f42108ef88053033c7798027002a3b8c1608de31c1e0a3429e8edb1dd200a42f381251df63be4210848b1dee00440bf8ef4824b00a42f38de31c1e009c00a8ee31db6033c77982c1051a14f40a3890b091a160c1928c230a163bd47728ef70b6212542cd93e70f5900a601380151dc60b046f18e0f051a14f403380291df617dc24689831c2500a676d80cf1de6009c00a8ee30582378c707828d0a7a051c77c85ef086e260c1c091d323863bc477b801100523b9472291c4805324a40149658819f009c00a8ee30582378c707828d0a7a10d423f8d750de901f60ec8124802b056417180272b8a05640138de31c1e033c6f882bd05c63bec16d8ee505c23bac03e842b01ba14f46f18e0f02c63804048853d1bc6383c03381470ef61f043ec881d1cc6193c0ee81d51dbe1b5c77b8edd0b6a166415389f30a5e005443a8ef082c70af41718efb05b63b941708eeb00fa378c707853d091a12242478eef1de23bdc2238ef91dda4ce438887190f2a21dc17d8edf074a16d44dd81a725fa0e1c76e407d9bc6383c29e842b0122019c31a8ef10db63bb4020807d0e221c643ca88771dd23b7c0b28edb03b22074246810daae63bba067c15905b63b941718efb004e14f46f18e0f1df20a640678ee10efa18b431a87931de21c5436d93391dd9033e0ac8ef901ba033c8c88472819f08b40138de31c1e0a640ac82db1dca0b8c77d82bd01ba033c039800f1de218d408693391dda018401b83d11dde10dc56b415980e6051c0ac8ef3239a3bc412f81631ddd097e0ac8ef300e6051c249825e82c705647798073028e058c77b849504bf373c06f416382b23bcc0398ef9004e378c70781470046037c24b8efb0bd60b1465e91d282b301cc01382e91bc6383c0a38ef900460a6421f80df02b20a54777878f1df6058c251849d050a3bdc778832105ea38f4285865d048600143e8871b0171056677c8027094e0ba40ac8de11ddd05662f38de31c1e10fc013853d0f1e3bec24e8ef124b21f4438d8884804f3b9c0138ef8829f01040154125864231d476d40b9886a3842015c43b1a85009e6f18e0f001e051c01180270bce11e40158ee3054a50c42048ee1007e02e477785eb086e3bec03e849d09461c447788ef70f8e090c774850b1c7235ba05cc2d51bc6383c12f814e8057009c01181470bda17bc77d8eef05b249ea013cde31c1e009c0398ee305222384013802b0d6a01d4039892100e20d443088eef1bc6383c139833080573ba4013802b00ea01cc30880d5028e39fc1d89495074500ae6f18e0f00e63b8c148807102b23bac166819a804f008c6f18e0f001e051c015802705220a5c23c8ee31dc23ba49379197045a0cf490f847b066605647208eed087a02e4a668eee81733bac77d849f083a3bdc3788cb6804f00ac77d80231bc6383c0a38423004e3b8c308827724e6037c77280b905ae02448e28eeb23d246ec38880811bc6383c21e8eed1dea3ddc78492191ded009e211802b1df6008c6f18e0f028e49bc0138eef106e10dc20a8ef3092212547788ef7079a04943e8871b082e465c770803f00fd105e6f18e0f079a04943e8871b086e008c35a841900fd10566f18e0f086e008c0078415082e3b848cb822d0d6a390477681ef00821f4438d8e10804f0b54011800f028e215c24c841f1de63bc43038039225a09e401346079bc6383c16a8023028e215c779843f1a85108e0118de31c1e051c2118ee3054a0b54a188ee10812105c777885704be3bca2fac23904fd105e6f18e0f086e00fc23d800f028e3efc03e8ef10e22126c3e38ef7082e23f471e8d6e884700ac77d80231bc6383c0a382cf04ee49cc06f8ee5017247148dd871108463bbc24684208847378c70784231bc6369a13bc2cf0046378c707814701ba11ec20484211dde215c24f84991de63bdc778843f0e5209dc0eb81dd044e3b742bb8eea884310dc37a44099bc60564707402b8046378c707814700560b6477980df082a10fc250849d1dde3bc492c87d10e36108423c8fbf007e3b84a1884091dc511e66f18e0f05220a5c77194311dc110860a3802300563bcc6f18e0f093a3bc42508eef24b21f4438d84a31dee10fc20a84091dc6181c03d84199bc6383c0078005008200fc7768ee1232e08b47208321068639e2204cde31dae383a1c2c10311510c4e16291da83df11fc21692b082c70ba477d84a31dee01b420a847b045a08d47708ee5057e058c0f742959dce14f425084991df63bc413f822d046a3b84772829527f50bd60ed81dd112d097ea188ee1007e097c24c8ef11df210fc14b8d4284bf097c0a3949a85bb3bd424f8f771ad63bb42148617008200bc7788ef9054a3b9c14c8d42854b051c12f926e84c33b9c6fb8eeb04c2025ca8742619c660c8429e800f061e4cec3d887b50e2a473c71f83491db5097e7a881091de608de774832106760cd476d87971dd508a6146853d0e2a02020cdcedb03b236520acc0eb1dbe) (q (ReplayFast.packedGroup 6 0x8b46c68de304fe182477d84831e124a040c2400b9b1a3b6c00a8de308fe12342458ef32502001e77d80111ded001600580071dc60014006cdf71bc6383c8cc802a800b00140cd87110ef6363476d81d31dba002c0038ee31b72003477383651dca39ac1128e7a800b002c0038ee31b72363476d801501c2378c70780672382001401f86ff1dc20c8401440079bc6383c0078ee104460054070800b004e001c38891bb04de1dec0678ee71cf63b941388d8d1db636e41b28c5b03a63b72007c027002a03840678ee7001e0e945958007804e00540708de31c1e01e40cd8003000d003e0678ee7004e002c6c68edb002a378c7078db9000e074c0ed81cd1dba3bdc76f928103361c448dd800f1dde364c77d90590642467c2bb400f802a363476d81cd1dbe4a040ed8ef703a63b7401380cb018a030c6f18e0f001e058c11387b31dd9089e03083d1006e088413885e72579058e00a8d8d1db6073476f928103b63bdc6f18e0f0876058c776419b802a363476d81cd1dbe4a040ed8ef701c2378c7078c1f01023bb47018eef02c73ddc77a4007819e3b9c0138d8d1db6005407080cb1bc6383c033881d23b64704370871123d2001c04082710856102c2f384271ddd033e013800b1b7200366c68edb002a041476f81cd02123bcc07080cb1bc6383c033881d23821c440208081001a3bb2013c015019603240618f28801b10d477a93511ddd002e6c68edb002a03846f18e0f1dd6076400580271dc5002e6c68edb1bc6383c00a800d1dce041476f800b232e3b8478e807d9bc6383c8cb802b9dc20a5c77c400d8016378c707800d05260a3403e8ee1045a3b8a006c01501c2378c7078d8d1db63bac0ec800d21be3b8a006c00b1bc6383c006803f1dc200a61168015019209f2006cd8d1db63bac0ec8de31c1e019c00a80e12382002c7758d8d1db6005406480910006003477280291dc208bc03e802b0e2246ec067897d1dc5033e193826e80fb00540648de31c1e0a3413e8ee2805700540708de300f2383a014c00b1b1a3b6c7758de31c1e0a4c0148ee3064e230a014cf190017363476d8eeb03b2005407080c51bc6383c007832100523b8c03e80910126002c7728ef1046a033c776840d1dc200ac779810902c500ae00780911dca08d40498ef1002a03142068ee100160c846c68edb03b203846f18e0f0056058e0928ee682b316cc1c34125829a46ac3a940cf80fa002c00183211b1a3b6c0ec801501c2378c70780cf1dce0424779843b286601ea067c07d0016363476d81d90642363476d891f1bc6383c3888f3e80fb0c846c68edb03b200540708de31c1e019c40e8711019e00ac03e8ee71e7e3bb2067c01501c2378c70780671de64a040848edf185e3b9a03ecd8d1db607646f18e0f002a038406280c3001e00ac7738ee906660cf403e8ee1007e0a4c6b5826680fb08b4720402b9bc608dc70740299b1a3b6c77581d9002a03846f18e0f004f391c86f401580523bbc0678015093e32f477b401580523bbc6f18e0f004e0054771828d019e00ac76d81d91dd6051c03a93e71dca0b0429e81250e221c648dd8795238a37fc2f38ee1232210a2015c07d1de600a47778027002a3b8c1608de31c1e0a34007814702b60c840928711237609bc13a80070bce185c95e8ef100563bb2092c07d1de600a47778de31c1e009c00a8ee3051a14f409280811dda10ac96340cf80fa3bcc06780291dde009c00a8ee30582378c707828d0a7a056477680410876099c6cf80931e5905660b18ee50132033c0148eef00ea009c00a8ee30582378c707828d0a7a019c0a383d102b2476c0498ef10932037c16f8efb0336179c6cf842b2251066e00a8ee318fa260a0acc0291dde0564899815900523bbc24c8ef1012610942f3819a82c701f477980cf00523bbc01380151dc60b046f18e0f051a14f40338091044e308ca1591db0bce1e0438a81251dda0f440ac93af298a3bc477d8635054d05666f18e0f004e0054771842b04510496020843b1c2101f606780291dde01d401380151dc60b046f18e0f051a14f403381470926049477c802301be0b7c772809100fa476c61187150bce4ce42cb8eec80fb04940148eef00ea124c0a38ef90046037c1728eeb05be3b946f18e0f004e0054771828d02c6073c03e842b1dbe467c8d48da8824b05640148eef04be04947788efb00523bbc249814700ea0564139816327ce3b9431a80151dc6033c01382c11bc6383c14682f1238909ce0928ef10126066c0148eef02b2097e2f389068337033c01380151dc60b046f18e0f051a14f40338e1282c73bac249814703ba073c77b8edf25c616d43d6859a82b33bec0148eef0926033c01380151dc60b046f18e0f051a14f40a3842b0452325c77c8793108a17b461483df0ca20df47754125802a00a477780271df6049477580cf1dc6378c707853d02b210ac64b8dad227505660148de8824b00a47778493019e378c7078027002a3b8c1468f34819f00a47778075004e005477182c11bc6383c146853d028e11ec6c6819b1dd64f9c77280cf1de604940ac8efb0b2e3bb402080790e223be48dd85ed2389033e0678ef7004e005477182c10a7a378c707828d1b1a066c77580291dde01d4241847d1df63bc404d92ee82b3051c0148eef00ea049477d84891de211ec01380151dc6) (ReplayFast.packedGroup 6 0x10b4873415183b6142c0a886fa90f7150c24d89c48ca3120c162865090eb11f42569211014921ce0a084fe90e3133465a44df89be137401b47778d0a1dda3eaca37148a28e451d831484b3120c259405380a609622f0c5bf03ce16e215cd1fb09760ae217ac6ed0b760bd42dc4443904e1f5441985e108860a242fd486f86b61abca3e449d8d26157c09a89a088e71274239412b8346137c095486b81323e5242bc08f247d214e6738d2707da354a421c8431bb9213e2b485651a0121361c78368908b0eb49c248159e4a41c48088ec31279204e804828b2079202e3668566900b07440ed8f7c8fff2364552824b049a2cfa3f0cd2b0abe29123e7c6eb12c61bb23e4c091057e476a3dcc6830d0e183a152c2a5075518f6347863c8f6b1a34a8f47b386be061a3d8c1ab00091e5e019802102851e3e00c802500de1e3a3c9c7930c4e18ac64e479395762b123c7c1430311017e8a0805e8efb038c96c477b83ee2e123bbc12b17451dce7c88f7f0bb63e2a3b8c55b141d1dbe12696a68ed728ac2af855b14591d7e0fe81352a4d0b3635b850085930b3416490308ea7528c2a547518246360a398c4cd0af21442396c521225244cc24f9555084a036c06e93850a3a1a1c3418689061e0c5c00b81a50e06265c3074141827a050401b472982aa2572381d62922a514f60e5853c85eb041c17a42658396099237fc1f31ca11bee24588fc8deb1a84b0646f1886625e2372c91d12a51b86048894a8d9303b44424671890632222dac6cd0b690e4e06c8392836b15740da465d851a5072327c48529e1160e226858286a714841a9412586b604921ffc47f07fd18d60808dfa8c5b0254938461f81c61b92115c03b121107860d4822a836f06dc0f0461381fa4d3a1cdc6cd19a90ade1cd82b6862b1a44aa3423f862a08fa303c69128cd1776349963e8b6b1a4c66043938726518a2ccc5912c050c46188935a8b2f189430f458389260b722bbccf91a1615bc68145479c36271a05ec547017914f60728bc68693074c3ff434386860d241ee4479855e2012214c05b07a60ff216fc2df26e1108e2178d088843077436c873088334cd484a441785c20a0a20ac56f182d10362918e4b2d6d10263d4832a87bf15bc1bf43bba40a38ea1c3c58f26410e0623292bd08c50dfe0fe88be86a705041fb84fe867b4f149ca4331a7621b6c9c243138b8617e217dc3732af50bd624b800e85e316fc22a818485cf1a3c3488cf085bb16dc1a942db8c660b5614182e106d10b1e0ce9586858357e49e142b185c20a12156c51b0d950a9e348938a854b1ee419542978d3a1af211bc2372c0d0a56126827484ff20c42fc42758d26202c36a88270f4609d213bc25110461e6c13aca4b0bbd09ce009860e84e307c42cd4233887208ca0e1c1f30dce070c251826f833a1672130c47f10a5097e0e6820284ab186434c91e0846f0eec1dc89630dd508b61168ae4846b0f7489942338bb63392116ce9315b908a62af941a844f121c9fb42258fda19c42ee4223823606920f0c11b03c20692106cadb0c4e34620cdc24d021a0c7a0b1c04701ca06ac98e819282a7164c0a3c1f30f5904ce09981471386054c2d18ff682a73fec1488e6e828f255c14b828b1d0a168c740413382663f2c81785a3204d04ce099814705123f5c2d19068828f397c2d18ed48267534c83141258a561abc364410da8b21782067c09b0936503a005c00b1e3e3c4c1568f1a817b07b4b3a40bb8b1626c406f407d8466517203cd067064e3e82015d5c5075100a69c7820d12be58ba013cb191bb900560f9859a80271a1c33f834c802312040ee881c801f0b94a09400d81e20c4a005c00b20de0ac4803400b85660abc800400981e64c5a003c05b154100160048321001a3b8c6c68edb000a005400391971dc238b4783400780120c840068ee31bc6383c0a98005017e00540708ee702160b1415f80071df63b947778ef921e62de42f38ef1299a0b9a004cd8d1db6378c7078005002a03840048ee7057e0b0c0038ee51dd63bbc77c8437110a0d9452f87108013003477180051b1a3b6c00a80091dd6002c7728e2d1dc208b4099400b80123bac0068ee30016363476d8de31c1e0054070823506ca3b7491e8039007e09547704009802a0424779800d1dc6002c6c68edb1bc6383c00280bf0176038416880091df601e43888013123d00366f18e0f02a63b7c00a80e1001a3b8491b871b0fd600141668eeb059e3bec0628e2b1de602fc06581471df210fc43c84b31dee167c936400d800a0b1c772801501924dc2005c015019603240618f2b000a00540618de31c1e051c0068eeb05861ddc7738ef3046e01f2003c00505863bac15f8ee5058a3bec1608ee31bee440a002c015018a00140038e5d2501001e0028de3001e005408580071de2002c08640079b1a3b6c6f18489090e001a007c00f000a02f46c68edb002a038406580c90186378c70781470212385c7798efb0902004477b8ee31dd239fc7758f2921bd003e00280bd1b1a3b6c00a80e1019603240618de31c1e0c84007837f1dc5003e19080bd1b1a3b6c00a80e11bc6383c0078ee100223bcc94081091dbe3b9c1498125239e09849f08795002a004477981091dce4a0476f88770c2500460058eef1bc6383c24084831dee3bec30482dc801f0054064800b1dde)))) (q (q (ReplayFast.packedGroup 6 0x34743698b651b3a2fba120d69504810a6e2c3851d066216e2120c12d03f31b4c3678bef1bb234720efc5870dd1035e276916f1761031636786d1018a035c2c38d0681af1b4406b86cf1a0d06f61c787ac81af00641c7962901ae0d744ce40d78d9e347400c80c50b22163c2b1838f2c52453c1de81f701a71b4c3678d11077633fa062c07300eb1b3c3688d0680e7581c340838f0dde3dc4486854a80e314a417a4019818a00641ae80c50032104414d856301ae0e3c9a3406f898e0a9a00cc8cd00322562012c4c7026a54aa00cc0250031019685f880720d20c9c7d240258a4201d4039806f08c6227440d40198b5e034c03983eb004a00640328299052201c449a817f206d01c6039806f04ae272a032c019018a01c41d9835700c901c644e8019018a01cc03888a3076a0d2c032c5af00320fac0fb802512ee10ac0ef80d70dda158c19285490aba01944d286f1228d006600c80c50b5e035c44e81df004a01cc0de83b1123906f62d7897707d6009400c80c503be035c44e824106ae10ac19285490aba01944d289912b3a2442032c065133624e44918131826a531a032c6c110ba1e6c032892f121e517447a40658d82216c3fd87a510c620cc42e87f10aba1a6c8a381f901de0194263959d037a3d94288888b120a01041e289b7026211fc3888715299a1bcc13485cd06160cac61385f88a9303141d288b5115622b434d86c1098e152442e885b0fe21fec7b28513007a1db2192c325116a22ac456869b0ab64522192c55d0b4e205c40c87f110be1b044cd89a529f6248a120c0c500e601bc2b185ab0dd9009612085af018a00940ef80d7064a0ec61d88788864b538c0624025848200661f5807100de009400c94ee848309040bf807300de22744e742418b5e0fac069807100de090444e878f1cda24d4192481b8cca039a2d5c3b101cd0906038806f004a006412043eb818a083c2d583eb02f2395c0e34325864a3a622d5c0c50b5e588c06b444b9e96388c1448f46882314a4062807100de08740c543af9166146c34084fc8367045c0d941b988fe10420d9c52f0325035686090550bde42e2062c1b3018a035429381b8864b01cc0378324836703540d981b8864b0a4c1438e82836706cc06241b99d7e035a06ac1b9018b0c9446480d5018a01cc037889d0602039a1a8c0b500f509060a18184837306e403a806f06be14ac8b884630976077a0dec5ab0abe450a0dcc1b9128a06f440d844b132238ec42e879b00e201bc1208183025a243c06b94571d7e24ba120c1f7121e264471d88670f7e01cc03783af03be0ba41a8892f2abe0904468444b92b2034c062807100de1484225818b027e087a40dc9590b5f149c46c41bd913e26220dcc89f037a248c0dc897709c6256429388a8837306f4038806f0ab606e40fb8183122204b4a8241b980e201cc0dc834b06e606f44a2937d122106e60dc81bd122106e62ad807100de38ec263885d0fe213b409686c3098e156c71d885d0fe213b48a1804b025a219440d859f037a034c062807100de15242d788df136e1c4c39b8183043e069c8708139021e044477e81b91ee906f64ac889f128a01c403781bd025a23f44bb81df030607dc06b881f0ac623941a886f10d7e219c3df961f07550d46039807100de0d2c1a8837306060eac38494a50f7a09044e5885f1c762352472c959037a23f406b8ebf128a227c4ac81bd11fa01bc038812d12ee060c0fb881f134a237c2b180d703be24e435483050dda0dcc1528f590e11207e039807100de258440b881f0f361efc1d583af06e60ba41a58549127256fc120858511c91526378854891fb04b4293844a91d7074410148df80ea01c40378e350a163a7a454c07100de22a20dec945113e256446f869109c610ac038806f004a062c0c4878f03ee06f40d3821112ee156c7528e0b1e46307443048a99152062a46fc8df2a5e156c293897691bf2694293897701ae3d943fc87a31d7e515c49c48d992b206ce03a806f036522a6108878e913f4edc45480d501a651c41d1894528e201d40398325125625bc1bc889f0d8e1ab448b896691534464a3880d6914701cc0378584913f01cc03889a69113142c7d14815806250bc26b81a48f630d9c34546f18d361a7449846098c121bc46f286291a351bc6311861d1a2d182656c8b1f0c362c8a221c4431d9e35b486b444b80de3aca221cebb0de23b1a119c5c30c52110a029d133221e127c02985b902fa16f2029d133019618248878667011201443c180dd11d622a4887913301ba032c06d849f11fa1824333808900a244a4225878300a6452c1198a3d080618d40be88de8807100c54446359112227a119d12908961e0c31a832100a6182440a823311b21ec44eb88a3201923663c1817d263e3d6c46c48dfa0463c4480c90251e92237c7d948d993ae2652451c8d91f8e168c80d47b191461ec46a642339f723ec47e082331f7923f630486670112014400e86352ce21e0c0299129089623f40d293850a5a423485590a30466403a47ec66711d74d8c18048e1812e52d246fc1ad15e21c843e2850d078e43a47129028911322240d781a91dfd236621c8a3091873c940d78fde915322a43448e15003e46fcac648a99c2a007c305833304fa0374899444b80aa112c044889787a2112c61a4885885e25ca37dd0cf21b6) (q (ReplayFast.packedGroup 6 0x1d5c1b987070ac6195c32a86b5004600ac5be892100260d540b681571172037a015c02903ea5552014c6b50d7202bc296802b0ac60544014833506e6173c10680730c560fe4116908c80531ad401581510d7202bc29687ad0b26062430688370d0a083401495a710790cce315862515c9062624f91330b3600841a183dd018e079c044833303150546308860f093e303a015c6b9015e14b43c986b50bce0c84a4a820d2712219c3df85cd06e6173c015833f068a0cd47c68189212e142c0a8862b0c4a2bfa0c4d12907ba08d430580530196036c0c4818b22463f2410f402b8c22183c2e992d300551736a4a820d015e1b3435c852d07f22d0411686270c5633f45c183ee815f1ad435c8023015e23c41fc856304f623541b981f3067e0cd42e785cd041a199c2c580731cd208d471b841891ab1ad4478827b11aa07d447a48d58d6a23c441b958c815f1ad405785d30c1a07d61ed9576815f1ad4478827b292a083436688f50c1a1a14057938911a2237c01182112bb2130425c948b03d6037a057c6b511e209ec47a883703ea02bc1a741f5804623540ab84c10972037a057c6b511e209ec47a860d07f2008c19d88fd02fe06040bc85bd098212e406f81f5032e067c12b80af00c6218a47ec023117216e425c85e301bd23d69699525226523c630887b90c1e174c11a92d311c30374a92420d841a18ac47048ef8c56189411684eb15e923960f5877691c3189459048df8d721a3442e91391476210246cc93309f923562dc81670b7923461d6854a919f195420e86108ee3157c3b8458983e6037a007c21b001d12d62df85bb0b1212d2466c55f29ad22b635a84c50d0a1a245be8355080a051428a48ab8abe155c52d477b8d9a1b3c6f546e382ae037a2bbc56f0e0d1526533855f14c510463678b1c867b22ac518433186623372192c3d70ef61c3a166c51d0b750a6e2bb85690af233ea12ac07519d908f62b488be846f085ca24833d13a507e618781f103da0dc41aa407580e65a5412a407399d601d412a838f00e6005c0fc86b3291e3d7cad5899f279507e603a8255071e1eb40398237002e22a4038868d0fda217c9d681f9047908de03a825500e6005c454838f2c521a340388b610fda45445ef82372d363112039c38f2c5201ccb0c829b07d647d487c81a504460b3214dc38f0b1a268c3778661077908f6346807113aa311a0fcc07117c254ec5b1407599d6326c03a81f90d1a0a6c192823d12da10442ae8ad0882325b43468071082211041b987ad15a910460388b5f2a761522192c0710c321a64208855d0d790a6e00b88cc847b01c45ee88cf17c107e603a80711a1a005c1928a3280eb095403a8883053607e44b689df047a22ac28e88d1115a1ac43d6888f073202ec01186e2915b1474468807116c625a429a868111a908f603886190d3222b435e41f980e22f645ed8a050d36156411e86bc80eb09544b2829b0a3a34144418a330ab207e446880751a261ac446ac88f017523462c685e2919f51d422048cd940a25b44ef43258aba0c92464c6211a2508de3598357046d22d641088392d6922b614d88aa8dc701c437186bc83f301c40fc86bc9157156467048a99462157467148a38192445a3e7c3b50f9d22762c686ec90cb21945484883827e084428e81c70b7e220c281486584a229da208cbdd13262d7a173d29127090956173838f2c5209541ae886484ab0b9c1c7841119e233dc3d68cf3159e2f5c126825506060c141b48c3f286e1acc631486b8b1e1bba1f5c2ff07d5209633186ee8cdb206437543eb8b4e206433640738b0e01ca1a5c69b0d790b9e66e8c9b07d62e0c1738071113a33943f686d5104a1efc56688a319ce1eb41b9886b0695228e30e93c3113f09345ea489d87d6005a435d63d00e211044fa4019803221aa445c01911c1137e00c84de8eef00643bb4873803221ca3e7c0190f9d050600c81408e53006439448658032267219ec019067908de00c8236819f0064067486380322e8a05dc019017520fe00c91cc800f0064003400f8032003a40fc01911e11b7e00c86de90370064604429d80320a7240cc01917f9205e00c8962900f0064550438b80320e2a3f9c019107d1e3e00c962a8f130064a46475f803249ca378c019282119ce00c91248bf300649aa45cd80324d7a2d7c01925dd16ae00c92928b4f00648a740df8032037a25ac019096900de00c803689b7006426d454998860fa4687441187d6337c5c1807107de33aa1f5c63919d60fac67282e700e20cc442087ed10ba45443f98a31119e2f521f5c15d19c90ece2c3957c8763094424e434b99f6131ca2f807128710cc62af8a30864b0fbc67e4241849a170c18295fd2a2d07e634d8cfc81af0d74a3840d38c4e2b32062c6270c322b5203ac62115a501c603886cd19d901c636780c500ea09040698c9f19ea01c49a385630b0e344400b8a3501ae2fba038c6cf018a327c1b980711a22005c51a824119ea0e64624875f17dd01c606986ab00ea161c0ef80190d9e25ac06986ab00e1035e3698673026a035a069c33100ea161c2b186cf1a3a090467a8bef03f204d4096832501a50cc63678d1d048233d436986732afa312487b885d0fe213ac68a86cf2c010c9651a81f729cd0a9e67b88ef1a2d090612080752742148c15342f58ac62112153c6cf1a2a) (ReplayFast.packedGroup 6 0x55c0f296050a421ad40118133067e0cd40c581871c9e021409e88630c1904ce29080230c1e184434285d50ba6111c43940738a42014c35a8023032e018e33380630046148402981970cce1ad4467860f0ce639a434285d50ba611941a9872902820612029c6b5004609ec039860e802700a4013852100461eb402980130caa195c0fa81f10436320413982790c02136c099829a80271eb4011801304f609e409986672362008c13d82790266199c29086b500c504ce29084bb032e164c0f684d70aa24ec49d08353027a201a029c029004e1484011819f0cbe014c0ab821b2ade116c64083f504f2180413840538052009c0cf865f0caa3f8432b863f0a421ad401180df010e118c232841b199e17fc10d83f70e5209c43f985d909ee059402985210046037c043846506d2005c1738815045e0cec2bb813315bd0cee201863513d2189c53140538f5a02bc0298e3b2a6a22b2173c017290509ce290808507ee118210dc41b199e26b434483530fe5067e014802704e609ec10d80c72c0a00a4013821b02ae09cc13c86b500460b9c41b860d0d0a174c1a9814110c6067c3bb42e78052009c10d8fe102ae031c13982790a42008c20d844f088e05040c295d110e64cf43448370843709cc29086b50046086c333806380c601cc306406384f209ec20d841d0c0605043168e6904e2095c1fb806284e71ad4011860f0f721a141aa835302aa218a10dc6b50046065c13d860f0c221ee410d868506aa057c139429b8046116cab783f5103d09ce9a9844709fd09c626d881e84371ad413941798caa0a6a013c0270052008c0bc827b043607cc13886530caa07d2138c02902f209ec013821b0732008c0f981970cce2c540fa421b82f209ec01380290d6a008c3d682710caa086a138c02902f209ec13880cb096e5812138c7ad0052009c011817904f607d435a81f882f3009c0148023119e09c40f981790ca60a6e32b81f482f3009c13881f302f200a446780230cce0b5c1cc81f484e300a446786b5004e008c3d680130cae086e0fc81f58b36167406f8527043612d2009c8cf0d6a183c3dc801303ea0d540b2856c82f300a44678027097605e20cbc4b7097e037a013c02906860eb414d8029292a02bc1a18fe10d7e219c3df885d0fe20d3c13882e7068a0cd41b98023032e021c1bd805303120cec01383ab12b63d921bdc3730d1a1b343ab863f0cce0ba41d4876b10810d3e01488e3002d0d0e01482e7004612dc19ec4bf032d0b9e138830f2b190a6e32a841d094909c601488cf1fc209c4a4a86b5015e0c84011830f075a0a6c1b9819701c2021c173833d0c7e1d5c02981891c76217442d88670fe21fec3df83a907560ba40fb810b06760d0c5be845f0d0a016c2a981a310c50d0e21585e7080a4c9426285110a2a19ec0ed914327822534a1a88590e7e1d143a3874b234a1fac95388791d02392478683651d1d0cf6307868511a10cee57d86271b150b9ea2980af002e2924661429b8d6a0c3c0148fe104e252540578f6306aa27040b4816502be055435f846308ca0a6c42e885b08361fc43fd9325098a138445694e707ca1004ad3806109d6359c0998aee8537183c33385d528160da2138c029119e008c25f8197005212fc46786b5004609c430889210cae1b8c1aa4271861e00a435a8447089e12fc4678fe100460d341aa815502ae057c06f86570c1e218c00b8f2704ae018a106c01503e60e7c06f41f58d6a1eb41388354832f0e541cb80de815f1a5c05741899596189c66b4129951e189c5e840af8d36014e6d88627160500a6187802880570f44aaa402980a6194c106863f0052158c383402980a6194c106863f005600a435a81290e0e1d5c057837309ae2e444e0412980a6194c31f802b0052083417380af0e0d01ce2ea807280a70c3c01586b500a6054413d812902f31ad41f4859b002a07e2094c0cb092a5812039c6850ba60622029d495005600a435a8129108a02bc10680530b9e0dcc4e0837100e60d3c00b953080e7525442280af041a173c1b9837102f2065c306868500e614020cbc0cb25922382029c6b5025200a4015879311e209e4a4a86b5108a02bc1d680db041a1a5c01193890b9e42a4871885b06e60df41bd833b0ff60dc47cf80530c1a1a142e9937910e61adc0d2405381961014964860b083e439426280530282144476893eb1edd06260a084fc82535254106802b00521ad401182350c22183474686850ba6211405781410a02173c1b9837100e71adc4228017034a2ccc5988666805700a428e802900e606240158653041900ae01480730252062432a802b00461b5c18786b51722135c944859d0b5e07e2094c6b52b5a04a45be41898d6a23c413d860d11ea04a626c83d109f501ce34285d311b20ff427d402b804616ec2dc802b0cae082c40d402b8b7212e445c85bb0d6a008c478827b0416037a014c0290ca600ac03940af841a0a6c315862526f62c42039c333041a1a5c3668b83198500ae187802b005218fc329820d0eae0dcc32b865506e201cc10d888a80e700ac014863f0ca608343ab837306e24e2442e87f10e0e158c34b86cd0cae19540118129098a01cc26e8189032e02bc315862511de22ac57a4189a702037a094c029172200aa057c33d198501ce09484e10b7a068426080de805700a431f8653041a))) (q (ReplayFast.packedGroup 6 0x100620085ed0bde4272200d03f0bd6412a1cbc3971cfa17ac74443fda07e10d482143e9a19e432421f8eb88743482c9f183bc872f17b44734377a01610d48064005807a00ec002433f81d60812045c08b08850b2e20c82cb13023a8a175d2e3281a576a171c82d0fdd0b4e2af855714c10b2ea6c842d1d390ae684e904b0bde42ba14fc775053d0a8e28184bb1ed20ae42f0918e852f27dc2ac8b6a84b34d244578559135508462ac8a3c83eb27a42ac8b0482534f5c431881e805300a40948c56837b31a42af8a24825304a40148c52827f0b8c3754129842204a401480d303ea2174411949107ca04fc1cb81bc827f14749d88503027e09ca112ca1b0ab231da094c02901a60844094833d027e313434d8225273a0f947b08c52844b586c628421180521b3c34687ed10be034c0fac6bb0d360964b18402980522fbc069869d0d7621743cd8b7328ba00a457441c58d76217442f8823044904be33b84f0809b1e0c73b4049a692231a014c029096a034c0fa804906f6137a024c0d300921a74367829b2af1012634e86bb10ba1e6ca2b8abf0092216c3d28305065e20ec36785c51ec24dbc02683fd048e0fa4abc8571025e15640d881c5099e529437c83750efe1f7415196b51afa4d720fac21117d608440fa802911c61a742008bd484231ae40fa869d01a61aec42e879b28ae04b426c82110382071c9e984da83eb00a40698297059607d426f42cb852e00a406982cb0d9e1a74169957885971a7435d885d009a31cc2704297852e2fac14b80290d3a1b3c1759578852f069c014869d01a61b3c026833f0d79013634e91051ec2013435d885d10764dbc2e2885b0f4a1e6c367830528ae091cabc857107d20cbc16584cf09a24b020a5c37702960cb2014c6b906be034c1d0869d01a61aec42e86cf0d1a005c0148297157e306c5c98a10852f100c27589d680531b3c34e910500520a5a13cc2790d150e8628e90aa8427084c1d044eb8d9e2e4a270c6cf0d1a210226fc6cf052d136e1af9638896b034c34e86bb10ba208c3cd84b489b3084429387b327a6070226ac6cf0d79132612695be897f157496f44b5896a2b145ab945d17a112d6a2684a594ea27241258b2c87d343dc42d86cf0d3a0c141f49578859757040e2c04d26de1714367869d060a515c1238571065e0f2408a87010dfa1e0426a8533038a4d7416582a2872f0574629427384e6285212ccc6f13262d120fcc39703f10316062860881eb03d412c44798d421cc2232c0e308f10986075826084f31a0c13c434186821d4222ec365133d111e08c85c0844b1a3c112442180ce4702207c6cd081d107e0338c86856f036415b423f805a08fa20ec0f11cc500260e8800888371a4cafe4401926e2f8a1fec3052d510fde503855917cd09e634482790b590fa634685c51ec2139438243a190e232ca117c22f147d0d5651d83550ab234821cfc9e10ab22b821cac8ed14810dee503855f17c50d5636987d486a70c1413d434f8d121a0ca5c87b882cb4dec0b2434586f22a321a1c69d0d32323218bc1a10aa10b9e4fc8d2485370b9c69241558d320a6a069c0d302a90bae1758d4882570c5c095433facc62fa2094cc510ab6312a069c12901a6238c00b8128867b28542ae8c508677291c2af8d2c866f32842af8a2886672b8c2ae89e085cf157c51f4271891e10820decc4b0abe28520abcadd0abe2782094c1290992034c0de862704e20b9c5f595b728ba47ec3cd81f70f76484c0ab8ca885cf43dc42e879b28ba28442af855d17f6146460d42d394ce15246bd42718026314a0dec27115ca579c549412988ba1ae400981bd06be095c34682e705a6189c1998bef02521b3c17788d706e60de43d68c2a8667517412487a31c0a1b52169cae5002606f435c835f05ce095c549953b04a238120dec2e727fe06f416942e780262a9c3138c5285a71b343678b290ef50a6e34d869d18e109ee2af813509dd086e33f821a81a70ccc672833301a509e62c383630dd9022e0458e371d6a10e476042738ab2313a138c013154d08be2ac8d3e83131e643d29144817707cc35981890a3a02ea10dc6850b0e1d4c0ef420d98824b9c37441f58ee228242ae8bf883e70e7c32d94bc828305045ff419f8ab235020c6c2ab05a652620c4c6b3074222720c2cd5327a235520a2d3bb0ba2540409681450d8505e626f855282af08742b64013802605560aa815682cb210c6dd41579aa6188457241558c32189c57340c58b2e03142cb88c915a5004e009813d86ae1ad498841338a3a08742df40af936a2bca039c55715c1018ea1f8a9880a7031cb30402993ae1574201402787420e7c0cb4013804e00a4011801300a607cc031865302f1018e011807303e6148435a806280e712ec25b84bf0419014e0098029004e1484011805300e604cc13c8601199e0d1419a80af08b607941fa8141030d04ce0398029004e004c02986570caa1484011813304e6118c5be892110c6021c0aa813d11ca037a099c029004e004c02985ff072e02be0398029004e004c02986551fc2195c31f9495015e148435a802301be021c1878017108a119434590f909ee04cc0c28337031904cea2983730d1a07dc1b782a1026621fc36e8189194e0f5a099c83b108256dcb5a875a80e7008c01480270026014c32a833c80a714840298073018e) (q (ReplayFast.packedGroup 6 0x5cad34309ab660c7c18487bf2c7a484c0e789bd0ab61852097c7f7025d189615f82408c431b345c0461981d646d2308ca23026a319a1f0c13507c1089e1e382270c76028a1f5c68f07d5183663681c28c1314bc2c946039132180c44a91871679180e58f8895175914ee351832b0a762122300d45d05de22822ffc50b1f410a6629192aa800b001403d429185220a64763828f1cf90a6614c828d20bd0a4683c8e95052240d22f1c0eb0101174e07984b28b8301b4049848523b516363f58518894b12944e48bd104922d5a2bbcb7f2b462fea2bac883002d15ae44f886487bb3a8475385371c8505961ee81651b6115a63c296b48ab3094498245558d2626822a3c61d0b8617ea299c47d10f9146621684ae89bf1cf43e3850b09162e543eb44d9808201ec4db80eb1fa113466ac8c5306f232a21eec16509a107960f281e7268d08361ee820c89ab198c36f44bf9c9613fa223c2ab11ed106e20b847522bd0fde81f848b208d08be2b4822e87df1a4c54e43eb8d221a4c5fd43e1ab3e17921ddc13515f10ece126956280c7018ca1f824b16690dee366957486ab0fb417d434b87f2022a19dc6cd16d90c5612884d885f71a7c205856f124d0bd625c838a854742dc2fb90528537170c20d429793262eca13cc3e504350896112855d04f107d60fa855d2a5109e62aa8a1884b350fc1f0422f8ade295210dc5190545071636686d1161d04a60aa8129195228fc0e28d4903fa56dc20a80130436356469983bb294a158c17d421b882a004c09481c52b6e2a520e2c12904f20a6c11781c5043604a413c829b045e0714009920310b643fc12c8d54838b04a413c8beb038a314a13cc12917d6105409482791ab2004c51f897f0176174c692427982aa04a46548a3f04f2314c0098a9484f31b34b298379025a04d46928d33290a34fc2bc8d31035222fa12cc2f5053608bc26b82592ba6354c18895770281086e6ac86b304350716094822f0536521409694c8825309e420a8129052e25b4199896d002607141f583e5025a4e74b3d8314852f04a49c98bef0d9e0a5a18ac0130d7a1a6c56f429787de2f92094c279082a004c18a833b132604a4359821b2cf60a5c96f41298026291c4c78d630d9e4b7c2ac81291a8d0cee0098bef17e61b3c359821b17ca0fdc1a5431584f210540098a95062a264c19d41298a3a0c3c00984d7290a25249d888d9025a0f940948df9178a356a19dc96d14f10c56009869707ee2fbc7b083e50a8d09e620a801304f2569c18a833b0d9e4b7a19dc37b14850c565038bef17d21b3c25f4279882a1ae418a827906aa0cea13cc315082a004c35c8279088e291c52183b30d9e1f52223c96d07d604d456e437b9a52233469b427997c62fbc3678278862b0dec20a4279862a2f9210dc4d7043609e220ac1550051071634681c50cd619a48ab441196ce157c4fb43eb8f6a19a433a91808627187418942118aaa0842192c6cd06490d0e34789d0867b01a4223427185a209c2120c0f30ae906663498240830b1a8420a41638396058a0aac19901a6005c0c2964703320cf40c2815512da0ccc4c98a7d150e1b3c1a5415597de1b3c0aa8a9b13b2137c54b4155871e2fbc3d681550ad62cba19ec1852c8e06640c2838f2b6e1eb4b0c834309aa15dc1f5833d082214ca2bbc3432d4a1af21f5c38f2c5206842bb83b9077a05c40bf93a0867b1aec42e879b067a18220ccc185071e58a40cc83eb134616320ccc38f043a0ef20c2c5c1030a06642f18013132625b454545e397e606660c285c10bfe004c0cc85e314f117fe0c285c1165e004c901885d10462a4c4cc8bee8a8f14749d8437b8026151c1bd8013240621743668c18830b35642e0813d0b822dbc009920310b643fc42e883b0f362b945f595b3060606122e0c0d30b8217fc30086028bff170430685c10d2e17fc0cc856b17dd17fe2f185c195ca17fc2e0460fa8b253722a3c1570a8d17066158c930b822eba306cb7713262fca305d69717c50dee4b6837a8c132dfc59c89fb1b4a2d2a301ca8b1642264c552460194f2066454945ffa40621743cd8b6f17d6517462945ef88aa05d428145e392da2cba151d3b105451786162857a8bbb1d9c43c45d9803e0a022eac0e910e90d561d9835489ab13545f745d3826a511ca9686ba8b9f04d4a218da4867b0924a2e833d0bb916361f58c0b0b1a20922e6c1ed01bd17061248abe8b5b1b446a345478d9a480c42e8c1915c90bc60ed85468417082c2f181f105e11676045845f00e9166e04c8023012a002c07388ba8b2f125c24a86ee8aef169c330886a8ae322d4a264553948a15646a24551849613622a4c1fd054914ceadb92de89bf15741a5430d861a0e02158c6a10d3e36aa153c4df054d0a16347925e827f0a14158813e817300fc05c45158d9a1b446ea42ab81b20aac1b743a386d20e8c1b7c36903d60dba288d0bd085e42ca27bc0dd2aad13c62f685eb20990f8e340867f07c5102635186dd08122202275c6cd2cbd138637d8885219210cc86244df89be13846c442d385a635dc2ac8a5089c30fb46ab44df87da34aa26dcd3b189a0de465144d98d1e5582268d2151b9512d633285be888714dc76544199c3e0a1c71043e987d2106421c843b1da51066766843d21cd01e685e8079130d0ff61fe8e7684cf2a0c13380e31e41) (ReplayFast.packedGroup 6 0x40638123061e056a022c241207a030c06580c90de240cc06385f91e2a03fc73b86690c3e1c4c38f80010d061a240228ff500c208c2120c0c3019603243789033018e17e478a80ff1cee000434186890cd2041c82182411f6a438447d81ad05663d347fa805d0461090606380c9019617e478a80c30de240cc07f8e770cd2053c47d422b8a5e08aa0a7c0010d0e1a0c34482af029d08ae7139040829f1ec481841499cee19a430f85e31e2a03ec233400180024112029c3091e9900461118fb480030004083904301c2004481f806d08fe052478a822b01fe3f34029903d008e090481d90490a321f9c3f291d90fb61c7c0f7814f080214bc3a7424181fe3f340809033011a19a4083904301c20b0c0e7917c80a708ac22b81491e2a004481f80010cd201d407f8fcd020e410c23f866901c2014c2cf84ad0fca1c7c084422b82923c54008903f1cee041c821847f0cd203849f7861e82c73c5473b803b020e410c23f866901c211cc39087dd0fce12b42cf91350a5e053e07080c71cb2028c327866a829319a407b80fb1cee40cc2ea810720860004008903f01ee03e47e680fb206611fc33480e101961c4438c871b0fb21e543f584b30b3e412423388772076005436b86e72096100432840a586e60e9c20e83bf1281027607b8e77207e03ec81981072086038482493390b1a1c6a008c0010cd2041c8218f77207a41240088f1501ee03ec73b846720664ce438c814f106a410430b85e701a618ba008c0011eee19a4083904301c20044819810502023f3473b809d2466412c0528617017312a482040a5a07a041c8219049000219a407080c7264a181443d904108fa12b42cf8053226a51c4373852f0a8a034c1a68fb51a72529c62c816302923e0204ec4730fcd00460008f77207a041c821809d01960ba405284511cee042c23380110b66447c0a784832082412c30b85432649029697182350c0a199a000c1072086032c06380c9208e120400085a31f9a03fc2fc81051cee3c5481980118cd2041c82180e127de08aa000d047000240fc0088f15014a3f3407f8e770076041481980b9020e410c240866901c212b494b87e50b0a1c7c42582af05bd0296046806d020e410c3348241020e410c24086751cee040481982bf206202943f2871f019201149b88ff488e719a423940b9a09602e481981011cee04147e68669020e410c43c87e708e71c5430f40b9811a01b408390430cd20b1407a82410fce3f3438a80ff0c590046000903f208e11cc8239041012603e47e680fb206601b408390430cd200443129030802303ec07b81072086032400893711cee161405c8ff480231c6c3f5801088e7041c82184810cd2038423984b2802319a4083904309020042239c0f91f9a03dc73b8107208619a4070800301f640cc15f8f972061000682380010cba41041ec86771e2a03ec2394677a08e000432e904107b219d473b810108e740cc1628473209519d60839043090219a4070930d0cd2187a32ec1072086120433480a50fce1f9438a87db0cba40cc07d81010c5a3c5232ec669020e410c16182bf207640c433a8f150cba40f411588971ced1976713853706ca3ed2115c65d045519d633480f71cee17563649048814b19a40839043002303842564001820e410c823848100023c5407b80fb01f240cc0088e771f9a041c821866901c2000e03387e70fc61c54004800300f5004633481071c1a410a000c1072086411c240866901c202340008f8100d2076c88a4001811a041c82190470902038406580c9018600047e680ff1d9239dc033867510ae00447da903b1cee00ec819866901c2187c389871f0149000604681072086411c2408669019219d40048067000239dc08090330cee41042ea82b3055e3fd49b890308cef019c73b8087225119d633481072086038493b46698cd24112335cf4d06124102334c1072086032c334904908724d4481e4669820e410c81f8433209119560b58f80821339640bb8f4c820f042407e810320663c5473b81070cba1df2083c1031cee041c32d87350ca9196e73b903f0caf10dc8244655a07a18ae21e904887f74a9c7da4309834e06ac7da811b07f50b7e16f9030820f4114184904b0206041c7e680fd1e2a042431a86551e9a18ac2268467159919564e687128c6b07440e790470dfe40ea315d03f0e2e1d94184904b020639dc03381071f9a03f478a810920660384315848507ee41042d886ff017a40ec7da83a7263118ae388808d083a40ec37f90470913137c1e1c1611f010c260818e7701fa3c5401d80e106120f0ca40807b078640fc2468635208e042481982c5020639dc03380fd1e2a02340838fcd01c21c44315881d03963ed21e1d0450c6a411c2d8810920660b1406580c7089a4b8c8998daf2252014c2f383c30a5e410436b848908d249743ef4635820e3f340e880fd1e2a040c73b848f021240cc184903d00ce494c38a9339209118b630f8e768c571c4c38f8711021240cc0818e7700ce03f478a803b011a041c7e680e10c56107481d80a5814a0abc1b290308c571234244903f295a4102184d0450e6a40fc246810920660b140818e7701fa3c5401d808d01c20c2432e84208613041c7e681d1039e072c0e6904720763ed47c085b127a60e6402942bb85de092442e88670f0e1e6c18482ba8c4f))))) (q (q (q (ReplayFast.packedGroup 6 0x2947da808f01ea1c848ed80b9206600fc9858f148173000400682c3209616bc81d403f82ee39dc0b98fcd02c23e040e6904301e60274130850b208e041c0528fb5011e10ac08b904907ca142428784050a5602447038e090172178c38887c70e7a46f402c8ff5007e042482083d32951042631383cd0e16107c2f4830b0c0e1c142d48af881eb39dc38a80f4814b412473b809d085602f40f69041014a1c5430f80811e2a119c4e781bb0151029601180010fce170415e80df09460292083c1731f9a410c0bb8e7701e60274215903d136e1c6c3f584ae81eb187c0408f1508ce02e602c89ce813b411404e81731f9902760838001208a05dc07a80910f2e05847c0809d25a640fca408cdf0a162024823409da08a05dc73b80f5207a410c04e903d208626dc38d87eb01d612bc81f91290171041e0fb9045000205dc73b80eb291603d481e904502ee39dc02081a703763c54051872101f71c5407cd231209103de182818928ad03d61fc809181224112052d233209502868949040813b10ec0bb8e768123148427c903d0122410c271809d207e05dc8948e77208210ec02089b7078e0fc204ec4f9207a024482184e3085a0f140bb8e7700820fc44db40918002024467792c9101240fc823904502ee520466f850b0785024627c9044810f1cd481f40618566095c7fa405582de3f32029c6730ccd01160748c31014500460b38f80800f120c240904b102e411a000c0111e2a03dc73b80fb2066001c82380531f9a041c8218669008a0004818404580ce0244312400180223c5407b8e7700ce03ec8198007208e014c7e681d1020e410c2d1848100021a1c341868901c21ec41b08fb52076023c1d387588023001c82380531f9a074408390430b46120433480e1095a1fa43b2820300aa3d340298fcd008a031c0d381ab002101560839043000e411c0298fcd0b46120433480e1008606bc6c080a280a7001c82380cb018e03242fc81051e2a40cc0298f4d00aa1d34030814f1f6a075c0d681110321018602a8721018e032406585f91e2a03fc4258e7680ab031c06480cb0bf23c5407f84731ced014e07f8105008a001c82381b71f6a075c2338001018e032406585f91e2a023407f8e770076041481981072086001c82384810cd2099c16182bf20760d848184045800e0004344854d020e410c0039047090200041b1903b06ce077481880451e2a03dc07d80f91cee40cc7e686e10b460e9c3b2833e808b00041b1903b06ce40c4003904703ba041c821848101c2011481981011cee019c2398e60808b00041b3903106c640ec1648007208e0774083904301c20abc0298e7701fe3f342d180451d59014e0839043000e411c24080e100ce00ec3a04045800e411c08390430cd21772003c0010cd2041c82180e1008a3f340a48007207a021c73b84d900821c4438987170e921c7c3b280a11f6a014c5788d8704063c542cf80fb226a40cc29783a7032640ec08b806080a7001c81e8669020e01140438e7709b21c6c3f587170eca00047e68149208603840298f1501f640cc02a91350b3e03d4102904b074e1d3c81d405580a63c540228fcd01423ed40d48f4d00020474003903d010e027433481071cee136438887c100aa410c2978e2720820f6465c872d27610286003903d0cd2041c02280871cee136438887c100aa000482180c7024e0694847822a80a7001c81e8669020e01140438e7709b21c443e080551f9a000482180c70356014c7da9041024e06942978e26810f015400380451f9a000406380f71e2a021c0d581af1f6a3d3409381a500a2050c0bb93b0810f001c81e8107208603dc78a8101206600040228fcd029219a4578871d0e4e1d243f586712096021c1a083630e9e3e040d98fb4810f040402a80450cd2021c0c54055800e40f40228fcd0cd2041c82181a700aa3ed4050810101ee40cc78a804715e21c9c3f586712096183481d83bf074e0b0c4a18c9b13fa11fc8228451207d028602a8fb5034e001c81e8001008a3f340a48669020e410c0708e7709b2010487087110e2e361c78a87490eca03ec10190330b3e0e9c89a903b0a5e0d040c981171f0101560d38007207a00040228fcd02921a1c34186890cd2041c82180e100aa39dc03384d921c21c5478a80fb013a40cc3d894ad2062410423e87c880ab069c003903d008a3f3433481072086038408080f720663c54578814f0e4a1c9c3ca87eb0ce2412c306903b074e0be2003c001008a3f340a48669020e410c07080071cee040407b805520663c5404690451eee115c81f806d08fe058c08481771e9a06fc021814f01421c74052881d20760b140e1904a821301147e680071cee015407b8f15208a058c22b8101000219a40c5834106c63e047da92490211062e8198fcd20760efc5134163834e06ac0d78fb51e9a13e49a04149839e073481d806186823e02003c04500ee0184003818a80a706bc029412384ca3ed2003c0451f9a01847c081cd00ee019c0008107208603847bb903f08fe058c07d903302921c543e490310476048c049808f20823ed409380068247000403b80451f9a3ddc81f816301f640cc03380611f020734083904308fe03840a487150f9240c409183612075052603b8148824701dc0228fcd1eee40fc0b180fb2066041c821847f00ce1074388814880c3) (q (ReplayFast.packedGroup 6 0x26c8229043011a004481f84990c2e059c7c08005207a39dc4db871501b2410c73b80ef00ce0004029903b03b22e74003875f1cc240c2029c2e500a50046822801108fe41140548005207a023473b89b70e221cf438a80ef00ce00043eb90470b6602f40678fb5057a023c0e991da815300247a6810f002102360be904480af4114002805702fa026c0554057811a41140048f4d02ce3e040878159208e076c054829d057a02fc81f83f70a16471c0718056817f37b482240a9a08a059c7c08159208e076c0048f4d021e01a40468005207a012c0009043008603a40d380bf090240fc24c9129111610ac22882bd233602a205fc42d08fe028e3eb850b008f1d1c3e892ec800b41140048f4d008e3c54084903f0146410c02180e9035e06b47e68fb502fa39dc1fe80050e22059c7c084df02b2411a051d0450212124422980be808f0004996404580123d340f181e902463f32021d045008e410c07480091e9a010c022903f08a244a4820847d01461c7439387c10fd612c408e817d1eee3f342d19046823b167c22891292082410c81e8e270a5e047482385a302fa3f3208ed2e3093e054c2ca4045a08600247a6804308fe047481e842d00890476023800108ae25d2084c449225102fe01d82dd1f9902ae0048f4d1f6a06b473b8111207a438482190451bda520430f87110e261d2438f819100123d340d6800103ae0754823903b09361e2433980be813b3e040048735030e40fc0ff8c9880c300247a68c21139a1cfa027cc211f0100ee81f84910002013c01d8e7708b207fc261904700c21e4478a403b809e40fc0048f4d01d6027438887170f8e1d9401d81a7035e3c9c78a403b800202ac81e90490846412c3318635021240cc41f80a1007502ae248800107a6114c13184c3208e167c475409d81d600247a6803d207e195c03d404f83ee00247a68fb5022206a40e5804f1cee00f4075809d0ec61d8438a874b00f6064c07d9480813b07dc0278e7701d600247a6803d1f6a072c0d484910002080c2cf84c3085601ec38a811c809f3ed4248800900021164261809d1e2a013c0e080aa823b00247a6874d254d042616c82e52066028481d40fb8a5e11c2050c0f1250901862cf80a100c23f32050c08d091601b40048f4d0002074407281af236a080c15e8763107e47240f48f810a16271a04ec0091e9a167c82285b71f9a14f43b0874b254d024608787d68103142c02fc655208900fe000803f1b8200fc1e8859f208600247a68e77007a03bc02f913308f6412421f930e80bf1124822405580123d340f881e703da3e047e68fb50352097a01fd045207a167c82180550b66411c240803f00af05f473b4055a08a40f42cf90431f9a015473b80412082149c894405588a244a432a9043208211f4079859f00123d340e686151e2a39540d384ab04bd01064db92430a6500ee0f5903a80134114020809d001248e481e4009801205dc73b80811e2a00ec071859f00be410c2db85b11f9a411c0e880912082121c1e380a11f6a015c19f805501f61f7202ad04100aa11a4297822303d640ec1d386652065015e0718056814306ac113409180820274894405f813a01040bb8e77012211f4050404182ee39dc81f804120860ff423f8091207a03bc02a80090b3e00049a78f15261a187a020c09d00aa010481e84f900bd010600485b71f9a16c482381771cee03ac81f8431008201ec2448710813b149c00440918012167c01f405580aa3c54040c0012611015600481a700aa40f408e8e7701223f340849043013a0202084c055207a411427c845307f102fe8188465206502762df85bd1eee0ff2048c11d034e002402380618b6e4112023ce772086412401d843f008d015603080e301ca015473b4061801241140848f8102ee069c2cf8e7721c2410c2db8fcd04be015e07d8762808f187c07192d6801300247e6817320890026824800900ae3c5404881a7017e40f404e842b008e40fc1e2904502ee39dc30f88610e221f1c9ea904b0cc6018481940479e2a039402381a70856113c9838e7680af015c004409180024bec0488e77023b05dc8224091813a02fc81e8091023e3ccc08e411f80ee00243328466812301dc048811f1e0a273a08fc0bf207a02740488f05023b41242158f151fea176c094863082130584822405780ae4902083c495004601a400080eb039a48c43888749103a0af406f81ed27e63ed2054ce7700fe187c23389cf01523c5205fc009013a114c822400980124112052c4a301bd0206079861f0e261c7c9fc405d9cee000e43c81d101e61f9c3f480030e2a1d9430f808110d20cfc78a82ed1fea02a4819403f936e1c6c3f5887c8013410c04e842b02e605dc0b08fcd1cee3e0401f903f089240f482489b70e221f04052904700ba00247da40a5936e1c6c3f585a3090221f202ec49f017a07b47179040801326dc38987c30e221cf40118041207e073403380f30002381c704808f022e0d248de86a9014a002440e9047090611f482590410b5e047c1ec903b064602fc37b8221006e01747128ff4817f0f241e59256814b26dc388873d237a1c6c3f5804100020af405f80a52076174c2d19047093e1622052c00106ea1db40d381ab25f63c5201fc1731f9a05847c081cd02ee39dc033904301e60274215847f04c2142c82390490046) (ReplayFast.packedGroup 6 0x40fc008903d008239dc2289044803310ac00c903d002300448224019800641041e68007000a410c2d180f3090e01042568e770fce01548ec81b8802310ac00280431e2a001c82185a301e60744000845701ea1d8c00c8202800b001c0e88003208200247a68005207a012c0229045002210ac22c844d1cee40fc075807b0e2a1702008d045008a001c0e88003208200247a6804f008e3c540728e590c2a1c8438e8565239202cc6108010808f41140228005000e0744001904100123d3402c903f00a6170402d91c9008e520202dc04500123d34002903d0096001c0e880032082014c2e091d90e2a0172027c0032082001481e83c700123d34003848700b63c5402c903f135e013a02ec07b0486015473b405b878e396431d846880b34b4c0109240809f01140019041000e121c0e8809300da014c395404782d6020402740458002011c0228e7700b20154458903e80ab02040034045816e00247a68005207a012c0019041000e121c022842b00f61c4402d8055207d0116002903d0c56001403b82bd001240f400381f70002017481f849325a600bc06f8045030501760048f4d009602dc03d871100064104243840500ab533426f8f8100aa40cc331840120910116001904103d20e240224047816e001481e80471cee01743158cde80bb00247a68005207a012c0019041000e121c215807b0e221f1c976903f00b71134822405988b24112023c04700bd015e0b5904480ab000416182bf058a40ec818904b01324aa2023c005207a00247a680071842011c73b80611e2a1e0c0048f4d021e000c82084870856113c051903e808f44bc38b80b7000a03e481e4005800a115473b9049086e021a002c047208a01547da809700ae07a400280032082001c24381d100123d340008067007a03ac03d87110e2e1f1c3e080b30eca0af410180df092e124c825903f079a090c38585650c8611b202bc00700123d347c080571cee00f4075807b0e22137c0434057a08a114c0fb809d19bd01568228007000641040048f4d022214dc13281e11cee1d348e4816b1f021f5c043404780123d340d381af0c263c5200cc1a7269d001e8229047000e00640238057008601541fe4057a08e006400081fa80ab1e0c78a4047a08e006400081fb00123d3482380551cee00f4075807b0e221c540238007207e010c78a805b00b23e040e6805680b3411c02380431e2a016c04a801919be001c81f8003208212141e680091e9a015473b803d01d601ec38887c708261a9438a806d012600047038e0900ae072c0a481cf1f6a40ec09093d30b5e0d1c82583d50be200dc11086f302260454925873a80af02540019041090a01b4049881d017250648194055808e00640008974808700247a681af0085014e07280eb009a3c52023c001008e125400c80530985011e0019041003240f402980470fca410c07984a880a740f40019041000e40fc24280091e9a167c2d8904301e601042568e770fca1fa438f87651cb23c5472a81a702d6097c7c0404780064104000803b1012410a01dc7db1c4e14bc03a859280330064293803a803310ac0019041000e40fc1e6848500da00247a6800108a6115c8218e77209203cc01e807b004603d4388874d0f8e104c20085af2076073c7309031003207b41fd403b80064104003903f090a01b404980091e9a000481e803b092a116473b904901d65334918802308021c4431a881d057a037c0f681f11f6a3e040d481068077001c81e80032082410c079842b207e412401d8fb503da14643f387e523b21f6c0f78e27080214bcb40403b8006410482180f300123d347038e090a3206a40e5811101e6012c1e6806d01261f9c3f287e923b21ce43e286f90e961d9412181ef02720fcc18385c90326133435282030b4a4422003c003208200047bb903d000e410c079803b0856114473b89b7007f1c6c3f584a880770004003803f25c651bc24f913307b600247bb85010a59001e24f85b1249d000e0048f4d208a001c7e680031e2a06bc0218ded00063c540038fcd00123d340d7804300764112008c0671f0200160b58e768007001c7e68005207a004482180f30006126424d903f208e014c21681d10b46080c0d38e5500b9000e00180112086001c7e6904500123d340238055207e44ec89494ad0a5e11447da82651ced015602a893f1ced01560089043000a40f400180071f9a00247a689b70e221d2402a859f017a0fea02ac0112086001481e89b70e2e1d9423f806d0006001c7e680f3013600247a6800100aa037c15e80571bb63ed202bc08f039606a430c4003800e3f34008904301e6001481e904703a2168c0298203034e395473b843b0005014e002903d208a1d8c38a89b71cee014c2fe903e80a7001481e87630e2a26dc73b91d9208e02041ff4047800a40f4215842d225240fa008c0071f9a41146f6803a800f00247a68005207a012c82280571e2a001c248858305ba40fc215845900da39dc8248011057a197c82593530802108c2468983299a02d473b91d90fa2476c38d80ed00fe40cc02c89ca80234114003849105ba10ac2c1903f000a40f404d80091e9a0004067829d251a411c1fb8fb51f02142c08880470fad001e002903d208a026c0009043011a39dc4db87110e9202a4008903f09320f6400380df111607243e58fb4800f))) (q (ReplayFast.packedGroup 6 0x35c36b806f0286186c0718bcf166a095c03181471531038e36b806f0286186c07480d700c6038c41587a302922b045aa945d2bd630da0a4c0630dae01bc0a1861b01d2095c803842b05d640842058afd05de2e220a1c0e91826050c06b8cc7172e094412b8b09028f0bbc80341438dae01bca8180e98d561b1407494950ca636bc33340e981fe03a2087c25128b656fa07fc147292903a61ce86d700de540c031825703ca035c21582eb1f96401c8109015074e331c2058cbe81cb409c0c084351ce1038ea268dcd17323d5458540e18d56525432981508123130c4048eae80eb146c66c406f9a8e01bc03a968f1a8901be0aa80291a7e2f9c0098258809b102c3528b0f1af2189c02694f2807300e40bb90aa807300e404180ff1fbe040483a80e10f063c94a048f5d0122230c63587210e461ce43b2806f210e038c7c88187021e073499f825f028604ec190859f074a138c10494710a59038e0b590aa812341d479282b328f64894808403991e61e0c79280890a7201448088f5d007242b4071909b091602443908763215605ac0be8f91100a3f7c461810f0a1603941f38201238e41d41d282bd0601038e8558039215a02240288f5d12ea424401087831e4a05f446191332252443c07190a1214e14347e040398f06022402880391eba03a44614039811200840a480392266426a01cc039214e07fc8554149893e125484d8039214d03a60be90aa81234724855816b01223e4201cc8f312ea42441e2806d011201447ae8539202200e43c18f2515e210b43908acd0f8a42ac1f9816b0ee6091408786f881c723cc23d90911e4a1264250849f0926428485790ad214e0f1c0748af10e3a1ebc3e0846b1d860d9484381dd249a038c19086330001050e3c181771e4a50247148f5c819f3a1c76385f71db1010e02183bd2c5202d433086ee816b163c2c885a681470eec55140438d661aac02186b102e205fc9d0820f076e05ec12b81551aba180c0678aeb014601141348ff880871ac435980b500021aac0a18155008635720a1c6b10d661aac0aa8d5d19222adc5e4861d02730934097c2572021048e6eb8b1104d2320a090c6b318b1047e24a85cc823b1874ac241138a523362088c2a1279504265228caf03fa353a052c1e70149041e26b926a81f3127c89340f58d4a1aa455940ef8c1e5702076c3ed010d03ae30e82c081c701ac3a140cfa1e63cbc16a40a9849a02a205fceab23260fa205ec4fb0c4d02e66d98c951b2229bc263855f2a5502de53781351b21015e02b8a64816b105c7a883b8809b01343fa40b3978604d450e40ab8d1e0fba054c2491719028e225841905260a347a240a1860a5aec1bc94ed050e14ea04ec6d5050a1e8c525409b860a48b4a2b40938b860c52047c5c30992093430e945a811b093412b9020810f04d4040c24d063e066c09787a080ff208c1268b4680fb1b4424e407babf21562037c1cf01410126024862680cf06042f740618abe173a02fc6a9029501761ae8529046d016e1bb8e6480b30e64187914d2662545202bc1351a45014e12682ef04ee0a7a026c3ed0465003e2cc8053001e2ed4a25804c80ab0d2c03a400f80a60154a258659001d014e2c3805303bd01562c386ed00a71a04468404f832e199a026c4c11031011e5f78641186501163088bc8808709a45754005800a2b22020d07920be3e6c7f590b71cb63b1a01fc891151a29cc1288ab0807b1ffc5908baf049230aa01dc9d70057100c0fe84a48033180c80840118d4215bc26386cd0d2255d4037833b10aa13ac38781cf01e6200424182d11992144a004c69300f9001e0d887ec800b2c9c3678b17002e11044f74003800e0e0c15c4001a08a001421580071cee00040019041089a11248218011207900160049043000200147e68583208900260019041001240f40038e77087626dc02087110e26167c3e0803b00ea389c42790468013411400083d1226655548c980051f9a059c000849f208e001c73b8735208603bc825847b00123d3401e80032082024c7c081db003240cc1628467084100668258001093e411c0038e7701de179c03380051f9a000c8208093003209c481d4019876a5254af884f6800300147e6800102ce4112000c001000f00140468fcc80033e0481f8003208200247a68e77007a000432d80070485000673b8f81207e142c82390450cae00247a6803d0006410481f84850002410c0778c8a802326dc077803e800300147e685b303ce40fc001904100024484994852f2092193c01187dd10324764200870a800f1f343e8912f0e360d444e34005800a010c78a8011000e019c0264007800e001482185a301e6000c820848703a2024c2bd800500863c5400c903d0022001c82185a301e6000c820848703a201147c0804f00a600ac82582c5008e40ca029c005207e014c02b83fc80a7000c82083cd0e2a4764002904301e600247a681b900aa230473b404f800a001c82185a301e6000c82087e7223901160229033003240f400280431e2a001c82185a301e6000c820848703a2011e25887e90eca080c0d3908a808b00247a6810f003240f40088007000a410c2d180f30006410424381d10126178482584b10fce47243eb802b207d0066008800500863c5400390430b46000c82080410099004600380052086168c00190410032) (q (ReplayFast.packedGroup 6 0x194c170833512e20d3c282849f046905de2928cd882870e3c1b640d78c7227c403084c71605022e06b8d5880431494038802125ba022a03dc25100f504962aa9653007d035eb10807080c7539c009405d891e05ba02dc0f101ad009628e820b128d004e00980631949004e009802500ba016a037c2cb00e1016e0a18627002601bc0388d3d1a4234fc02d83ed1a8e34bc1ae82fb0249050e00996b300490496a378d4080df004cb3c81250286018c5e78063186e10ac03786cd00260094295917125562b043408cc72d6e084c0cc4125824a004a0a1c063002659e4662406397ce004c69f805b1a8e050c0a38143002634fc02d8d47004a069c031804d08ee45fcb5d820701e216840e8848f058a01a40b741478d9a1a4c0dc4143802657ac627404d860a0de43844013804a004c6a38d45005315d40d140139a8a01340148d4516d6060c0a3817710ba208c00981432899060e6a286d70306009400b888305cd051e6e3815d0049050e1258ae081db0de43cc879b21fe1eec5b49088804b050c09480ed1b922c1c62f852918f24aac6e28269004a351c03786ab0836162c21584271b36102c82d4025828604a40768dc918be31e429492ab1b8a1a9c583826918220c143498a5b004a0de407b82a503620c92076cbe70286009409480ed161a317c294805b155a4aac6a381c516120e7c0a340ed8252067c530824d0286070c076807100de1b3436b8dd10aa612742e28d7704f20a12076c19f025226cc0a1862901da02ec28a8553052903b6314812914c20b4c0768d768387067c347812918fe13248a88129037658743f641bb8252154a0cfc68f004a050c62f852900b64aac6a386cd037631ec52e819f029106ee02d8d470d9a050c62f808f0c3a09cc14a41b784d203da0cdc3ed00e1050e0a1819b1822016c0db8bbf1a8e00945f48a0d07be300a0dbc1430336304402d8d4718762fa4357886f2ce245c45fb8c1318060d54038419b9a7e050caf5814300b6351c3668693004a06ec3cf87990f461e6c41390ff0f4a1eec36a82250c4e07d41829089228a138c291819b04d206dc9558dbc8377313c0a1805b1a8e009426489e7160a171c1bf41b9828e05220dbc05b1a8e1b3434984412a6e55ac2918aad2556047463d4025804a32920a1c1291a890096012804d82aa3512012c3590252351466c85292cf201c466d835d004a050c6018bf70c4e51bc6088c1300b60fb417d804c828700940a181b71b3631e40988a5a836f336c6b8414399b6189c1ae967900e2050c02d8d470d9a51bc6b9861b01262dea0a1c02500b6351c66d862706ba59e403883ed028608a413d824d060a2ab20a1ca5505f651bc52e402599b6189c5f48a5918ee348c0128d9881c71edc40880e3028601ac19441b381e206be0e880d6816702cc63041ad8ace2ada082c105043d017e1bc8305098e0c6c3d0879b0fee1eec27683ab0abe0de43d387bb10fe451402f83a9211254e416780f10afa05ba0a4c8410daa21fc0a441478d1e1b543d1884110fe1e9c34f85c318ba54e4a2b8379120242241eb8621022a192c3248507028d06ae08e824d279101c65ea8ce504aa06bc64d81ab16ba094467480710366190467392ab02ba28c40d683b1101633744378c3c836733a45ae825108ee30f41878acd05de06cc33795c306e60da415085692a3906ce1778d5106320dcc3cf878b06d106be0d78acd0366339c30e8ce4836758440d541af835633942b5825706ba40420d6c1ab0662146c45441ab99d606b40698ce5082a05dc42e882303562fbca48860b110604a20d5cceb035633920d6cceb082a05dc42e868d00e2210400b88a8835725b456641a3802e10540bb885d0356004c411800f03461a34b3d884083472d442a789f9034651320d5c013001e1a340d588410da234820d5cb5105ce09dc5b341a9830200e20d1c2e70aae50fa090c41518b1029605286b30829029605286ab17e1029605286ab1aad029605286ab15d61aac358808f1ab90296355812080870e3c4d19629043219b41c780430432083c10e89a3014a1a0c426913d072649f2052c38f2c52581c37582b70149064e368875c8033095c00c40cf872e033a06ac19301a905e60d18178816f02dc616419b947a08bc5234149aa7242242478379060a1efc3d1870d07520eacadf914501e207440a440b9a8ba4f3490940b7816e02e20c9c4f105450646128827483170c146a840c18eca030209bc2690d4a0c14adf879f0f3220cc3d281368313060436241878d1a1fb454a86cf25420a5c3bd418382ee2174009868d10822a542d6417780261b020b9c8f325990046479801082df23cc8da416391e656f2006c8f300190566479920082a723cc19e414f91e646da0a5c8f32cd105264798580828f23cc203414391e652ba074c8f3238d039647986fc81c723cc39940c191e6030206bc8f32339005627b801480b71b5c037842b01c6095c046806300b5023635587ad28de0b5c0708971066a5a54b36827c80b70234584808d14fe038c36b806f2a06016c17485c3021e4f0c556882b0f1a0ad415094da811b038c36b80d7168601bca81805b01d251c426a86ab0d8a039404640e98dae01bc21582ea80b7038c17480d70dae01bc21589191826135430d93c310561de459d8b31153243bc5df81f31cd20d6c175805a81c7) (ReplayFast.packedGroup 6 0x22429c878302f6007c00e804f00160124028802a801701c4311800b00a301c431180052d06136a005c6c50d0213fc1f580710d2a1a0c002802b27e2071cac38365088e002c2088051064a00f40cf808b167e2ebc1f08a0080a35a0c651404f820657ac01c802300061b2c0ba84550d8a1a0427f83eb0112007c0bd87830d2a1a0c0218005009e08b402881c700e6014c1928abc80a308b400281c700a6014455e405395f62ae406b8aa480a30de4553404f8206022400e801f09862024248854b002e111a024c00509ee130a001c385020611640c080890bb2000a01cd2ab030251ba011cae7070a010caf584550206001401184bb127e01c404485390a52007c028850316e200e4015804919a232341bc8de6809301c431488530496407201cc6c50d064fc4ac383651691008e69a80230c4e148c03386ca8047010caf58455094e001401c807108b245c47ce868102ea13fc1f580231abe1b3436a87a306762fa45d095c1190900e61c280432bd6115408184a700ee001421580890a72007c02882810072060425f83eb004618a4024833b007a40aa024cbe91742014c6664023800a33446468de706f2008a01cc42b00720004409828b085e402a021ccd9030205f433283c0805f015c5f4402da0b617b486d402b8a2242c2013d12f01c9008e6468ba919a2062c612401b88b613840384019817e01c2002c0a5004e008c0028689009201f400d80170086006401586c50d8e5a3c016802e8087010c4894019809e1b1c00c80358432088c014402b84ae055c109835f04021b3c4e7802a805b5a54b4783f8800b006c016818d109a008c013813f111e01f400b96352b0e0aac1b4809106e60e1c06f8005020201641af820d2d2a5a3c02a4005ac6a223c016801b0556009c03e80172b0e02441c380df031a0da41b9884d004604fc333808d041a020c00b800529061672016c02d003e00d437496070dda0dcc1ce808d1031016612b86c7139e0162046c01b00fa095c0118027111e0a0c00b86610162001402786c711d20162027c18906bd001612b810b01ce02ac00286c502fe1b1a01ac023111e00b403e801b002e00d41ce838f0dce199c0828b3b1cd2013a02ccc65000900d603e80170dd600d400f836908ba1e3a027c0350062009c106815b0b3a52a44c6968f2ac9008e03e80170d660e64abe94bd03f2016200dc02700fa006c01186b303e60e64187957d06e2005c0fc80910a8a17d2011c01b004e008c44782828047006c01390f30d060b5200dc01b0cbe008a015c1ad0331008e1ce80c701b20334377811f0e05006e00d80a5111d006e00d8023071e010ca7185970b4d008e011801b032e023426a802b04ae039c574402b80fa005c01386cf0056290403e801700e2095c07389eb0666275c30d9562805701f400b802705d6095c07380ab066600acb4a8071045a0fe40278e668123069487c81270bad00ae01584a5079e100a046c07d002e006c0cb8071004e08640ab82010052186c1099562804701f400b801b032e040c06f80910b2e055c1b9838f0d9e3194113401b80fa025c04c80950186008c12d8143002e006c10f880d02ae07ec0f781e903ea07c436783050aba458c0fe889b1e1d006e04c8097028641cc00d802d04ba166a027c04f086e10c480e404fa02e10f48104049847204fa017c2eb03021672013c7ad071e00bc3298667004e00b400d825d004603440618095013200bc358807d0986002c8b881ca804f00bc35880ff0ca6009c447804e804f009c038946f042600a412b90110c520712013c02f0f5a1ac4a4a86530cce009c070835f066a0542013c0272d1e0d7a017c6b1005e45c43d6838f011900bea4a802f009202d4070808d98ca1eb41b9807d02ae1b3c00b8226809300bc17487ad06e603fc03e80130da201242d380e101750126a4a87ad005e0ba41b986b10ca601f424f81510a0a08e4024808d00261b4405dc20318ca08a2024c6b10f5a0e443e783a0805f00bc03e8049004602340ab80290412558a017c0d1005e44cc2828ba680fb003c009863900fa078426681e503c607fc01481570b8a1b4425e80bb024101f631c802903c60794128807d03b218e4117c15d005101f631c800f03ce078c03e80128457078c12881e4845344340ef42278402077c08483d6844b0864111c61d0389088609a81d8805300a46ab41ad805206b200cc029003101160148044814700a4051410980520422023c029008d00160148004843300a46ae42138052180a107c029054d082e01487e0841300a444642058052596a101c0292b35080601495e083ff00a44c541fb805224920fac029127507c601488b683df00a44df41e9805225520f3c0291a5507960148b7483c700a45f841e1805234e20efc029195d077601489ee83b300a452241d7805227fa0eac0291791074e0148ba4839f00a45ad41cb8052240a0e4c0291ac907160148aea838700a45c741b980522c020ccc0291545061e30d807082af00a46b0415589ae004a02ec0f1058a0172094c6330502105c15440d38aee04d44eb402981a604a4901885f0052055c0cc8155030e32a45b782bb17d504a60cc8d59005300a4094415783322b92039c157058e01cc56e41a7a73a004a0d1c54b0025067ea428b8683330574094418380262d3c31b40e18d5651bc07087ad292a)))) (q (q (ReplayFast.packedGroup 6 0x348a042c009022659e4029807300aa012c0428359012e04bc02c80951a6a29ac6c281311bad025e00480550226012c1248403015215dc04b94c706b22d2a04bc0550096034a042c0092cf2015402b81388103066c0404021804201cc02a804b015d01ee8a194fb033627aa03bc69f0d4234d203ac19b09dd01ce0048113002d015600496791526012c5f1800906ba51bc00280750096044c5f4862700e62f9400481130096189c8a187f5104e015459740758096182c5f54073980e309461582b10ade028a02ac05728e5014ea37800880a320fc053404b99b60022023c05100a63b02014c02900e601540428eb4805300a475e80891d8d00e686b80831d9d00c60048099012900a603b807b218d009e351830506f2013414582a480470a0c14080d90062056a00ed2ab001100564f58ac516222ac4590943b1539003e3658009845e079400e80290d1e003c00a81e10af2002426681930d9a21b43fd86a10046145c08b880314d200e41be837903c601a434786d50f460944ada809d0632012c1e38307004e053200ec01d02aa01d46c781e5002a00a4366800f008e0072045c52109f501d604b8005005208bc007808a804708bc01140098012077a011c1e5002a1b340148023045602d2011c015001200140078029003a008c0fb81091196014c04540238d9a00a434780090daa1efc01181de807300140e480390012077c366800f00521a3c10a81b90d9a003c014868f003a5564023c1550a6a078a01cc6cd0012003c014868f003a073c0e181d707ae1a8422081f70e1e074c2b182cc801300140f280090042055c10981e30052171400e9595071a0f9401c80748013005c0078047040a0022023c13d008d002600481e2814f05540d140478052086411180a70426001410c80290b86177c41587a3104220b402395bf0241011e0cc804706260752053c005043200a40ab8225014e19040e440a78052084c0888570801307940048120803b08bc0f18213001e029c00e8554808b01141ee807b21323eec29b9092814f08840f3403f860a1a8c152403b894a100c01e803f007608f2052c0ab10da049487f8aa5151e54e454640a3809e249a022c0a5213d009608d8768804301140bb802503ce01140108177026a078a010c021008a05dc0ec4045804a008408980a30052084c12b805707f2083c2f2900910560d5c3d180452b7e078a051c0a303b900860969449017600848fa80a709820bd2053c12d1716085c05d8021078247d4a2480ad014e16bc8ad40ad825a2e2c10b81c1017602b406581ed000a09ba010c2fd042e07042d5915905fe2e2c49f932d015a057401080288177085c2de8665042e16f425c84c128920e2c8fa4025825a00145e0813317fe009408340b19daa110c72640a5a14a14dc7de4035814a0a6401a40a587ca07140148005014a02c410280b5801e078c04ec68f013902c6014824d03c5029604b84bb002d025e014807580ae071201ac03500ea025c0528453016202d405d80bd0ade02fc1ef840d13c218740508a12817f3364655861d19b22af205ecae30c3a352a05dc0b1000a2bb430e8d5e816b02c469a861d15bd02c6052845323121a5466c84f5012e01d4253840d016a02c46518d351b462bfc6038a5706f209a41828548816b00145908cd71856377453681fd01722eba058c3210162332c5f4812301ee04b427e40b1ab6e32a41bc8184814b025c03a8099800a02640528187162634d4592856f19b62b1c1bf840d13d902960028b111642029466d8ac4814b2bfc2b7837f081a27aa04cc00500b2015c69a8de71bae15bc66d8cd12cce2ea204bc86f012e314c30e8aa6812f21bc62a408d82aa13f203ac4bb018a0ab403a88b3075e1abc0b882cd011a025604a818700b22ac204acab300ae3232046c5630c7202340c3805915c902360468cd1184a379c048c0a11635023602b8ae68117078c0f281c90d9a0642038c44500e102262168070810b10cc0384083886201c203dc43500e101de21d807080e710fc0384067886e01c202cc62300e1015e314807080ab10e40384053885e01c2028c43d00e1013e20580708027067400940498d2653aa021c6a722c100e6002821a806f01a40b940118ab60042015c1351be5002600481c48047484c0e2401d8d9a005600281c8801f0804105800f03764d2426b801d062200540a0401d83c60484182801d0376082c100851d290a04b418d879921fe008c07681de8047147410e8bc10ac621241b984b50779003e01482010376003c10584d70432008c10d88c507ca04b40f2807b03c5008e10c802900e2186c10082190052170c0dd820b03ca078c12885df10561e8c28e8f6a803b08040dd800f0391005626e9576801700fc8154003808600e41c295eb000a008c00186c50d961a0c00584bb096e00740b482db002a0354016802b130a2372016cca316060de45554015800a005446e8adf005700ac01685eb0bfd00ae44490dc803b1b143408455097602f425b81030d9605d401c83852bd602140b482570d060014b1a898505b6237401581650c3a0072015c67f0d0204ac015823f006e0eb41f1402b8342153200ec8dd0d0200142e1802b075a0c5c00e402b8cfe00141d683e30b86237411f803702f20076a2985510305002e08195eb0072008c00186cb02ea1154021838500e2) (q (ReplayFast.packedGroup 6 0x65439b813b05e2027c0da400d80ce1a7c325864900d201bc8a895bf049e01ac2f9826b00da240436683050d26211c08c945705e6003445f81db0a0e03a2006c1cd02a60032037c69f0c961924033806b0be609ac036890106f21a4c36687bd11020eac1d4908905e61fb40e883050d26168403794570f321c14283853102b101be0d8816e80db0de418286930d9a1e9c38687a90f36214444387bd2b7e515c08a908907560ea412781d105e6052c0a78841101e133c26985a10afd01a61bc83051aa21a4c366809b228a00fc29d87a70f5207443de83a905e621040d885a111b605ba033c6411755016e1d5805b0751018e45f805b29d9013e18280b906f21924325869f009e018c30e85ed0656234c02e40638c9202e434f8379009e192c029826915bd016e0e6805a80bb1c343d488870f7a1e741d581b30751014e2e1830506f21a7c01f832b0a7607443d387ab0f521e6c41987bd099217ec1d4806d00b5013e2e183052b82043c3cc85ed2b1100a6014807b09f900060b68000808b057c000403b82ea0002019c17b000100be0c08000805305c4000401588be0052011c5c30046091c12980f1005209441bc83050d461a4c366802f00d60cbc04d87a710a20bdc3ca81470b42139c2988560805f03c40d780228053074418286a30d261b3424785732a7221fc440879b10a21ea4a2b890102a61d8c12f40238b860de418286a30d265aec844853b0672103c45f824704a2094c43f826d039a03c43cd945702a624b2010c109140e008402696bb0b42202a010c04d2d76081c23b917f03a201a402e401f810a03b200ac0290041003e0cd8d588003012c00780c30002014c00f800f004605ac12b89ce80030004017801f001e059c0b08062800300145768053003e003c0118001010a024c313816b017a005401d80a9026a2fa454b80b5028900be0078005010a182400f93d302ce05840b58053005e06fc01980fd291500ce0378429008900be21284270066036c0ad401f803e05cc00b401f801e024c0b9862700a605f400f8015005e001402780ad004e02fc0478a4e809f013c1828067298e01d40bc40679a6a019c02c80811b61019e05c81b71a69013e5f4804f00ee019c0cd84f30fde1fe487f87fb0f7e02540398a0a812b15042b7809701e9019e50880e107be301a027cc2d181a30ac13486a7009e3d941718546805f005431380bb012a00bc5f48bbd1406037c0fe80051be6019a017c081005e0014649402f810205dc0bc8c6f01ba00ae0fe802a802b189c05e800515da0054366819b1829007e0be805302e6189c096801f000200bc05e803b015204d45f48a9701ca0f7c05140a993ca19f44f689eb0d52013c0cd80a9124d00ee5a68a8c805f00040078133005e02ec0598095033606a484893ab139d00be1348d35005e02dc2b7803b01ea0f7c509403b814200ea00fc17305060a040648157003e4ee20bec0c3001d05e664195ed1b4505de52b8a1d298e298a033c0bb15da2f2c64981bd0101011e89492e3034500ee0898135022d00e60138a4e80430084023803880433adc8658067218500560108014805b008401d4009804200b2001c0030011029601080a482e74f1c0044169804213420b2c0210745055e01088a282ab0ebc0044151950200220a6c8bd0011050e45980088283008459d413fa2e2002209ec021276904e60108336826751c4004413192a20022097c02120b104ae3628008824f1abc00441258d5a0022091c51f001104860108cb0823f00846694117804228ba089c02119410446010894e821700846564109804228a2083c021157904160108bcc820700846554101804232a207fc02113b903e60108cca81eb00845e940e580422a3a070c02117a1037e0108bb681bb008461c40d780422b0a06ac021158d034e0108b5681a300845a940cd80422d62065c02119ad031e28d8008818b229c00440c38a56002205fc027149902f601389e28177009c50b40b98042328a05ac021068a2a3a057c19b0c7902b60138a088157008466b85d1199502a62b780a3800a2bb2028c0db0196037424a8050813300240aa84fb07ea4aac07c8617014d024e29180088027063c90b8012810b14a4004407b9c960022039c021194654dc5de407185320022013c0211942347c02580271a4601c41ef8bbb0042348c65081fd0c4e1a4c1bd4071800a0084600804b18d232840138d2303fa2bec0108ca101722e1a013c0090c72009c57d8009009618e40138c69180211bc692808f1b21009e0138be280ab11bc00440279a3e01540398af50042002465080a10ac60c141bc86a10a5216e407685bb094e56fc0fb9487054a009c3de826905121ea43e98d85120214fc285807080e7015456e802100123284264852901d90156625804babd60022010c00906ba021456f8009010a012c08986272cf2014c002805500422bdc57d86cd15ea29ec0c380928043002401080850096044c313967900e601ec004802101321aa4042967900a6001403980550fde1fe43fd87a31b4a27c44f6856f012f013c6d0402180120264042804b0226189c02a8021012d02660048085022602641ac8aae8133002404c80852cf2014c002807300aa012c0518aa915722acc4ed80f50ade013c45294fa81470d64004407b80f6015204cc009010a0d645554097abda) (ReplayFast.packedGroup 6 0xa602a80070226066c000802501aa045c02b8086803f001c080811303360014012862702421b3400f80d0802700145364001800e00b40128013005202f405180050d9a00044f5855f026a012c0524029800e004c0168025000a02fc0178baf13f6034c01580590052012c5a5402b826a23e40698005175e2e340158b9f00be05445a5402f805a0094025802f18a60bbc124800522fe3562017c04b004a092401680050d26032c06e80b90d9a000409b85cb023d004e025802f014600b40128005175e032c01e8c932b7e09a4300879900b2200c3d2813f11c6010c6d886831bba0dcc009402f805a2b94017802d0096314a017c001005a0094182826919760402016c007004a00b40178031023a20840d590ff10720c0c9e88d288063001c0168adc805f00b400380051a5900b60258025005e04d4016815d142900be012802f049a03aa017c02d00962a9a016c025005a023c051402d804a023c000802f0b8600940188033005a131c05c801909ce051a016c0010d9a1a9c182869300c2214401680ff10fe02e447186f501ad00ce2ed8477020d00c62e18033021e00c2019c02d020d00c62638a7c805f00940c3819b01de00bc018800114fa01fc41783128063066c0c385c3000a2bb4126803e805f1a9c012830500de023c36680a2805b00042da831c804b2a4c0128bea8053000413483792a721024440867904fd00960028bf3009600340828025177254e4440883106262fb2012c125027e04940a680070c4e015c5f7860b0c79008e003802714a5007e128809c80330de4a2b80f70f321e6c87f87a50f7654e4844890107520eac000848f058a076c078816301c60e6c326400980ae0202003c071000e007c2b6800702aa031c01484fb001226349a64009800e00640aa803b0286049c022801f1126031c01484fb006a16ec815800921d611d409780788013001c0a1812700fa002200cc01f0cca224a004c00d0079001e0148007012600ec27e40078012006400280170096024c018802d000d002600c8029024604ac09884fd024e1a0c004838101b6005c012813c8013002400c8123005213f4095812709f600d400b802301b2084407d81310c1202c409686830da2059489f866522961b94576800d0149008e091812b0d06049c098813c8013048c01484fb09fa046c0958035003204c43048683002e1da406c81eb217a0dbc01484fb006a1cd427e812b024e0114098801f22964dc433280e700ca01042ff80088033008c05386170032048c23083f52afe118a00cc023014e0064017802923e2024c27d402f80521b6c280402380460144017801981260062017c1230619008e00289850d06008a014c6810047024c095401f812600a2009c01306d5006e126801b08ed003600686a30002007c092801d00aa04fc04983eb0c4e00bc019837900462fbc5f495f3152e2fd402b80ae8067189c05c81130336131c8a187f90fee1e8c0198bef01ca015c41440338d9a0124ae085c5019900be00f8055003a024c31383eb0dae0034000802f01c2044408f80b90226191c322816901f21b5c9df80ab030a3a5c0e680f301824682017c02317d2301c54e856f2cce2ce2011c6cd0291007e00f80011aa5007e0008ae70002040c006800117da006e1bc8001060a132412680a10f3201348bf848f0f4a074416280f1228a038c147876f0c99005654f80d5150a0944ae08147009a5aec2d0801f16250036000800d191a004602a8c83003a024c637801118c100360008c55024a007402a813f0126000e006800315520044555400380062ee2006cbe900062aba005c0c3097616e42df80330619000e31386cd049a015c13a4001809600043208003156a1874647400380022a9c000800301862244003c2572055000e00080030126095c00540038c7e179c003812907f200340118003002a19941484003805e000c00d40238c7e17dc041808920c6000c067400da18e17dc82b4007920e109c0a08666800300043208bee8003003400385ed0bee008c000803700ce13142f380b9008e0f94914882b0f46515c096809309f9011e26684c52a8a140427d8799008a048c87f80471f360c9c2838848806f170c18286930d3e1b3414d885106861e643fe83e528ae04b42748113034e11e405c40018046001c2fb85ed001a170c18286930d3e179c36680370db20c9c00088510ffa145c05c400180ce131405c8069099a011c7cd80450002023201bc023060a1a7c01b87a710fe0cb405c804f0a0e1e72027c00d0b861a4c366872e807f0434adf4037801a008c34f83050d9a1a4c2e188510f36515c096806701721334049808c8047001c134806b006e00342e183050d261924325869f0d9a0de402e890100c6016c3dd88510a0e013a003c037001a0c1434986490c961b340368379228a014c07b803f0f4e1ea430e879b0f7a56fc1d48007004501be0cd81870b86131c1a1406d8c82042a034c0b9099a131c0898123011a026402290db0a123e82033c113098e02e201bc00d060a1a4c36695c104a21e7c3cc9151104e1e9414d8559278613141f285ed030e45143f684e50116044a006c641023e0de403383050d261924325869f0d9a01a403585f304d601b4480806f22a2211cadf9457049e0034a7683a90f761d5428381db0232054c4e380e9006e1d3439f84cb09a6))) (q (ReplayFast.packedGroup 3 0x6c0008c54800f012c00080151565000e012801f0002003c002804b0026000c0038019026a00240154019800200944f68a1f003629ba003c0070729004e003804b004e008c01080ba8007012c007801f00060494012814d00522782001c007004a007c2af813500122bb402a80190005003e00380bf003e00940258013000a00446d2802d0f32003c87f800d2a7100460008c8d0022324a016c3530049004e0258a1d002600864eb80208057001c0008039004a2bb44f68ab3026a0062014c0070336189c0028057010e0ecc538804b0036288200fc01f00020314081401f803e001c080802b027200a2015c15d0201) (q (ReplayFast.packedGroup 2 0x7c001800d027e0494573400d80060094025800d003604fc0928c54801b012c00680030186000400e8c8c801b007c00180c5000234d42b78091004900260028d5e800f375c00d8c848007000c00b8055000a00046af804b004a007c000800d000e2c6c0088305293e11dc1438cba800f012c012801f000e) (ReplayFast.packedGroup 1 0xf8003018a0004001800b001200940028d5f1626012c00340098006031400080090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39843 : (runProg 6 (evenMask 217) (s39843,get4 s39843 0) p39843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h116 h118 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s39843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7510 u116 116),(R u1 Z3 1)⟩,⟨(R Z779 u12 12),(R Z4936 u86 86),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5381 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2652,Z6299,Z2652,Z2652⟩⟩,⟨⟨(R Z166 u12 12),Z3883,(R Z7730 u116 116),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5066 u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z5487,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4239 u86 86) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5163 u84 84) u107 107),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5679 u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4534 u38 38) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1576 u29 29),(R Z5272 u86 86),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨Z2426,Z5772,Z2426,Z2426⟩,⟨Z3524,(R Z7217 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7550 u116 116),(R u65 Z23 65)⟩,⟨Z811,(R Z4962 u117 117),Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z5401 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2675,Z6735,Z2675,Z2675⟩⟩,⟨⟨Z268,(R Z4053 u86 86),(R (R Z7757 u28 28) u116 116),Z268⟩,⟨Z1023,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R (R Z5598 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R Z6842 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4296 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5182 u84 84) u114 114),Z1341,Z1341⟩,⟨(R u76 Z2283 76),(R (R Z5709 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3375,(R Z6996 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z641 93),(R Z4594 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1598,(R Z5293 u86 86),Z1598,Z1598⟩,⟨Z2458,(R Z5795 u107 107),Z2458,Z2458⟩,⟨Z3569,(R (R Z7288 u44 44) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z864,(R (R Z5007 u38 38) u102 102),Z864,Z864⟩,⟨(R Z1839 u44 44),(R Z5445 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2836,Z6766,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4130 u84 84),(R Z7796 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5119 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2076 120),(R (R Z5619 u107 107) u114 114),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6864,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4423,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,(R (R (R Z5211 u38 38) u86 86) u102 102),Z1379,Z1379⟩,⟨Z2320,(R (R Z5727 u38 38) u102 102),Z2320,Z2320⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4670,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5320 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2507,Z5821,Z2507,Z2507⟩,⟨Z3620,(R (R Z7360 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7623 u44 44),(R u65 Z71 65)⟩,⟨Z917,Z5034,Z917,Z917⟩,⟨(R Z1868 u116 116),(R Z5467 u114 114),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u118 Z2908 118) 120),Z6793,(R u120 (R u118 Z2908 118) 120),(R u120 (R u118 Z2908 118) 120)⟩⟩,⟨⟨Z334,(R Z4170 u84 84),Z7831,Z334⟩,⟨(R u71 Z1172 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),(R (R Z5655 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3235 u64 64),Z6887,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4486,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1484 93),(R (R Z5252 u86 86) u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2370 u38 38),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3470,(R Z7150 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5358 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z5848 u117 117),Z2584,Z2584⟩,⟨Z3670,Z7454,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7523 u28 28),(R u1 Z7 1)⟩,⟨Z788,(R Z4942 u90 90),Z788,Z788⟩,⟨Z1771,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1771,Z1771⟩,⟨Z2658,(R Z6411 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z190 u84 84),Z3899,(R Z7741 u28 28),(R Z190 u84 84)⟩,⟨Z973,(R (R Z5071 u84 84) u86 86),Z973,Z973⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4266 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z5167 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,Z5685,Z2204,Z2204⟩,⟨Z3333,(R Z6936 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4546 u38 38) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1580 93),(R (R Z5277 u86 86) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2431,(R Z5777 u114 114),Z2431,Z2431⟩,⟨Z3530,(R Z7225 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R Z7561 u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R (R Z4980 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R Z5406 u90 90) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2682,Z6741,Z2682,Z2682⟩⟩,⟨⟨(R Z294 u86 86),Z4074,(R (R Z7763 u28 28) u44 44),(R Z294 u86 86)⟩,⟨(R u93 Z1060 93),(R Z5092 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2035,(R (R (R Z5602 u38 38) u102 102) u114 114),Z2035,Z2035⟩,⟨(R u57 Z3034 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4318,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5189 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2287 76),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3382,(R Z7014 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4619 u107 107),Z653,Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5298 u86 86) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5801 u107 107),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3575,(R Z7297 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R (R Z7595 u28 28) u116 116),(R u1 Z43 1)⟩,⟨Z875,Z5013,Z875,Z875⟩,⟨Z1846,(R Z5450 u117 117),Z1846,Z1846⟩,⟨Z2842,Z6774,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R Z7808 u44 44),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5125 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6868,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z509,(R Z4434 u107 107),Z509,Z509⟩,⟨Z1387,(R Z5215 u86 86),Z1387,Z1387⟩,⟨Z2339,(R (R (R Z5732 u38 38) u102 102) u114 114),Z2339,Z2339⟩,⟨Z3441,(R Z7091 u44 44),Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z4688 u114 114),Z705,Z705⟩,⟨(R u1 Z1668 1),(R Z5325 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2516 57),(R Z5826 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3644,Z7404,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R Z7630 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z5040,Z926,Z926⟩,⟨(R Z1893 u38 38),Z5472,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2938 57),Z6799,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4186 u84 84),(R (R Z7849 u44 44) u116 116),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),Z1182,Z1182⟩,⟨Z2154,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2154,Z2154⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4496,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R (R Z5259 u38 38) u86 86) u102 102) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2404,(R (R Z5755 u107 107) u114 114),Z2404,Z2404⟩,⟨Z3498,(R Z7156 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1715,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1715,Z1715⟩,⟨Z2616,(R (R Z5858 u114 114) u117 117),Z2616,Z2616⟩,⟨Z3692,Z7471,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R Z7529 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),(R (R Z4946 u90 90) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1787,(R (R Z5391 u90 90) u114 114),Z1787,Z1787⟩,⟨(R Z2662 u116 116),Z6718,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3927,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R (R Z5076 u84 84) u90 90),Z980,Z980⟩,⟨(R u71 Z2007 71),(R Z5497 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4278 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5172 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),(R Z5689 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R Z6955 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z620 u29 29),(R Z4554 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1586,(R (R Z5284 u86 86) u107 107),Z1586,Z1586⟩,⟨Z2443,Z5782,Z2443,Z2443⟩,⟨Z3546,(R (R Z7255 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7568 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z4991 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5414 u90 90) u117 117),Z1822,Z1822⟩,⟨(R Z2692 u56 56),(R Z6746 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4102,(R Z7772 u44 44),(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,(R (R Z5096 u84 84) u114 114),Z1082,Z1082⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5607 u38 38) u102 102),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3055 121),Z6853,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z447,(R Z4334 u107 107),Z447,Z447⟩,⟨(R Z1366 u28 28),(R (R Z5198 u86 86) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2296,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2296,Z2296⟩,⟨Z3388,(R Z7031 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z665,Z4642,Z665,Z665⟩,⟨Z1637,(R (R Z5308 u86 86) u117 117),Z1637,Z1637⟩,⟨Z2485,(R (R Z5806 u107 107) u114 114),Z2485,Z2485⟩,⟨Z3609,(R Z7310 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7602,(R u65 Z63 65)⟩,⟨Z882,Z5019,Z882,Z882⟩,⟨Z1853,(R (R Z5457 u38 38) u102 102),Z1853,Z1853⟩,⟨(R Z2850 u56 56),Z6780,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R Z7814 u44 44),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5131 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z5638 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6878 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4450,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R Z5221 u86 86),Z1391,Z1391⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5737 u38 38) u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,(R Z7103 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),Z4706,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R (R Z5346 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),(R Z5833 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z5053 u117 117),Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z5476 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2942 57),(R Z6804 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4191 u86 86) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1194,(R Z5149 u84 84),Z1194,Z1194⟩,⟨Z2161,(R Z5666 u114 114),Z2161,Z2161⟩,⟨(R Z3263 u125 125),Z6895,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4514 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5263 u38 38) u86 86) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2408,(R Z5762 u114 114),Z2408,Z2408⟩,⟨Z3505,(R (R Z7168 u44 44) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R Z4920 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),(R (R (R Z5371 u38 38) u90 90) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2625,Z5963,Z2625,Z2625⟩,⟨Z3708,(R Z7486 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z7542 u44 44),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),Z4958,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,(R Z5396 u90 90),Z1791,Z1791⟩,⟨Z2668,(R Z6727 u44 44),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3967,(R Z7751 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R (R Z5080 u84 84) u90 90),Z989,Z989⟩,⟨(R u71 Z2016 71),(R Z5505 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6835 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4284 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5177 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2279,(R Z5697 u114 114),Z2279,Z2279⟩,⟨Z3357,(R Z6978 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z631 93),Z4570,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),(R (R Z5288 u86 86) u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2451,(R Z5789 u107 107),Z2451,Z2451⟩,⟨Z3563,Z7275,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3801,(R Z7586 u116 116),Z35⟩,⟨(R u65 Z853 65),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R Z5437 u114 114),Z1830,Z1830⟩,⟨(R Z2741 u54 54),Z6757,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z4118,Z7781,(R u7 Z306 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5101 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2064 120),(R Z5613 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3071,(R Z6859 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),Z4362,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1374,(R (R (R Z5202 u86 86) u90 90) u114 114),Z1374,Z1374⟩,⟨Z2313,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2313,Z2313⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩,⟨⟨Z680,Z4654,Z680,Z680⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5316 u38 38) u90 90) u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5816 u107 107),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3614,(R Z7354 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7613,(R u65 Z67 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5029,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1862,(R (R Z5462 u38 38) u102 102),Z1862,Z1862⟩,⟨(R u120 Z2859 120),Z6788,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4162 u84 84),(R Z7827 u44 44),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5136 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5643 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z6883 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z531,(R (R Z4470 u38 38) u102 102),Z531,Z531⟩,⟨Z1427,(R (R Z5243 u86 86) u117 117),Z1427,Z1427⟩,⟨(R u62 Z2358 62),(R (R (R Z5742 u38 38) u102 102) u114 114),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7132 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4905 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,(R (R Z5839 u114 114) u117 117),Z2570,Z2570⟩,⟨Z3661,Z7427,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3879,(R Z7716 u116 116),(R Z162 u12 12)⟩,⟨Z958,(R (R (R (R Z5062 u38 38) u84 84) u86 86) u102 102),Z958,Z958⟩,⟨(R Z1923 u117 117),(R Z5482 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),Z6809,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4229 u86 86) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R Z5155 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,(R Z5672 u107 107),Z2177,Z2177⟩,⟨Z3321,(R Z6899 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4528 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1560,(R (R Z5268 u86 86) u107 107),Z1560,Z1560⟩,⟨Z2413,Z5767,Z2413,Z2413⟩,⟨Z3515,(R Z7198 u44 44),Z3515,Z3515⟩⟩,⟨⟨Z762,(R Z4927 u86 86),Z762,Z762⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5375 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2635,Z6075,Z2635,Z2635⟩,⟨Z3715,(R Z7497 u44 44),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7512 u28 28),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),(R Z4937 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5382 u90 90) u107 107),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2655,(R Z6335 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z178 76),Z3884,(R Z7734 u28 28),(R u76 Z178 76)⟩,⟨(R Z968 u84 84),(R (R (R Z5067 u84 84) u86 86) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5488 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6814 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4248 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5164 u84 84) u107 107),Z1235,Z1235⟩,⟨(R (R Z2188 u110 110) u122 122),Z5680,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4535 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1577 u29 29),(R (R Z5273 u86 86) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2427,Z5773,Z2427,Z2427⟩,⟨Z3525,Z7220,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7553 u44 44),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4964,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5402 u90 90),Z1814,Z1814⟩,⟨Z2676,Z6737,Z2676,Z2676⟩⟩,⟨⟨(R Z269 u38 38),(R Z4058 u90 90),(R (R Z7759 u28 28) u44 44),(R Z269 u38 38)⟩,⟨(R Z1044 u29 29),(R (R Z5086 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z6843 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4306 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1353,(R Z5185 u84 84),Z1353,Z1353⟩,⟨(R u76 Z2284 76),(R (R Z5710 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3376,(R (R Z6997 u28 28) u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u93 Z644 93),(R Z4602 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1604,(R (R Z5294 u86 86) u117 117),Z1604,Z1604⟩,⟨Z2463,(R (R Z5796 u107 107) u114 114),Z2463,Z2463⟩,⟨Z3570,(R Z7289 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R Z7592 u28 28),(R u1 Z40 1)⟩,⟨Z866,(R (R (R Z5008 u38 38) u102 102) u117 117),Z866,Z866⟩,⟨(R Z1842 u44 44),Z5447,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2838,(R Z6769 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R Z4131 u84 84),Z7798,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5120 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u102 102),(R Z5620 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3107,(R Z6865 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4425 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1381,(R Z5212 u86 86),Z1381,Z1381⟩,⟨Z2332,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2332,Z2332⟩,⟨Z3427,Z7079,Z3427,Z3427⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4676 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1659,(R (R Z5321 u90 90) u114 114),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5822,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7392 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3862,(R Z7625 u116 116),Z87⟩,⟨Z919,(R Z5036 u114 114),Z919,Z919⟩,⟨(R Z1869 u116 116),Z5468,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2914 120),Z6795,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R Z7837 u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5141 u38 38) u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R Z5656 u38 38) u102 102),Z2136,Z2136⟩,⟨Z3255,Z6888,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z577 76),(R Z4490 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1485 93),(R Z5253 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,(R (R (R Z5749 u38 38) u102 102) u117 117),Z2401,Z2401⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z4911 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1706,Z1706⟩,⟨(R Z2585 u54 54),(R Z5849 u117 117),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3689,Z7461,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R (R Z4943 u90 90) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1773,(R (R Z5388 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2659,(R (R Z6555 u28 28) u44 44),Z2659,Z2659⟩⟩,⟨⟨Z194,(R Z3911 u90 90),(R Z7743 u28 28),Z194⟩,⟨Z974,(R (R Z5072 u84 84) u86 86),Z974,Z974⟩,⟨(R u7 Z1995 7),Z5493,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6821,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R (R (R Z4270 u38 38) u90 90) u102 102),Z386,Z386⟩,⟨(R u57 Z1250 57),(R (R Z5168 u84 84) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z5686,Z2207,Z2207⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4548 u38 38) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1581 93),(R (R Z5278 u86 86) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z5778 u114 114),Z2435,Z2435⟩,⟨Z3531,(R Z7249 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R (R Z7562 u44 44) u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4981,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5407 u90 90) u114 114),Z1818,Z1818⟩,⟨Z2686,Z6743,Z2686,Z2686⟩⟩,⟨⟨(R Z295 u102 102),Z4082,(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z295 u102 102)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z5093 u84 84) u107 107),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2048,(R (R Z5603 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z6848,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨(R Z1363 u28 28),(R (R Z5193 u86 86) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),(R (R Z5715 u38 38) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3384,Z7017,Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4628 u114 114),Z654,Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5299 u86 86) u114 114) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R (R Z5802 u107 107) u114 114),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3577,Z7298,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨Z1848,(R (R Z5454 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2843,(R Z6775 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4144 u84 84),(R Z7810 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5126 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z5632 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6872 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z512,Z4438,Z512,Z512⟩,⟨Z1388,(R (R Z5216 u86 86) u114 114),Z1388,Z1388⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5733 u38 38) u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3443,Z7096,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4696 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1669 1),(R Z5326 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),(R Z5827 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7409 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7631,(R u7 (R u1 Z100 1) 7)⟩,⟨Z932,(R Z5042 u114 114),Z932,Z932⟩,⟨(R Z1894 u38 38),(R Z5473 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),Z6801,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4187 u84 84),(R (R Z7851 u44 44) u116 116),(R u7 Z339 7)⟩,⟨Z1184,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1184,Z1184⟩,⟨(R Z2157 u44 44),(R (R Z5661 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6892,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4500 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5260 u38 38) u86 86) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2405,(R Z5759 u107 107),Z2405,Z2405⟩,⟨Z3500,(R Z7163 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4915 u84 84) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),Z1720,Z1720⟩,⟨Z2619,(R (R Z5859 u114 114) u117 117),Z2619,Z2619⟩,⟨Z3696,(R Z7472 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R Z7535 u44 44),(R u1 Z16 1)⟩,⟨Z798,(R Z4947 u90 90),Z798,Z798⟩,⟨Z1788,(R Z5392 u90 90),Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z6723,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3931 u38 38) u102 102),(R Z7748 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z982,Z982⟩,⟨(R u71 Z2010 71),(R Z5498 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6831,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4281 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),(R Z5693 u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z6957 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z621,Z4558,Z621,Z621⟩,⟨Z1588,(R Z5285 u86 86),Z1588,Z1588⟩,⟨(R Z2448 u107 107),(R Z5784 u117 117),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7578 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4996 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5417 u90 90),Z1824,Z1824⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z302 7),(R Z4106 u117 117),(R Z7778 u44 44),(R u7 Z302 7)⟩,⟨Z1088,(R Z5097 u84 84),Z1088,Z1088⟩,⟨(R Z2055 u56 56),(R Z5608 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),(R Z6854 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z450,Z4338,Z450,Z450⟩,⟨Z1369,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1369,Z1369⟩,⟨Z2300,(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),Z2300,Z2300⟩,⟨Z3390,(R Z7049 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z675 u30 30),Z4644,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1638,(R (R Z5309 u86 86) u117 117),Z1638,Z1638⟩,⟨Z2487,(R Z5810 u107 107),Z2487,Z2487⟩,⟨Z3610,(R Z7316 u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R Z7603 u116 116),(R u65 Z64 65)⟩,⟨Z884,Z5020,Z884,Z884⟩,⟨Z1855,(R (R (R Z5458 u38 38) u102 102) u114 114),Z1855,Z1855⟩,⟨(R u120 Z2856 120),(R Z6783 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4153 u84 84) u107 107),(R Z7815 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5132 u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R (R Z5639 u114 114) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3182 62),(R (R Z6879 u44 44) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨Z1392,(R (R (R Z5236 u38 38) u86 86) u102 102),Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R (R (R Z5738 u38 38) u102 102) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7104,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R Z4718 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5347 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5834 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3654,(R Z7419 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R (R Z7693 u28 28) u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R (R Z5058 u84 84) u86 86),Z941,Z941⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5477 u107 107) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2943 57),Z6806,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4211 u38 38) u86 86) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5150 u84 84),Z1196,Z1196⟩,⟨(R Z2162 u44 44),Z5667,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R (R (R (R Z5264 u38 38) u86 86) u102 102) u117 117),Z1553,Z1553⟩,⟨Z2409,Z5763,Z2409,Z2409⟩,⟨Z3506,(R Z7170 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4921 u86 86) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),(R (R (R Z5372 u38 38) u90 90) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2626,Z5975,Z2626,Z2626⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7543,(R u65 Z20 65)⟩,⟨(R u76 Z802 76),Z4959,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1794,(R (R Z5397 u90 90) u114 114),Z1794,Z1794⟩,⟨Z2669,Z6731,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3971,(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z991 u28 28),(R (R Z5081 u84 84) u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5587 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z6837 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5178 u84 84) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,Z5700,Z2280,Z2280⟩,⟨Z3359,(R Z6980 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨(R u93 Z1594 93),(R Z5290 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2452 u107 107),(R (R Z5790 u107 107) u114 114),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3564,(R Z7276 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R Z7588 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5004 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5442,Z1831,Z1831⟩,⟨(R Z2744 u54 54),(R Z6760 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4124 u84 84) u86 86),(R Z7791 u44 44),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5115 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 Z2073 120),Z5615,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6860,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4364,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,(R (R (R Z5204 u86 86) u90 90) u117 117),Z1375,Z1375⟩,⟨Z2316,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2316,Z2316⟩,⟨Z3417,Z7068,Z3417,Z3417⟩⟩,⟨⟨Z683,(R Z4659 u117 117),Z683,Z683⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5317 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5817 u114 114),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3615,(R Z7355 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7614 u44 44),(R u65 Z68 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5030 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1865 u116 116),(R (R Z5463 u38 38) u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2860 120),(R Z6789 u44 44),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4165 u84 84) u114 114),(R (R Z7828 u44 44) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5137 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5649 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),Z6884,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4474,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1430 76),(R Z5245 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2360 62),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R (R Z7133 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4906 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5355 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z5841 u114 114),Z2576,Z2576⟩,⟨Z3663,Z7437,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3880,(R Z7723 u44 44),(R Z163 u12 12)⟩,⟨Z961,(R (R Z5063 u84 84) u86 86),Z961,Z961⟩,⟨Z1977,Z5483,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6810,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4232 u86 86) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R Z5156 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5673 u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z4530 u38 38) u102 102) u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1562,(R Z5269 u86 86),Z1562,Z1562⟩,⟨Z2415,(R Z5768 u114 114),Z2415,Z2415⟩,⟨Z3517,Z7199,Z3517,Z3517⟩⟩,⟨⟨Z768,(R (R Z4931 u86 86) u114 114),Z768,Z768⟩,⟨(R Z1760 u102 102),(R (R Z5376 u90 90) u114 114),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2637,Z6183,Z2637,Z2637⟩,⟨Z3716,Z7498,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7518 u44 44),(R u1 Z5 1)⟩,⟨(R Z783 u12 12),(R Z4940 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,(R (R Z5383 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2656,(R Z6363 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z182 76),Z3885,(R Z7738 u28 28),(R u76 Z182 76)⟩,⟨Z969,(R (R Z5068 u84 84) u86 86),Z969,Z969⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4254 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5165 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,(R Z5681 u114 114),Z2200,Z2200⟩,⟨Z3327,Z6925,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4536 u38 38) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1578,(R Z5275 u86 86),Z1578,Z1578⟩,⟨Z2429,(R Z5774 u114 114),Z2429,Z2429⟩,⟨Z3527,(R Z7223 u44 44),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R Z7557 u44 44),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4965,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R (R Z5403 u90 90) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2680,(R Z6738 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R Z270 u38 38),Z4062,(R Z7760 u28 28),(R Z270 u38 38)⟩,⟨Z1046,(R (R Z5087 u84 84) u90 90),Z1046,Z1046⟩,⟨Z2024,(R (R Z5600 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u57 Z3032 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4308 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5186 u84 84),Z1355,Z1355⟩,⟨Z2285,(R (R (R Z5711 u38 38) u102 102) u114 114),Z2285,Z2285⟩,⟨Z3378,(R (R Z6999 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨Z1606,(R Z5296 u86 86),Z1606,Z1606⟩,⟨Z2469,(R (R Z5798 u107 107) u117 117),Z2469,Z2469⟩,⟨Z3572,(R Z7290 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R Z7593 u28 28) u44 44),(R u1 Z41 1)⟩,⟨Z868,(R (R Z5010 u38 38) u102 102),Z868,Z868⟩,⟨(R Z1843 u44 44),(R Z5448 u114 114),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2839,Z6771,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4132 u84 84),(R Z7799 u44 44),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5121 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5626 u114 114),Z2083,Z2083⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6866,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4426 u38 38) u102 102),Z493,Z493⟩,⟨Z1384,(R (R Z5213 u86 86) u107 107),Z1384,Z1384⟩,⟨Z2334,(R (R Z5730 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3428,Z7082,Z3428,Z3428⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4685 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5322 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5823 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7398,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7627 u44 44),Z88⟩,⟨Z922,Z5037,Z922,Z922⟩,⟨(R Z1870 u116 116),(R Z5469 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 (R u118 Z2920 118) 120),(R Z6796 u28 28),(R u120 (R u118 Z2920 118) 120),(R u120 (R u118 Z2920 118) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4182 u84 84),(R Z7843 u44 44),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,(R (R (R Z5657 u38 38) u102 102) u114 114),Z2141,Z2141⟩,⟨Z3256,Z6889,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z578 76),(R Z4492 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1487 93),(R (R Z5254 u86 86) u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2402,(R (R Z5752 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3472,(R Z7154 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4912 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1712,Z1712⟩,⟨(R Z2586 u54 54),(R Z5855 u114 114),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3690,(R Z7466 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),(R Z4944 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,(R (R Z5389 u90 90) u107 107),Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R Z6559 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3915,(R (R Z7744 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5073 u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z5494 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6822,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R (R (R Z4271 u38 38) u90 90) u102 102),Z387,Z387⟩,⟨(R u57 Z1251 57),(R Z5170 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2208,(R Z5687 u114 114),Z2208,Z2208⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4550 u38 38) u102 102),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1582 93),(R (R (R Z5279 u86 86) u107 107) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2437,(R Z5779 u117 117),Z2437,Z2437⟩,⟨Z3534,(R (R Z7253 u28 28) u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7563 u44 44),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5411 u90 90),Z1819,Z1819⟩,⟨(R Z2689 u56 56),(R Z6744 u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4086 u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1077,(R Z5094 u84 84),Z1077,Z1077⟩,⟨(R Z2052 u38 38),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3046 121),Z6849,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R (R Z4326 u38 38) u102 102),Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5195 u86 86) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z5716 u38 38) u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,Z7019,Z3385,Z3385⟩⟩,⟨⟨Z657,Z4630,Z657,Z657⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5301 u86 86) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z5803 u107 107) u114 114) u117 117),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3579,Z7300,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7598,(R u1 Z45 1)⟩,⟨Z879,(R Z5015 u114 114),Z879,Z879⟩,⟨Z1849,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1849,Z1849⟩,⟨(R Z2848 u56 56),(R Z6777 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7812 u44 44),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5633,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6874 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4442,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,(R (R Z5218 u86 86) u117 117),Z1389,Z1389⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5734 u38 38) u102 102) u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3445,(R Z7097 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z5828 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,(R Z7413 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R Z7639 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,(R Z5046 u114 114),Z935,Z935⟩,⟨Z1897,(R Z5474 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z6802 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4188 u84 84),(R Z7852 u116 116),(R u7 Z340 7)⟩,⟨Z1187,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R (R Z5662 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6893,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4506,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5261 u38 38) u86 86) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2406,(R Z5760 u107 107),Z2406,Z2406⟩,⟨Z3501,(R Z7165 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R Z4916 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1726,Z1726⟩,⟨Z2620,(R Z5862 u114 114),Z2620,Z2620⟩,⟨Z3703,(R Z7483 u44 44),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z7537 u116 116),(R u1 Z17 1)⟩,⟨Z799,(R (R Z4955 u38 38) u102 102),Z799,Z799⟩,⟨Z1789,(R (R Z5393 u90 90) u117 117),Z1789,Z1789⟩,⟨(R Z2664 u116 116),Z6724,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3939 u107 107),(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R (R Z5078 u84 84) u90 90),Z983,Z983⟩,⟨(R u71 Z2012 71),Z5502,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6832,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4282 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5174 u84 84) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2213 u44 44),(R (R Z5694 u114 114) u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z625 u29 29),Z4562,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1590 93),(R (R Z5286 u86 86) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2449 u107 107),(R Z5785 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,(R Z7270 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z7581,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4998 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5432 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z4114,Z7779,(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5098 u84 84) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2061,Z5609,Z2061,Z2061⟩,⟨(R u121 Z3059 121),Z6856,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨Z1372,(R (R Z5200 u86 86) u90 90),Z1372,Z1372⟩,⟨Z2304,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2304,Z2304⟩,⟨Z3412,Z7054,Z3412,Z3412⟩⟩,⟨⟨(R Z676 u30 30),Z4646,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1640,(R Z5312 u86 86),Z1640,Z1640⟩,⟨Z2489,(R (R Z5812 u107 107) u117 117),Z2489,Z2489⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7604,(R u65 Z65 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5021 u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1857,(R (R Z5459 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u120 Z2857 120),Z6785,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4154 u84 84) u107 107),(R Z7823 u44 44),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5133 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2105,(R Z5641 u114 114),Z2105,Z2105⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z6881 u116 116),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4464,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,(R Z5239 u86 86),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R (R (R (R Z5739 u38 38) u102 102) u114 114) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R Z7105 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4730,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5837,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,Z7420,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R Z5060 u84 84) u86 86),Z942,Z942⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5479 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2944 57),Z6807,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4214 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R (R Z5151 u84 84) u114 114),Z1203,Z1203⟩,⟨Z2164,(R Z5668 u117 117),Z2164,Z2164⟩,⟨Z3318,(R Z6897 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4524 u38 38) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1558,(R (R (R Z5266 u38 38) u86 86) u102 102),Z1558,Z1558⟩,⟨Z2411,(R Z5764 u117 117),Z2411,Z2411⟩,⟨Z3509,(R Z7178 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z754,(R Z4925 u86 86),Z754,Z754⟩,⟨Z1740,(R (R Z5373 u90 90) u107 107),Z1740,Z1740⟩,⟨Z2629,Z6001,Z2629,Z2629⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7544 u116 116),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R Z4960 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1797,(R Z5398 u90 90),Z1797,Z1797⟩,⟨Z2670,Z6733,Z2670,Z2670⟩⟩,⟨⟨Z247,(R Z4050 u84 84),(R Z7753 u28 28),Z247⟩,⟨(R Z992 u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2019 71),(R Z5592 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z6840 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4292 u90 90) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5179 u84 84) u114 114) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2281 76),(R Z5703 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,(R Z6988 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z635 93),Z4586,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1595 93),(R Z5291 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2453 u107 107),(R (R Z5792 u107 107) u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3566,(R Z7283 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z5005 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5443 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2745,Z6761,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4126 u84 84) u90 90),(R (R Z7792 u44 44) u116 116),(R u7 Z315 7)⟩,⟨Z1129,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1129,Z1129⟩,⟨Z2074,Z5616,Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6861 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4366,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1376,(R (R Z5206 u86 86) u90 90),Z1376,Z1376⟩,⟨Z2318,(R (R Z5725 u38 38) u102 102),Z2318,Z2318⟩,⟨Z3422,(R Z7072 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z689,Z4666,Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5318 u90 90) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5818,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3616,(R Z7357 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7615,(R u65 Z69 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z5031,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1866,Z5465,Z1866,Z1866⟩,⟨(R Z2877 u117 117),Z6790,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4166 u84 84) u114 114),(R Z7829 u44 44),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R (R Z5653 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),Z6885,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4478 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5247 u38 38) u86 86) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2364 62),(R (R Z5745 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3465,(R (R Z7135 u28 28) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u7 Z725 7),(R Z4908 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5356 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u54 54),(R Z5842 u114 114),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3665,(R Z7446 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R Z7727 u44 44),Z164⟩,⟨(R Z964 u84 84),(R (R (R Z5064 u84 84) u86 86) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5484 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2948 57),Z6811,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4236 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),(R (R Z5157 u84 84) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5674 u107 107) u114 114),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3323,(R Z6907 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4531 u38 38) u102 102) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1563,(R Z5270 u86 86),Z1563,Z1563⟩,⟨Z2418,Z5769,Z2418,Z2418⟩,⟨Z3519,(R Z7200 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z774,(R Z4932 u86 86),Z774,Z774⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5378 u90 90) u117 117),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2639,Z6199,Z2639,Z2639⟩,⟨Z3718,(R Z7499 u116 116),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7520 u116 116),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1770,Z1770⟩,⟨Z2657,(R Z6409 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z185 76),Z3886,(R (R Z7739 u28 28) u116 116),(R u76 Z185 76)⟩,⟨Z971,(R (R (R Z5069 u84 84) u86 86) u117 117),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z5490 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6816 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4262 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),(R (R Z5166 u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2202,(R Z5683 u117 117),Z2202,Z2202⟩,⟨Z3328,Z6932,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1579 u29 29),(R Z5276 u86 86),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2430,(R (R Z5775 u114 114) u117 117),Z2430,Z2430⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7559 u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4979,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5404 u90 90) u114 114) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2681,Z6740,Z2681,Z2681⟩⟩,⟨⟨Z284,Z4070,(R (R Z7761 u28 28) u116 116),Z284⟩,⟨(R Z1049 u29 29),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2030,(R (R Z5601 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R Z6845 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4310 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5188 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R Z5712 u38 38) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4618 u107 107),Z652,Z652⟩,⟨Z1614,(R Z5297 u86 86),Z1614,Z1614⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5800 u107 107),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3574,Z7293,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7594 u28 28),(R u1 Z42 1)⟩,⟨Z873,(R (R Z5011 u38 38) u102 102),Z873,Z873⟩,⟨Z1845,Z5449,Z1845,Z1845⟩,⟨Z2840,Z6772,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),(R Z4140 u84 84),(R Z7801 u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5122 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5627,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6867 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z506,Z4430,Z506,Z506⟩,⟨Z1386,(R Z5214 u86 86),Z1386,Z1386⟩,⟨Z2336,(R (R Z5731 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3430,Z7084,Z3430,Z3430⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4687 u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5323 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R (R Z5824 u114 114) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,Z7403,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R (R Z7628 u44 44) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z5038 u117 117),Z924,Z924⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6798,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),(R (R Z7844 u44 44) u116 116),(R u7 Z337 7)⟩,⟨Z1177,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1177,Z1177⟩,⟨Z2143,(R (R Z5658 u38 38) u102 102),Z2143,Z2143⟩,⟨Z3257,Z6890,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z579 76),Z4494,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5258 u38 38) u86 86) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2403,(R Z5754 u107 107),Z2403,Z2403⟩,⟨Z3475,Z7155,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),(R Z4913 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1714,Z1714⟩,⟨Z2613,(R Z5856 u114 114),Z2613,Z2613⟩,⟨Z3691,(R Z7470 u44 44),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R (R Z7527 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z4945 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1782,(R Z5390 u90 90),Z1782,Z1782⟩,⟨(R Z2661 u116 116),Z6713,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3923,(R Z7745 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R (R Z5075 u84 84) u90 90),Z977,Z977⟩,⟨(R u7 Z1997 7),(R (R Z5495 u114 114) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6824,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4274 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5171 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨Z3341,(R Z6944 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4552 u38 38) u102 102),Z599,Z599⟩,⟨(R u93 Z1583 93),(R (R Z5283 u86 86) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2441,Z5781,Z2441,Z2441⟩,⟨Z3545,(R Z7254 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7564 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5413 u90 90) u117 117),Z1821,Z1821⟩,⟨(R Z2691 u56 56),Z6745,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4100 u114 114),(R (R Z7768 u28 28) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1079,(R Z5095 u84 84),Z1079,Z1079⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5606 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),Z6851,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,Z4330,Z446,Z446⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5197 u38 38) u86 86) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2295,Z2295⟩,⟨Z3386,(R Z7020 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4634 u117 117),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5302 u86 86) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5805 u107 107) u114 114),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3606,(R Z7305 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7601 u44 44),(R u65 Z62 65)⟩,⟨Z881,Z5016,Z881,Z881⟩,⟨Z1851,(R (R Z5456 u38 38) u102 102),Z1851,Z1851⟩,⟨(R Z2849 u56 56),Z6779,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4148 u38 38) u84 84) u102 102),(R (R Z7813 u44 44) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5128 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5637,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6876 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4445 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R Z5220 u86 86),Z1390,Z1390⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5736 u38 38) u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3446,Z7100,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),Z4704,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),(R Z5344 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2524 57),Z5830,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,Z7416,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R Z7641 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z5050,Z938,Z938⟩,⟨Z1908,(R (R Z5475 u107 107) u114 114),Z1908,Z1908⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4189 u86 86) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R (R Z5148 u84 84) u107 107),Z1193,Z1193⟩,⟨(R Z2160 u44 44),Z5665,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6894,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4510,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R (R Z5262 u38 38) u86 86) u102 102) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2407,Z5761,Z2407,Z2407⟩,⟨Z3503,(R Z7167 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R Z4919 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z1732,Z1732⟩,⟨Z2623,(R Z5871 u117 117),Z2623,Z2623⟩,⟨Z3707,(R (R Z7484 u44 44) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7539,(R u1 Z18 1)⟩,⟨Z800,Z4956,Z800,Z800⟩,⟨Z1790,(R Z5395 u90 90),Z1790,Z1790⟩,⟨Z2665,Z6726,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3955,(R (R Z7750 u28 28) u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R (R (R Z5079 u84 84) u90 90) u107 107),Z986,Z986⟩,⟨(R u71 Z2013 71),(R Z5504 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6834,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5176 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2215,(R Z5696 u114 114),Z2215,Z2215⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z628 93),Z4564,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),(R Z5287 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2450 u107 107),Z5788,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3551,Z7273,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z7584 u44 44),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z5002 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5435,Z1828,Z1828⟩,⟨(R Z2740 u54 54),Z6756,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z4116,(R Z7780 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5100 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u120 Z2062 120),Z5610,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3069 u107 107),Z6858,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z460,Z4350,Z460,Z460⟩,⟨Z1373,(R (R Z5201 u86 86) u90 90),Z1373,Z1373⟩,⟨Z2310,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2310,Z2310⟩,⟨Z3413,Z7059,Z3413,Z3413⟩⟩,⟨⟨Z679,(R Z4651 u114 114),Z679,Z679⟩,⟨Z1649,(R Z5314 u90 90),Z1649,Z1649⟩,⟨Z2498,(R (R Z5813 u107 107) u117 117),Z2498,Z2498⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7610 u116 116),(R u65 Z66 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R Z5023 u107 107) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨Z1859,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1859,Z1859⟩,⟨(R u120 Z2858 120),Z6786,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4158 u84 84),(R Z7825 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5642 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z6882,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z525 76),Z4466,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R (R Z5241 u86 86) u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2354 62),(R (R (R Z5741 u38 38) u102 102) u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,(R Z7124 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4904 u84 84) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5353 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5838 u114 114),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3658,(R Z7421 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z7715,Z141⟩,⟨Z943,(R (R Z5061 u84 84) u86 86),Z943,Z943⟩,⟨(R (R Z1922 u102 102) u117 117),Z5481,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),(R Z6808 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4227 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5152 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4526 u38 38) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1559,(R (R (R Z5267 u38 38) u86 86) u102 102),Z1559,Z1559⟩,⟨Z2412,Z5766,Z2412,Z2412⟩,⟨Z3512,Z7195,Z3512,Z3512⟩⟩,⟨⟨Z758,(R (R (R Z4926 u38 38) u86 86) u102 102),Z758,Z758⟩,⟨Z1753,(R Z5374 u90 90),Z1753,Z1753⟩,⟨Z2632,Z6003,Z2632,Z2632⟩,⟨Z3713,Z7496,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7549,(R u65 Z22 65)⟩,⟨Z808,Z4961,Z808,Z808⟩,⟨Z1803,(R (R Z5399 u90 90) u117 117),Z1803,Z1803⟩,⟨Z2674,Z6734,Z2674,Z2674⟩⟩,⟨⟨Z261,(R Z4052 u84 84),(R Z7754 u28 28),Z261⟩,⟨(R Z996 u28 28),(R (R Z5083 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2021 71),(R Z5594 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z6841 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4294 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5181 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2282,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2282,Z2282⟩,⟨Z3373,(R Z6990 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z637 93),(R Z4590 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1597,(R (R Z5292 u86 86) u114 114),Z1597,Z1597⟩,⟨Z2454,(R Z5794 u107 107),Z2454,Z2454⟩,⟨Z3568,(R Z7287 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z7590 u28 28),(R u1 Z38 1)⟩,⟨Z859,(R (R (R Z5006 u38 38) u102 102) u114 114),Z859,Z859⟩,⟨Z1837,Z5444,Z1837,Z1837⟩,⟨Z2825,(R Z6762 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4128 u84 84) u90 90),(R Z7794 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2075 120),(R Z5617 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6863,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4422,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1378,(R (R Z5207 u86 86) u90 90),Z1378,Z1378⟩,⟨Z2319,(R (R (R Z5726 u38 38) u102 102) u114 114),Z2319,Z2319⟩,⟨Z3424,Z7073,Z3424,Z3424⟩⟩,⟨⟨(R Z700 u110 110),Z4668,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1657 u128 128),(R Z5319 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5819 u117 117),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3619,(R (R Z7358 u28 28) u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7616 u116 116),(R u65 Z70 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z5032 u117 117),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R Z1867 u116 116),Z5466,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R u118 Z2907 118) 120),(R Z6791 u116 116),(R u120 (R u118 Z2907 118) 120),(R u120 (R u118 Z2907 118) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4168 u84 84) u114 114),(R Z7830 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),Z6886,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4482,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5251 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2367 62),(R (R Z5746 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,Z7145,Z3469,Z3469⟩⟩,⟨⟨Z728,(R Z4909 u84 84),Z728,Z728⟩,⟨(R u65 Z1703 65),(R (R Z5357 u90 90) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u54 54),(R Z5843 u117 117),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3668,(R (R Z7451 u28 28) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3882,(R (R Z7728 u44 44) u116 116),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z5065 u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z5486,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4237 u86 86) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2186 u122 122),(R (R Z5676 u107 107) u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3324,Z6918,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4532 u38 38) u102 102) u114 114),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1574 u29 29),(R (R Z5271 u86 86) u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2423,(R Z5770 u117 117),Z2423,Z2423⟩,⟨Z3521,(R Z7205 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z778,(R Z4935 u86 86),Z778,Z778⟩,⟨(R Z1762 u114 114),(R Z5380 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2651,Z6231,Z2651,Z2651⟩,⟨Z3719,(R Z7508 u44 44),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39843 ok39843)
