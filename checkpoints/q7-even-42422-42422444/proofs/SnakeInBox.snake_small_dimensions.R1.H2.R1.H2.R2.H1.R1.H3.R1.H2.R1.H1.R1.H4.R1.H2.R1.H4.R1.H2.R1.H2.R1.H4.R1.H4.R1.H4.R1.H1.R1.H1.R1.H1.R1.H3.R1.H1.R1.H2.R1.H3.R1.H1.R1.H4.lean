import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27516 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8486322014807327686684) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 1080980466318344244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (node (lf 16712130777) (lf 7305793455477668479024) (lf 16712130777) (lf 16712130777))) (node (node (lf 352267) (lf 819749693805658152) (lf 352267) (lf 352267)) (node (lf 91882494582086001678942224) (lf 1080963973644107830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288969) (lf 7969885227341442498568) (lf 6510288969) (lf 6510288969)) (lf 3408183)) (node (node (lf 117108525670547) (lf 1035944469373550632) (lf 117108525670547) (lf 117108525670547)) (node (lf 434205) (lf 105560230395968) (lf 434205) (lf 434205)) (node (lf 15504023779) (lf 882786895388737556) (lf 15504023779) (lf 15504023779)) (lf 3457393)) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 126458200121478) (lf 8855419056655101018196) (lf 126458200121478) (lf 126458200121478)) (node (lf 110620845065368920025317422) (lf 972862187813208090) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080969473014235200))) (node (node (node (lf 1204363) (lf 7527136358968959959068) (lf 1204363) (lf 1204363)) (node (lf 95669055742090) (lf 1035951066443415604) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406036) (lf 7305586267904576503816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 8191327254005001420868) (lf 3350935) (lf 3350935))) (node (node (lf 112710479093893) (lf 117653515960360) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 125351037042746) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457353)) (node (node (lf 963857191810515078) (lf 864785690750517292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691389105) (lf 1080969471202246720) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 7305703368091958116372) (lf 15906676933) (lf 15906676933)) (lf 3383707)) (node (node (lf 53328528793629) (lf 105557411708980) (lf 53328528793629) (lf 53328528793629)) (node (lf 981896882577490058) (lf 1103458883646619656) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175194289) (lf 118759604551712) (lf 16175194289) (lf 16175194289)) (lf 1117019160485757030))) (node (node (node (lf 9463472261) (lf 85769021095964) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907620) (lf 918834384642457654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804250415303) (lf 6493992579054663139336) (lf 135804250415303) (lf 135804250415303)) (lf 3227927)) (node (node (lf 1433735) (lf 4832313384) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 1117009263874179130) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 738667307118886924) (lf 14832804045) (lf 14832804045)) (lf 3359067)) (node (node (lf 1261056276323024904) (lf 864785690750566444) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 15235342531) (lf 1026938369496236104) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 891795194289324054) (lf 16040911015) (lf 16040911015)) (lf 119855827861544)) (node (node (lf 11476983971) (lf 981890277923356724) (lf 11476983971) (lf 11476983971)) (node (lf 14832738445) (lf 134700240994326) (lf 14832738445) (lf 14832738445)) (node (lf 2023651) (lf 7969786163542802956324) (lf 2023651) (lf 2023651)) (lf 774704901707366428))) (node (node (node (lf 1237127) (lf 8265105201110486532124) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1026920777310076982) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 7231916385199915925512) (lf 48934106603593) (lf 48934106603593)) (lf 3375401)) (node (node (lf 1204243) (lf 1026926274868150312) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1080987063388209210) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070935) (lf 675621310113693716) (lf 14967070935) (lf 14967070935)) (lf 3506533)) (node (node (lf 18143888236565) (lf 918828887084433452) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 136347495776328) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 882806692101259286) (lf 61030076604459) (lf 61030076604459)) (lf 126450682724363)) (node (node (lf 125355869642914) (lf 136347495497780) (lf 125355869642914) (lf 125355869642914)) (node (lf 15034056848) (lf 5534653800828964536328) (lf 15034056848) (lf 15034056848)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575)) (lf 954848888547082268)))) (node (node (node (node (lf 548875) (lf 864776894657544220) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 1026938369496236084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522515988) (lf 7305577260705321746440) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 891820490707484740) (lf 2007277) (lf 2007277))) (node (node (lf 1400971) (lf 981879282806915112) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 981890277923356730) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043093) (lf 8191327221019652587528) (lf 136903762043093) (lf 136903762043093)) (lf 3277119)) (node (node (lf 116558702747794) (lf 1117010363385823272) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732412989545260630046) (lf 8043699256020504772672) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 6125057704176870785044) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 6375612447) (lf 864791188308672564) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7969885237237047148570) (lf 16040911023) (lf 16040911023)) (lf 119856096297032))) (node (node (node (lf 1597587) (lf 8265006121918684200988) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1035953265466703924) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 693629111553441800) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 8781623065464292442182) (lf 3211529) (lf 3211529))) (node (node (lf 7526974222789667537028) (lf 126450682724392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100067571941522) (lf 136347495497786) (lf 100067571941522) (lf 100067571941522)) (node (lf 999920078253867210) (lf 8781316788803793485836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293515)) (node (node (lf 2214780949) (lf 963864884029063212) (lf 2214780949) (lf 2214780949)) (node (lf 12953567408) (lf 1008918473160097864) (lf 12953567408) (lf 12953567408)) (node (lf 9003074083391570215076) (lf 972878684514615316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864776894657298443)) (node (node (lf 53328528777233) (lf 117653516009524) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 1071964470836232224) (lf 1974449) (lf 1974449)) (lf 85765799608348))) (node (node (node (lf 10000375941) (lf 8043699236229295472668) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 7969732104954111623176) (lf 122609976631447) (lf 122609976631447)) (lf 3195163)) (node (node (lf 1140957193) (lf 119852807700520) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1035945568885194810) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 891789696731185164) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 50031738740763) (lf 1008900880973905964) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1026940568519524424) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 6272631657866327261206) (lf 135805726941351) (lf 135805726941351)) (lf 9329000488)) (node (node (lf 15235113123) (lf 105560230330420) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 1103489671851704356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 7969876235535350530084) (lf 1859763) (lf 1859763)) (lf 7822194192156302082076))) (node (node (node (lf 4899020805) (lf 9150548916650155622428) (lf 4899020805) (lf 4899020805)) (node (lf 12819226795) (lf 7822338321638029361206) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 855785093397463048) (lf 66526963769431) (lf 66526963769431)) (lf 3162411)) (node (node (lf 14161191059) (lf 119852807815208) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1080989262411497530) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708973726) (lf 7305586274501646270484) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3424615)) (node (node (lf 1946378261) (lf 94565114118188) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 8486466156383682871372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 7453367393773962166294) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136348770959412)) (node (node (lf 125355869642884) (lf 1008918473160097844) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 6272523563778688778248) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7453367402570055188518) (lf 16712130743) (lf 16712130743)) (lf 1026906483658752028)))) (node (node (node (node (lf 1106053) (lf 963856087936090140) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 1117010363385823284) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530389) (lf 8781316786604770230280) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847487) (lf 1071964475802632260) (lf 16577847487) (lf 16577847487))) (node (node (lf 80999653353768227677749252) (lf 1080958476085461032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 105560230330426) (lf 132504104607889) (lf 132504104607889)) (node (lf 123159866687700) (lf 666609712812425228) (lf 123159866687700) (lf 123159866687700)) (lf 3227973)) (node (node (lf 1237015) (lf 1026943867054456872) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (node (lf 195719848542244) (lf 6494001592850987663380) (lf 195719848542244) (lf 195719848542244)) (lf 3408249)) (node (node (lf 4228112407) (lf 963870381587218484) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061188665352) (lf 8412724221582542372950) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 202317723713584) (lf 972867685371379744) (lf 202317723713584) (lf 202317723713584)) (lf 1008922873824018516))) (node (node (node (lf 872488965) (lf 8855301932278463594524) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 126450951569460) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426780905495) (lf 792708304429383688) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 100059450884136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1008918473160097850) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 7231799293808627335180) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375445)) (node (node (lf 5972959255) (lf 1035922479140732972) (lf 5972959255) (lf 5972959255)) (node (lf 5033730115) (lf 981901273039798344) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 8781532965983954173972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060122664)) (node (node (lf 2617548835) (lf 126450682773556) (lf 2617548835) (lf 2617548835)) (node (lf 13758980293) (lf 1103489669972656136) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 999917870841004064) (lf 811091) (lf 811091)) (lf 954848888546983964))) (node (node (node (lf 13221666949) (lf 7896161312436369653788) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1080963973643714614) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195173)) (node (node (lf 3288473609) (lf 131948912001064) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1008926169741606970) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393488019486) (lf 828753600296828940) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440993)) (node (node (lf 120407194837147) (lf 1080958476085575724) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 1026943867054456904) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 6494001593950499291158) (lf 16712081639) (lf 16712081639)) (lf 94567328596012)) (node (node (lf 55528357437477) (lf 116553870278708) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1103500667102363686) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 7969759143044550311974) (lf 2007269) (lf 2007269)) (lf 8412490002516081475612))) (node (node (node (lf 79174032212100) (lf 8486511165991677591580) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040583343) (lf 9150539923744552026166) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 972878683709308936) (lf 8120901719) (lf 8120901719)) (lf 3178801)) (node (node (lf 12013756563) (lf 136347495497768) (lf 12013756563) (lf 12013756563)) (node (lf 532539) (lf 1117024657037197370) (lf 532539) (lf 532539)) (node (lf 15101321437) (lf 6125012668180596998164) (lf 15101321437) (lf 15101321437)) (lf 3441003)) (node (node (lf 1946329101) (lf 9150539918246993887276) (lf 1946329101) (lf 1946329101)) (node (lf 56630687899719) (lf 9150611993433217990732) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676941) (lf 8191246163922941165590) (lf 15906676941) (lf 15906676941)) (lf 9328721978)) (node (node (lf 88859811120685952419553286) (lf 1080976068271767604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430150867) (lf 7305541231908302716936) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 828759099868315690) (lf 16577781975) (lf 16577781975)) (lf 1116978477548339228)))) (node (node (node (node (lf 1597573) (lf 85769020981276) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 119853881704500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237781) (lf 6124994647185017716744) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510599358) (lf 1071965575314260038) (lf 16510599358) (lf 16510599358))) (node (node (lf 95118293082253) (lf 105557411659816) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 116553870278714) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136354476007636) (lf 6493920523659648335884) (lf 136354476007636) (lf 136354476007636)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 136347495776296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 8855419045659984740416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789637) (lf 7969741118750436147220) (lf 15369789637) (lf 15369789637)) (lf 3506553)) (node (node (lf 14966579355) (lf 1035927976698888244) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 1117010363385987158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 972868784883023904) (lf 16175194349) (lf 16175194349)) (lf 1117010364392734806))) (node (node (node (lf 1409392645) (lf 963856087936204828) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 136347495776308) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748167) (lf 972852292208558088) (lf 119311441748167) (lf 119311441748167)) (lf 3244303)) (node (node (lf 1433745) (lf 1026920777309929512) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 981901273039798330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 828747003226963980) (lf 14832853149) (lf 14832853149)) (lf 3490133)) (node (node (lf 5972860937) (lf 819749694074175532) (lf 5972860937) (lf 5972860937)) (node (lf 14161584323) (lf 1080980466318344264) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7231817313704694988822) (lf 15504007367) (lf 15504007367)) (lf 105562176487464)) (node (node (lf 11208532131) (lf 105557948629044) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871749) (lf 1103463281961631756) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 828755800930730020) (lf 2023669) (lf 2023669)) (lf 1080949679992406044))) (node (node (node (lf 188423) (lf 954848890023739420) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 954863182198407222) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 828755799051681800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 1187981) (lf 954868679756480552) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 1117012562409111610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 7969786150348663422988) (lf 123710025195679) (lf 123710025195679)) (lf 3375461)) (node (node (lf 981871590655615114) (lf 8043645201829859950636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 1035953265466703944) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108011748) (lf 6494019608349008805910) (lf 16108011748) (lf 16108011748)) (lf 117656804573236)) (node (node (lf 88255274378863047984037892) (lf 125351037042740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101173905) (lf 1103500669115629636) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 855785095410728998) (lf 8121147479) (lf 8121147479)) (lf 85765799706652))) (node (node (node (lf 9664798854) (lf 1080949679992946716) (lf 9664798854) (lf 9664798854)) (node (lf 62125695672361) (lf 9150548930943806783542) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865737) (lf 7453367386077380771848) (lf 66526426865737) (lf 66526426865737)) (lf 3473717)) (node (node (lf 3557007381) (lf 1117004865827602472) (lf 3557007381) (lf 3557007381)) (node (lf 532533) (lf 981890277923422272) (lf 532533) (lf 532533)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (lf 3342703)) (node (node (lf 120956816408724) (lf 9150548925446248644652) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768159698950) (lf 8486466160781729382484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 747682203089240090) (lf 1957999) (lf 1957999)) (lf 123154631229498)) (node (node (lf 127005875364007) (lf 1008922871206674484) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 5682263782215928414216) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 7969876238833885413418) (lf 206716307161176) (lf 206716307161176)) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 548869) (lf 819740901202378780) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 1117009263874179124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 828743704423596040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 7969876242132420296752) (lf 16712130745) (lf 16712130745))) (node (node (lf 614411) (lf 94561892663336) (lf 614411) (lf 614411)) (node (lf 91882494649641645491159056) (lf 105557948629050) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120967257) (lf 8191246156226359771144) (lf 8120967257) (lf 8120967257)) (lf 3424567)) (node (node (lf 117108525670533) (lf 1117009263874179112) (lf 117108525670533) (lf 117108525670533)) (node (lf 368669) (lf 1080969471201968192) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 891794094777696276) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 2214846491) (lf 1116987273641803820) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575395639430) (lf 9150566961834990714964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 828753601236353050) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557292929096))) (node (node (node (lf 1335435) (lf 7822284264148849655836) (lf 1335435) (lf 1335435)) (node (lf 94569476931722) (lf 123152416636980) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 7453160220494521352200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3482023) (lf 8781623064364780814404) (lf 3482023) (lf 3482023))) (node (node (lf 112711552835717) (lf 119852807651368) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 126450682888250) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 7453151215494289850380) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490121)) (node (node (lf 963870385950048390) (lf 94562832252972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115624272048) (lf 9150666030031676768320) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 7969786154746709934100) (lf 15906676901) (lf 15906676901)) (lf 85770966990876)) (node (node (lf 6509830175) (lf 4832313396) (lf 6509830175) (lf 6509830175)) (node (lf 112163810721930) (lf 1103463281693196296) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974509) (lf 891820483057057824) (lf 1974509) (lf 1974509)) (lf 774704900767809564))) (node (node (node (lf 10000343173) (lf 1080949679992668188) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907596) (lf 954863182198292534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441649815) (lf 828752500516749320) (lf 119311441649815) (lf 119311441649815)) (lf 3277079)) (node (node (lf 1433759) (lf 112155286781992) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 981902372551442490) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 747674506507845644) (lf 14832803997) (lf 14832803997)) (lf 3391835)) (node (node (lf 1261056276323008520) (lf 94562832302124) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14161633475) (lf 117654858416200) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 972859988789952534) (lf 16577781959) (lf 16577781959)) (lf 123154362794024)) (node (node (lf 12013854883) (lf 1008911876090232884) (lf 12013854883) (lf 12013854883)) (node (lf 15906480269) (lf 1103489670912180246) (lf 15906480269) (lf 15906480269)) (node (lf 2023635) (lf 882806693040783396) (lf 2023635) (lf 2023635)) (lf 7084324429206577840156))) (node (node (node (lf 1368199) (lf 8412679153700431380508) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 100062672257078) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 7305703361494888349704) (lf 66526426882133) (lf 66526426882133)) (lf 3408169)) (node (node (lf 10134659219) (lf 1116998268757737512) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1117015860944044090) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245099679) (lf 6124994653782087483412) (lf 122610245099679) (lf 122610245099679)) (lf 3539301)) (node (node (lf 18143888236557) (lf 954857684640268332) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 7896161338824648720460) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 891813891356016662) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060565044)) (node (node (lf 1026915284114751620) (lf 954875276826345524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16107798672) (lf 5682227753418909384712) (lf 16107798672) (lf 16107798672)) (node (lf 2040055) (lf 999900283486847014) (lf 2040055) (lf 2040055)) (lf 963856087936040988)))) (node (node (node (node (lf 286739) (lf 85766739279900) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1035945568885194804) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 7453151213295266594824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 909834889216999492) (lf 2007261) (lf 2007261))) (node (node (lf 1663115) (lf 1008900880973791272) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1008911876090232890) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 8781623031379431981064) (lf 136904298930391) (lf 136904298930391)) (lf 3350935)) (node (node (lf 116558232961156) (lf 1008926169741606952) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 8855355995265201438784) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 6272631656766815633428) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506547)) (node (node (lf 2080595991) (lf 100060390408244) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 8412697199984778100822) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235950) (lf 747687700647411744) (lf 131957436235950) (lf 131957436235950)) (lf 123154362794056))) (node (node (node (lf 1597603) (lf 8412580074508629049372) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 125351439925300) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775721031) (lf 828747002958528520) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 8191327257303536304202) (lf 3227913) (lf 3227913))) (node (node (lf 7527046280383705464964) (lf 7113965608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187621) (lf 954875276826345530) (lf 3557187621) (lf 3557187621)) (node (lf 999920078253867162) (lf 6051207673089068548108) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391821)) (node (node (lf 1543675913) (lf 981879282806980652) (lf 1543675913) (lf 1543675913)) (node (lf 12953518256) (lf 1080976068271767624) (lf 12953518256) (lf 12953518256)) (node (lf 1892455) (lf 7305793440084505690132) (lf 1892455) (lf 1892455)) (lf 1080949681804935196)) (node (node (lf 53330676293661) (lf 119852807700532) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 909835981346619424) (lf 974947) (lf 974947)) (lf 864776894657396764))) (node (node (node (lf 11074117765) (lf 8412634117704157593628) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1026920777309962294) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 6272640657369000624136) (lf 118211661586583) (lf 118211661586583)) (lf 3277083)) (node (node (lf 2214731789) (lf 123151745237032) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 117654858416186) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 972854491231813644) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 1026915279751823404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1035947767908483144) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 6493992586751244533782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136348502523944)) (node (node (lf 8338730055520019054755) (lf 1080969471201902644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691)) (lf 7895981168451274506268))) (node (node (node (lf 2751602697) (lf 8486484144393913319452) (lf 2751602697) (lf 2751602697)) (node (lf 16040452267) (lf 8855355989767643299894) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 882806691161735176) (lf 6510288983) (lf 6510288983)) (lf 3195179)) (node (node (lf 10403111059) (lf 123151745351720) (lf 10403111059) (lf 10403111059)) (node (lf 3959775259) (lf 1117018059967332410) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 7969669061156398088212) (lf 1843297) (lf 1843297)) (lf 3457383)) (node (node (lf 18143888187405) (lf 8043699245025388494892) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 9150548943038434689100) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177957) (lf 7969876227838769135638) (lf 16175177957) (lf 16175177957)) (lf 1080963975187660854)) (node (node (lf 56628540153895) (lf 1026932871938015284) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 6493884492663606050824) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 7969876236634862157862) (lf 2023655) (lf 2023655)) (lf 1035913683047710748)))) (node (node (node (node (lf 1138821) (lf 981870486714007580) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008926169741606964) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 5682272789415183171592) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040845503) (lf 909835988728627270) (lf 16040845503) (lf 16040845503))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 864788446912544912) (lf 1080969471201902650) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454570708) (lf 6051198665889813790732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342661)) (node (node (lf 3691241495) (lf 1035951066443415592) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 9150539929242110165056) (lf 12953575583) (lf 12953575583)) (node (lf 1603336999258325028) (lf 828753600833699860) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633)) (node (node (lf 6375596055) (lf 981884780365135924) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188648968) (lf 9150593984532266614870) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 202317723713584) (lf 792724797103849504) (lf 202317723713584) (lf 202317723713584)) (lf 1117009264881107028))) (node (node (node (lf 1409359877) (lf 9150449837458353291292) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1080990361923141684) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 101164196823048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326221)) (node (node (lf 1187979) (lf 918834384642424872) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 112157300195386) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 7969669056758351577100) (lf 15101305051) (lf 15101305051)) (lf 3391829)) (node (node (lf 5972877321) (lf 94565113954348) (lf 5972877321) (lf 5972877321)) (node (lf 5033746499) (lf 1008922871206674504) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 7969885233938512265236) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3489988619)) (node (node (lf 2885984291) (lf 7114014772) (lf 2885984291) (lf 2885984291)) (node (lf 14832738507) (lf 1103490769484300296) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 828753601907441700) (lf 811059) (lf 811059)) (lf 981870486713860124))) (node (node (node (lf 13221798021) (lf 8043735265026314502172) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1116992771199549494) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 7969741112153366380552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227941)) (node (node (lf 3288604689) (lf 136347495383080) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 1026940568519524410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913148743045081579550) (lf 828755799320117260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3473761)) (node (node (lf 120407060603027) (lf 1116987273641410604) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926090784102505085681668) (lf 1035951066443415624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712081637) (lf 828753600967917590) (lf 16712081637) (lf 16712081637)) (lf 9328607284)) (node (node (lf 55528894308389) (lf 117653516124212) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253)) (lf 8486276978811053899804))) (node (node (node (lf 79174032212100) (lf 8855446047466539712540) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 999900281473581064) (lf 53332287332425) (lf 53332287332425)) (lf 3211569)) (node (node (lf 14161240211) (lf 954875276826345512) (lf 14161240211) (lf 14161240211)) (node (lf 483381) (lf 918839882200711232) (lf 483381) (lf 483381)) (node (lf 15101321433) (lf 828747003763834900) (lf 15101321433) (lf 15101321433)) (lf 3457387)) (node (node (lf 86322065875085) (lf 8265105209906579554348) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 8043744303011894837332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 7969903249436533407766) (lf 15906676909) (lf 15906676909)) (lf 112159514787898)) (node (node (lf 88859811120685952352403462) (lf 1117004865827602484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698586323) (lf 7969624018563054534664) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7969786166841337839658) (lf 16577781943) (lf 16577781943)) (lf 819740897981153308)))) (node (node (node (node (lf 1204359) (lf 1080949679992553500) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 1080983764853276724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 6493929528659879837704) (lf 119311307415701) (lf 119311307415701)) (node (lf 15973728446) (lf 7969885260326791331908) (lf 15973728446) (lf 15973728446))) (node (node (lf 112710479126669) (lf 4832264232) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564863632) (lf 117653516124218) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 828743704692031500) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 118209782145171) (lf 1117024657037197352) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 6494019607249497178132) (lf 15369789605) (lf 15369789605)) (lf 3187075)) (node (node (lf 12819095703) (lf 100062672109620) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 8412724223781565628506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107185) (lf 107764488110112) (lf 132507192107185) (lf 132507192107185)) (lf 1026943869403299936))) (node (node (node (lf 2483134469) (lf 981870486714122268) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 1117024657037197364) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 999873890375434248) (lf 119311441748119) (lf 119311441748119)) (lf 3260687)) (node (node (lf 1302667) (lf 1035927976698888232) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 1008922871206674490) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 7231817308207136849932) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 5972959241) (lf 7896026213243641315372) (lf 5972959241) (lf 5972959241)) (node (lf 15235326147) (lf 1117009263874179144) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 738672804677025814) (lf 15504007335) (lf 15504007335)) (lf 9060286504)) (node (node (lf 11476967587) (lf 918839882200645684) (lf 11476967587) (lf 11476967587)) (node (lf 14832738501) (lf 1103489670777962516) (lf 14832738501) (lf 14832738501)) (node (lf 2007267) (lf 7969759141945038684196) (lf 2007267) (lf 2007267)) (lf 1116978477548240924))) (node (node (node (lf 319495) (lf 8855392004271011168284) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 963870381587365942) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 7969759126551875895304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 11879456905) (lf 963875879145439272) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 1026943867054456890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 891813890684928012) (lf 15101321431) (lf 15101321431)) (lf 3391845)) (node (node (lf 981870491076804746) (lf 8412580083304722071596) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 125351439925320) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882660) (lf 7969759134248457289750) (lf 16644882660) (lf 16644882660)) (lf 123154362794036)) (node (node (lf 125905692565667) (lf 126450682888244) (lf 125905692565667) (lf 125905692565667)) (node (lf 16174915729) (lf 1103500669249847366) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447)) (lf 864776894657495068))) (node (node (node (lf 9664798852) (lf 1116978477548781596) (lf 9664798852) (lf 9664798852)) (node (lf 62126769446957) (lf 8412697182392592056374) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 7969876220142187741192) (lf 5973385289) (lf 5973385289)) (lf 3506485)) (node (node (lf 5704491029) (lf 981901273039798312) (lf 5704491029) (lf 5704491029)) (node (lf 532525) (lf 1008911876090298432) (lf 532525) (lf 532525)) (node (lf 6913040483) (lf 738671705165398036) (lf 6913040483) (lf 6913040483)) (lf 3375473)) (node (node (lf 120956816408716) (lf 8412697176895033917484) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 963886875604074580) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 101165404782618) (lf 62129856929895) (lf 62129856929895)) (lf 126450682773515)) (node (node (lf 819750800901554310) (lf 1026937269984591924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430134467) (lf 666607513789169672) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 882806693846089776) (lf 25233924214) (lf 25233924214)) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 155659) (lf 8855256896282189807644) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 981902372551442484) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 7010429355525432049672) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 7969885249331675054128) (lf 16711884985) (lf 16711884985))) (node (node (lf 1155211) (lf 864785690750451752) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 918839882200645690) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901705) (lf 7969903241739952013320) (lf 8120901705) (lf 8120901705)) (lf 3391803)) (node (node (lf 85771907383428) (lf 981902372551442472) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 1116998268757803072) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 972858889278324756) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 8412724220483030745172) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 882806692369694746) (lf 16175194343) (lf 16175194343)) (lf 116557561364552))) (node (node (node (lf 1597579) (lf 7896071240443822080028) (lf 1597579) (lf 1597579)) (node (lf 95668988559498) (lf 1080987063388209204) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 7969669054559328321544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7969903275824812474438) (lf 3514795) (lf 3514795))) (node (node (lf 112711552966797) (lf 123151745187880) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 7114129466) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350227) (lf 7969660049559096819724) (lf 122610379350227) (lf 122610379350227)) (lf 3162443)) (node (node (lf 963870386419851398) (lf 918828887084269612) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624272048) (lf 954875276826345544) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369543845) (lf 882806691967041556) (lf 15369543845) (lf 15369543845)) (lf 85771235524636)) (node (node (lf 4362346525) (lf 112155286782004) (lf 4362346525) (lf 4362346525)) (node (lf 119860459298954) (lf 1103464381204840456) (lf 119860459298954) (lf 119860459298954)) (node (lf 16175177905) (lf 972885277557686304) (lf 16175177905) (lf 16175177905)) (lf 85765396955164))) (node (node (node (lf 11074084997) (lf 1116978477548503068) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 963870381587251254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 7231862342004387381256) (lf 135804250415255) (lf 135804250415255)) (lf 3490073)) (node (node (lf 783713206245867654) (lf 116553870164008) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 101717107859607) (lf 1008923970718318650) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 101164465258508) (lf 14832738461) (lf 14832738461)) (lf 3440987)) (node (node (lf 1269787) (lf 954857684640153644) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1117010363385823304) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 999881586956828694) (lf 16577781927) (lf 16577781927)) (lf 125353386082344)) (node (node (lf 15235080355) (lf 1026926274868150324) (lf 15235080355) (lf 15235080355)) (node (lf 121509793800333) (lf 1103500666028621846) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603)) (lf 774704902646890524))) (node (node (node (lf 1630343) (lf 8486466129995403804700) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 1080963973643829302) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 7969786148149640167432) (lf 5973401685) (lf 5973401685)) (lf 3457321)) (node (node (lf 10403094675) (lf 112155286896680) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1035953265466703930) (lf 16644513974) (lf 16644513974)) (node (lf 14967070879) (lf 828744804740546580) (lf 14967070879) (lf 14967070879)) (lf 3359079)) (node (node (lf 2214830107) (lf 963864884029227052) (lf 2214830107) (lf 2214830107)) (node (lf 1026932878448541828) (lf 8855392030659290234956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 972878684648833046) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9329000500)) (node (node (lf 125355399856260) (lf 963882476215304244) (lf 125355399856260) (lf 125355399856260)) (node (lf 131956429389968) (lf 630578716770140168) (lf 131956429389968) (lf 131956429389968)) (node (lf 16712130791) (lf 1071957877524906022) (lf 16712130791) (lf 16712130791)) (lf 981870486713958428)))) (node (node (node (node (lf 548883) (lf 918820090991296540) (lf 548883) (lf 548883)) (node (lf 1333088032240467976) (lf 117654858416180) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1531272257522401300) (lf 7969660047360073564168) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 972885284000301124) (lf 1941725) (lf 1941725))) (node (node (lf 1155085) (lf 1035922479140667432) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1026926274868150330) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 5534689831825006821388) (lf 136904298930389) (lf 136904298930389)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 1026940568519524392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 7896161332227578953792) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 6493992585651732906004) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 4228112411) (lf 918834384642424884) (lf 4228112411) (lf 4228112411)) (node (lf 1477229061188665412) (lf 8855419057754612645974) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1974385) (lf 792723697592205344) (lf 1974385) (lf 1974385)) (lf 9329000520))) (node (node (node (lf 7158066364012550996100) (lf 8486367050803601473564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1080989262411497524) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 738665108095631368) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8781623067663315697738) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980976582794) (lf 131948911951912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187605) (lf 963882476215304250) (lf 3557187605) (lf 3557187605)) (node (lf 999920078253801626) (lf 6272568601973985820684) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457357)) (node (node (lf 5972877333) (lf 1008900880973856812) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 1117004865827602504) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7453367392674450538516) (lf 61029808136231) (lf 61029808136231)) (lf 94567060045864)) (node (node (lf 6510092321) (lf 123151745237044) (lf 6510092321) (lf 6510092321)) (node (lf 182524098199620) (lf 1103478674856214536) (lf 182524098199620) (lf 182524098199620)) (node (lf 974931) (lf 972886377069330464) (lf 974931) (lf 974931)) (lf 85766739132444))) (node (node (node (lf 13221601413) (lf 8486421093999130017820) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1035927976698921014) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 828753600028393480) (lf 122609976533143) (lf 122609976533143)) (lf 3293467)) (node (node (lf 3288473613) (lf 126450682773544) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1080981565829988410) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 828752500785184780) (lf 52232909938767) (lf 52232909938767)) (lf 3342687)) (node (node (lf 85232590957989897477251082) (lf 1035922479140782124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 119853881704520) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128805) (lf 828752501456273430) (lf 16175128805) (lf 16175128805)) (lf 136348770959400)) (node (node (lf 1351717) (lf 1116998268757737524) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1103489671985922086) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 828755801064947750) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 8043555121041219354652))) (node (node (node (lf 4899282953) (lf 8855419025868775440412) (lf 4899282953) (lf 4899282953)) (node (lf 12819226791) (lf 8043735279319965663286) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 891813890416492552) (lf 66526426882121) (lf 66526426882121)) (lf 3260715)) (node (node (lf 12013723795) (lf 125351037042728) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1117019159478976570) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 8191029990041315360788) (lf 193520556818520) (lf 193520556818520)) (lf 3359083)) (node (node (lf 2214830101) (lf 9150503889449974857772) (lf 2214830101) (lf 2214830101)) (node (lf 1630279) (lf 8412697194487219961932) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 8191237156723686408214) (lf 16175177933) (lf 16175177933)) (lf 105562444922938)) (node (node (lf 88858040197222780681601030) (lf 1035940071326974004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 828739306377019400) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 7969885243834116915238) (lf 2023639) (lf 2023639)) (lf 85769020932124)))) (node (node (node (node (lf 1204357) (lf 1008892084880883740) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1026940568519524404) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 675614713043927048) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 972886383511928902) (lf 16510730462) (lf 16510730462))) (node (node (lf 81000834017446539126980612) (lf 100059182432296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564880044) (lf 1116998268757737530) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136354006221012) (lf 6124985642184786214924) (lf 136354006221012) (lf 136354006221012)) (lf 3162439)) (node (node (lf 5838725143) (lf 1035953265466703912) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 8043744292016778559552) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 7231871355800711905300) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 10671579287) (lf 1008906378532012084) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 9150611998930776129622) (lf 1663051) (lf 1663051)) (node (lf 24696987696) (lf 101166210138144) (lf 24696987696) (lf 24696987696)) (lf 1008923973335646294))) (node (node (node (lf 2483101701) (lf 918820090991411228) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 1117019159478976564) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511405016791359471638) (lf 882780298318970888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383)) (node (node (lf 1187975) (lf 981884780365135912) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1117004865827602490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 6051225687487578062860) (lf 14832853205) (lf 14832853205)) (lf 3424597)) (node (node (lf 2214764553) (lf 1080958476085526572) (lf 2214764553) (lf 2214764553)) (node (lf 13356277955) (lf 1026937269984591944) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012120989734) (lf 8191246162823429537812) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 100064618266664)) (node (node (lf 6644080675) (lf 131948912001076) (lf 6644080675) (lf 6644080675)) (node (lf 15906480331) (lf 1103500665089097736) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 7305658340891777351716) (lf 679987) (lf 679987)) (lf 1008892084880736284))) (node (node (node (lf 1105927) (lf 8412670146501176623132) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 8043645207327418089526) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 8191102041038283653128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 9731940489) (lf 105557948629032) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1035947767908483130) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 7969759128750899150860) (lf 123710025195735) (lf 123710025195735)) (lf 3490145)) (node (node (lf 711654513434574986) (lf 864785691287486508) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681079912863791333380) (lf 123152416637000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355549855972) (lf 7231871356900223533078) (lf 136355549855972) (lf 136355549855972)) (lf 9060286516)) (node (node (lf 55528894341157) (lf 119852807815220) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 134704671424600) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543)) (lf 8855211860285916020764))) (node (node (node (lf 79174032212100) (lf 9150593952646429409308) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688745) (lf 8412679167994082541622) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769429) (lf 1071957875511640072) (lf 66526963769429) (lf 66526963769429)) (lf 3260721)) (node (node (lf 7748434236364146507923) (lf 1026932871938015272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483373) (lf 954868679756546112) (lf 483373) (lf 483373)) (node (lf 15101305049) (lf 7231817312605183361044) (lf 15101305049) (lf 15101305049)) (lf 3285391)) (node (node (lf 121506572181645) (lf 8412679162496524402732) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 8265105231896812109908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 8191327228716233981974) (lf 15906480301) (lf 15906480301)) (lf 117657073008698)) (node (node (lf 127005338427555) (lf 963886874261880884) (lf 127005338427555) (lf 127005338427555)) (node (lf 14295916739) (lf 8190984947447971807240) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 891813892698193962) (lf 16577650871) (lf 16577650871)) (lf 819740898920677404)))) (node (node (node (node (lf 1335431) (lf 1116978477548388380) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 1117012562409111604) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510330671253) (lf 828744803935240200) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 112155286732840) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 119852807815226) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 118209782210711) (lf 819749693805723692) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681061) (lf 7231889370199221420052) (lf 130307497681061) (lf 130307497681061)) (lf 3219847)) (node (node (lf 14966579351) (lf 1080963973643681844) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385855918090) (lf 1026943867457142880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1974511) (lf 108863999754272) (lf 1974511) (lf 1974511)) (lf 1035951068658057312))) (node (node (node (lf 4630618117) (lf 1008892084880998428) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 864791188308705334) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 6125057697579801018376) (lf 122610110881991) (lf 122610110881991)) (lf 3293455)) (node (node (lf 1433739) (lf 100062672109608) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 116555346772026) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7305604284502109274124) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 1261056276323024916) (lf 8412535047308448284716) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13624729795) (lf 981902372551442504) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 101165136347158) (lf 16577847527) (lf 16577847527)) (lf 116557292929064)) (node (node (lf 12013838499) (lf 954868679756480564) (lf 12013838499) (lf 12013838499)) (node (lf 15906480325) (lf 1103490770289606676) (lf 15906480325) (lf 15906480325)) (node (lf 2007251) (lf 828759099465662500) (lf 2007251) (lf 2007251)) (lf 774704901304713244))) (node (node (node (lf 581639) (lf 9150539909450900865052) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 981884780365283382) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 8191120055436793167880) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 1187977) (lf 981890277923356712) (lf 1187977) (lf 1187977)) (node (lf 136902151184567) (lf 1035951066443415610) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162911) (lf 7969876222341210996748) (lf 123710025162911) (lf 123710025162911)) (lf 3424613)) (node (node (lf 981871590588432522) (lf 864785693569187884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1117018059967332424) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644964582) (lf 7231916392896497319958) (lf 16644964582) (lf 16644964582)) (lf 123154631229492)) (node (node (lf 125905692565637) (lf 7114129460) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079569) (lf 1103503967784779846) (lf 16175079569) (lf 16175079569)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679)) (lf 85766739230748))) (node (node (node (lf 106507) (lf 9150666010240467468316) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 8855419040162426601526) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901717) (lf 8191237149027105013768) (lf 8120901717) (lf 8120901717)) (lf 3522869)) (node (node (lf 5704687637) (lf 1008922871206674472) (lf 5704687637) (lf 5704687637)) (node (lf 532509) (lf 1026926274868215872) (lf 532509) (lf 532509)) (node (lf 7181475939) (lf 747678904554356756) (lf 7181475939) (lf 7181475939)) (lf 3408241)) (node (node (lf 990878240020267148) (lf 8855419034664868462636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117661100425350) (lf 9150548947436481200212) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856929871) (lf 882790193923620890) (lf 62129856929871) (lf 62129856929871)) (lf 9329000506)) (node (node (lf 1035923583015338118) (lf 1035944469373550644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 6051198663690790535176) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161176) (lf 891813893100847152) (lf 206716307161176) (lf 206716307161176)) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 286731) (lf 9150404801462079504412) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1008923970718318644) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 7231790284410349322248) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 7969903263730184568880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269899) (lf 94562832187432) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 954868679756480570) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622509781) (lf 8191264170624869285896) (lf 123709622509781) (lf 123709622509781)) (lf 3211583)) (node (node (lf 954848892909928580) (lf 1008923970718318632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 7822338327135587500096) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 999880487445200916) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 4228128799) (lf 100059450884148) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 891813891624452122) (lf 16175194287) (lf 16175194287)) (lf 117656804573256))) (node (node (node (lf 1335443) (lf 8043645193033766928412) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1117015860944044084) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 8191029983444245594120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761))) (node (node (lf 6346382602072256233604) (lf 125351036878888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 131948912115770) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 8191020978444014092300) (lf 122610245066907) (lf 122610245066907)) (lf 3195211)) (node (node (lf 7896026205551422750854) (lf 954857684640104492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953567416) (lf 981896874993221704) (lf 12953567416) (lf 12953567416)) (node (lf 130307497435301) (lf 891813891221798932) (lf 130307497435301) (lf 130307497435301)) (lf 85771235573788)) (node (node (lf 6509830173) (lf 116553870164020) (lf 6509830173) (lf 6509830173)) (node (lf 119860392116362) (lf 134699301470216) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177905) (lf 999906875724562464) (lf 16175177905) (lf 16175177905)) (lf 819740897712603164))) (node (node (node (lf 13221568645) (lf 7822338307344378200092) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 981884780365168694) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (lf 3522841)) (node (node (lf 1187857) (lf 117653516009512) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1026938369496236090) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265136760400524181660) (lf 882782497342226444) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3473755)) (node (node (lf 50031738724379) (lf 981879282807029804) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1008926169741606984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 6125057705276382412822) (lf 15503777959) (lf 15503777959)) (lf 126452897726504)) (node (node (lf 12013887651) (lf 1035933474257109044) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 16443179040) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 972878685588357156) (lf 1859795) (lf 1859795)) (lf 7527046286976412385308))) (node (node (node (lf 1122313) (lf 8855401011470265925660) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1116992771199664182) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 8191147077034557440008) (lf 53332287348809) (lf 53332287348809)) (lf 3522857)) (node (node (lf 12013707411) (lf 116553870278696) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 125351439925306) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967038111) (lf 7231799298206673846292) (lf 14967038111) (lf 14967038111)) (lf 3408231)) (node (node (lf 15944730714125) (lf 1008900880974020652) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 9150539935839179931724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 7305793441184017317910) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 131950724382772)) (node (node (lf 1026915284114751620) (lf 981896874993221684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16107962512) (lf 6051162634893771505672) (lf 16107962512) (lf 16107962512)) (node (lf 16712130775) (lf 7305793449980110340134) (lf 16712130775) (lf 16712130775)) (lf 1008892084880834588)))) (node (node (node (node (lf 548899) (lf 954848888547131420) (lf 548899) (lf 548899)) (node (lf 1333091880732508168) (lf 1080981565829988404) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 119311307530437) (lf 8191020976244990836744) (lf 119311307530437) (lf 119311307530437)) (node (lf 16376496348) (lf 999906881764573252) (lf 16376496348) (lf 16376496348))) (node (node (lf 42334217805837) (lf 94565113888808) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 1035933474257109050) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867454570708) (lf 5682263784414951669772) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3195205)) (node (node (lf 116558702747780) (lf 1117012562409111592) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 195719848542276) (lf 7969732111551181389844) (lf 195719848542276) (lf 195719848542276)) (lf 3375481)) (node (node (lf 6375596059) (lf 954863182198259764) (lf 6375596059) (lf 6375596059)) (node (lf 12101460469257547055112) (lf 9150566962934502342742) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 24696987758) (lf 101166075904032) (lf 24696987758) (lf 24696987758)) (lf 1008918475777507404))) (node (node (node (lf 1089541) (lf 864776897476165660) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1117018059967332404) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 747672307484590088) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 647199) (lf 136347495333928) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 981896874993221690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 6493929530858903093260) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490125)) (node (node (lf 2214780937) (lf 1026915279751774252) (lf 2214780937) (lf 2214780937)) (node (lf 4765294659) (lf 963886874261880904) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7969876226739257507860) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3489988615)) (node (node (lf 87046201075363972919820304) (lf 125351036928052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 182524098150412) (lf 134702523547656) (lf 182524098150412) (lf 182524098150412)) (node (lf 974899) (lf 999907975236206624) (lf 974899) (lf 974899)) (lf 918820090991149084))) (node (node (node (lf 11074183301) (lf 918820093004709916) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 100062672142390) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 7231871349203642138632) (lf 135804653068439) (lf 135804653068439)) (lf 3277089)) (node (node (lf 2214731785) (lf 7114014760) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 1117010363385823290) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756454942) (lf 7969732107153134878732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408225)) (node (node (lf 85232590957989897410068490) (lf 94565114003500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 1117012562409111624) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 7969732112650693017622) (lf 16711999717) (lf 16711999717)) (lf 94567328546860)) (node (node (lf 29140078370853) (lf 112155286896692) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731147) (lf 1103490771497566246) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7231889380094826070054) (lf 2040053) (lf 2040053)) (lf 8264916049926136627228))) (node (node (node (lf 79791760605864921497911300) (lf 8412724189696705167388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 8855392018564662329398) (lf 16040452263) (lf 16040452263)) (node (lf 5973401673) (lf 909828288926007304) (lf 5973401673) (lf 5973401673)) (lf 3309867)) (node (node (lf 14161207443) (lf 7114129448) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 136347495776314) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556769312) (lf 6051225691885624573972) (lf 193520556769312) (lf 193520556769312)) (lf 3391851)) (node (node (lf 2214830093) (lf 7896161321232462676012) (lf 2214830093) (lf 2214830093)) (node (lf 56630151028807) (lf 8412724216084984234060) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 7969885235038023893014) (lf 16175177901) (lf 16175177901)) (lf 9060286522)) (node (node (lf 88859811084653856798556166) (lf 112157300195380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 7231754255613330292744) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 7969903258232626429990) (lf 2023607) (lf 2023607)) (lf 1080949679992504348)))) (node (node (node (node (lf 1335429) (lf 1026906483658801180) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 1035947767908483124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237829) (lf 6051207670890045292552) (lf 121510599237829) (lf 121510599237829)) (node (lf 16510730430) (lf 999907981276201030) (lf 16510730430) (lf 16510730430))) (node (node (lf 86321394720901) (lf 3892740136) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080961229026328720) (lf 112155286896698) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354476007638) (lf 6272559594774731063308) (lf 136354476007638) (lf 136354476007638)) (lf 3211591)) (node (node (lf 5838921751) (lf 1117018059967332392) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 8265123235300205346880) (lf 12819292319) (lf 12819292319)) (node (lf 195719848296484) (lf 7305658332095684329492) (lf 195719848296484) (lf 195719848296484)) (lf 3473785)) (node (node (lf 12819095707) (lf 1026920777309929524) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 9150621006130030886998) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194349) (lf 882796790993436704) (lf 16175194349) (lf 16175194349)) (lf 1026938371845161046))) (node (node (node (lf 4630585349) (lf 954848888547246108) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 131948912394292) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 891787497707929608) (lf 122610110882003) (lf 122610110882003)) (lf 3211535)) (node (node (lf 1302673) (lf 1008906378532012072) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 963886874261880890) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853197) (lf 6125012663782550487052) (lf 14832853197) (lf 14832853197)) (lf 3473749)) (node (node (lf 5972959253) (lf 1116987273641361452) (lf 5972959253) (lf 5972959253)) (node (lf 13624713411) (lf 116555346772040) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 8191327227616722354196) (lf 16040911075) (lf 16040911075)) (lf 9060171816)) (node (node (lf 2886000675) (lf 136347495383092) (lf 2886000675) (lf 2886000675)) (node (lf 13758980237) (lf 1103503963624030216) (lf 13758980237) (lf 13758980237)) (node (lf 1666396739890462770) (lf 7969741127546529169444) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026906483658653724))) (node (node (node (lf 73735) (lf 8486457122796149047324) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 8855301946572114755638) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 6494019600652427411464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 11879456909) (lf 918839882200645672) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1080983764853276730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 828759097855049740) (lf 15101321435) (lf 15101321435)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 7822284272944942678060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 1117015860944044104) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549855972) (lf 7969741119849947774998) (lf 136355549855972) (lf 136355549855972)) (lf 9328721972)) (node (node (lf 88253503491431971867082756) (lf 123151745351732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16175079629) (lf 1103490773510832196) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 7969786164642314584102) (lf 8121147495) (lf 8121147495)) (lf 819740897712701468))) (node (node (node (lf 9195012228) (lf 8855473069064303984668) (lf 9195012228) (lf 9195012228)) (node (lf 35737416605737) (lf 8486466144289054965814) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 7305793433487435923464) (lf 6510288981) (lf 6510288981)) (lf 3391797)) (node (node (lf 1220629) (lf 1035940071326973992) (lf 1220629) (lf 1220629)) (node (lf 483357) (lf 963875879145504832) (lf 483357) (lf 483357)) (node (lf 123709958095064) (lf 7305604288900155785236) (lf 123709958095064) (lf 123709958095064)) (lf 3309935)) (node (node (lf 86321998758028) (lf 8486466138791496826924) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 8412679184486756958292) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080994217999302828) (lf 738675003700281370) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 119856096297018)) (node (node (lf 127005875298467) (lf 981901273039798324) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 5534689829625983565832) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 972878685991010346) (lf 2039929) (lf 2039929)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1597575) (lf 864776895194464284) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 1026943867054456884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 7231799291609604079624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 7969903274725300846660) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 116553870114856) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 123151745351738) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408201)) (node (node (lf 819742003734659206) (lf 94561892728876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362477601) (lf 9150593972437638709312) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 7231916391796985692180) (lf 125909316706469) (lf 125909316706469)) (lf 3416479)) (node (node (lf 14966841503) (lf 1116992771199516724) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 1117018059967381604) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 111063023042592) (lf 16175194289) (lf 16175194289)) (lf 1117015861950873696))) (node (node (node (lf 4630814725) (lf 1035913683047874588) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 100060390441014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 6272631650169745866760) (lf 122610110881943) (lf 122610110881943)) (lf 3326223)) (node (node (lf 1302663) (lf 105557411708968) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1080980466318344250) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 7969687071156861091852) (lf 15101304989) (lf 15101304989)) (lf 3424599)) (node (node (lf 1261056275651919880) (lf 9150404810258172526636) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14161600707) (lf 1008923970718318664) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 882787994900365334) (lf 16040911047) (lf 16040911047)) (lf 117656804573224)) (node (node (lf 15235063971) (lf 963875879145439284) (lf 15235063971) (lf 15235063971)) (node (lf 13758931085) (lf 1103500665894404116) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219)) (lf 6715389547731715719196))) (node (node (node (lf 1122439) (lf 8043744272225569259548) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1008906378532159542) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 828759097586614280) (lf 53332287348821) (lf 53332287348821)) (lf 3326247)) (node (node (lf 1450129) (lf 1008911876090232872) (lf 1450129) (lf 1450129)) (node (lf 12886417590) (lf 123152416636986) (lf 12886417590) (lf 12886417590)) (node (lf 15101321375) (lf 7969885229540465754124) (lf 15101321375) (lf 15101321375)) (lf 3457381)) (node (node (lf 1286173) (lf 9150449846254446313516) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 126450951569480) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644964580) (lf 7969786155846221561878) (lf 16644964580) (lf 16644964580)) (lf 125353654517812)) (node (node (lf 94569074278532) (lf 131948912115764) (lf 94569074278532) (lf 94569074278532)) (node (lf 16107962572) (lf 5460866824533992112136) (lf 16107962572) (lf 16107962572)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647)) (lf 918820090991247388))) (node (node (node (lf 221195) (lf 94561490010152) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 9150620988537844842550) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 7453376393276635529224) (lf 66526963769417) (lf 66526963769417)) (lf 3359031)) (node (node (lf 46732801187861) (lf 1026937269984591912) (lf 46732801187861) (lf 46732801187861)) (node (lf 434221) (lf 1035933474257174592) (lf 434221) (lf 434221)) (node (lf 7181492323) (lf 101165002129428) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 120956816359564) (lf 8412724198492798189612) (lf 120956816359564) (lf 120956816359564)) (node (lf 126457193447558) (lf 8412697198885266473044) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856929839) (lf 891797393312579610) (lf 62129856929839) (lf 62129856929839)) (lf 1080969472745799744)) (node (node (lf 1035927981061849222) (lf 116555346772020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569923) (lf 6124985639985762959368) (lf 14698569923) (lf 14698569923)) (node (lf 25233924184) (lf 972878686393663536) (lf 25233924184) (lf 25233924184)) (lf 8264961085922410414108))))))
set_option maxRecDepth 524288 in
private def p27516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9638d8f108d1b1c6c352467d8d1a19f2333c68d0ccd191e34686468dab1b5c36a46b98dae1ae2357c6d70d5d1a8e36b86a28de71c0c37946eb8e061baa356c7030d591a8638186a08dbf1c0c36f46f58e421c12376c7210dd91b9639086e48d171a2c37c46cd8d161b32349c68b0d251b2e36586f68d931bd4364464f8dea193a347c71d0d1d194638e86508b6f1c2c2db47058e0a16da75bc05b1d6d3a962f38ea49cdb013c73640ab810a02aa0fdc06303f50e8e04583a283ff018c0ff41fd80c607f2100c063040108960448224843f022410f422181120882111c089044510862e98420823f018408f412580c20492093c061024d02a604280a8814f021405340ad810a02b2091c0610245048603081208a53174429444278ba6109a211c5d30845107e2e9841e884b174c21246078b9e181a71cc0871c71055e043815682ab021c0aa415b810e056a1c0c06507013bce0448ef28cd30cf41be420380c6080a10cc6690431196e030865a9e6315c43074ed38aea0902344c24f01a60c7413f466b9da619aa1bfc01b00520dfa266c4cd0d120c221c1c0650705209e41382f110253cbe03e80cd045e00ec0484f2d83a6390a722c01700e518ee0448e44816318ec05840758082017c03a4079816e02fc03c4071803a005c0384f2b8c3e0252794c0db1e4f017c03c407b808e01ea792c6950c4d3c4e0318f129e471c1c373465d8cba02c275bc2531d6d3c8606f8f1c9e1f037c7874f1f8d2e1a9e38e86a69e3b022412f80c4874b022c1d2463580ae02c431a871b0c4e01bc0008eb89e370a3c0624f1781be3c5a78cc0d71e2f018c13080c49e2b037c06243a78116089401583a68c7302c431c862b00dd3c4e2a383808c7f18fc0584f118c6a02c2787c5a907cd3ae675c81ee8d131a2405847078e3e1c1c2db4f0d809e041232ec65d03e11a2631d86f50d1119be365866e9d8b02247624f0b80c2067421f81208d231c343484f098376090a783c0e31d753c1619482e88d3b1a2c34e4f0386423c062cf82989d830bcc405461f8c3e02c231bc6370161052e17680b11d82052a775c0891dd53b360dc8ecc9dff038c030819b023d085e17682169dfb0fb42034efb8102085a77cc2f913453b9e1788b0095233b9c5484ef19de226ca77bc2f513653bd6179894e9de7097c1124ef185e22722777c2f305f22a42342c71f0d093bb62d4829890330bcc40c4eeb8382099c112485990b227fc07d87ec90b303e407e88588ccb1c0c3324ee985ca0c9a773c2f313911b0e38f86c29dcb122c27b47138e2a1c4a31ec63d01611ace38f86b29cc30bcc46746698cd2398413f4ee3802601ca770c88305e621fa76dc2f30f813aee030819b1d75011602280729d67017c06e80788cb31c3432c462b8e1a18aa03bc05f008601da320c0590162190408c462f8e3a18ba140ceb305013afe2db8ebf0db13b3e38e866a8cbb3b3c32c465580b63b6a310c18302c602c4049861f8c6a1c6c316461d8d3a02c4310863e8007195432e861d0c3e189c34d80029dbf18e40584003800601ba34cc70d0d313b7632e86cb0d353b6e0db81ee9db30ccc21783789daf011422c4ed5812209fc3178ed38e3a19ca768c08b018919063208ecf8e1a18e2001c00306e93b361368063058207ea325c6f50c953b2e0e98b909d931c6c32a46498e3a1922763c243048e02241348ec58376089234ac71b0d293b0e0588ec18c921c7431b4159810e056232dc0e3023d190e32186f50cb53afe390870483d302240f44ebd8c3e1972377c71f0ddd3aee161811e9d731974058861f0c7907a6134822083c3078400b81e882bb021c0ae4eb7836e07b20aec0eb02b93ad613f8eb3816219c438d86349d63018c13681b903f51c0620d810a8c47188c3804eaf803200ac0ef4ead808e01ca03ac0d500e93aae043815c9d53393c22b4ea78b0a185a752c5d30912181a0e2c1c3038a1732740c4c51d01189635c85fd0c4a1c62751c5d70bf13a8638886778e3e19da74fc5e90b9e0b743034e9d837a00b274dc6b5081119fe390867e9d330fb42044e97896e183a74ac117056d3a4e14f81eb05691c2638485b68d6b1c5435a4e918bc6185a322c6250c893a3e036846f18493a3602781e29d171ac4360c7210d813a2625085b70d8a1c543844e878d621af639086bc9d0b0ca4148c291051203122cbc5970c1d3a0e01380290a153a0604d817a9cff17842358117086539f62dd8e469cf717e473cc4ed1cef1c4c38a86d09ceb1184739c3eb080d39c600a802906c539be66e822f1c05111e226844701e939b607381049cd7022c19e83a69cd3038c0824e678a721732732c105004e0792731c2810caa398638d86709cbf01941bf8e5d8a72150c2e641bd837a06fc2e64e5b80ca0dfa1bec06506f9396604583a69caf181424c4e558aea183a729c5cf0bc6181a22cc05f00e90e8604583a088a711642e184529ca313c43074e4d81160cdc7264e4f80ca0cd41bf407380be03740394e4d87620e82725c5751c9316f4723c4c50c1d391613582208acf0e5c2b34e438bf61444720c7110db71c7c36d4e3f8b7a15d471ec4bd0c1d38ee1cb84a29c7303cc0ab4e3788fe17fa71ac5db0bf920c641882f105fa206a418c83105ee2a4a719c3f507ee00b2101c1c104ce080a718c4cb07de127a717c3710719) (q (ReplayFast.packedGroup 6 0x420e2f7830f0c3142061fc84a91fbe116a83fc34d0a1d3a8683f86df0a2216ac2d985fb1d420aba83fc6790e2e0abc2d785faa0fb11cc83dc34f1fad41e637e8594a0ef183483ac17b02f2012405546af89f6143c1d686af0dc10dae27e836b0ac541ce27e86d90dda158a838c57b09fe158a837c575014a090a70cce1118ea0e1c70c506d989a376c1c38ddc8ea71b5c37f475181ee0aba3a7c74f0ea61d423bbd02b0eed3a9e2f58ea699a708bc6694f2383d63c8a835c08b010e12e425650698b3a0f9a833c2a90b99181e24586068e9f0bd43a750658af2186a831c6b9080d418604280210026021c085817ca0bf15ac3074cf399fe33cc0b18c9aa09f12cc827474f85e61d3a82ec0850026022401181e50489416e0428089048608fc2b99030a0b31b7c33c5035810a02241469034a0af1834121504d810a021c826475385fe1d4a82ac4bb090e3f2a829ccfb02c6324a828c4fd0a21413e045808709ae12b2826c4bf02f51c963908724a09715cc0f25049872e158a823c397093d411623b8e98a07b12242e783f10bce397c22b502b8116021c25a903c8e4b40ac3928726a0570bdc8154e958bc23a52821c3eb08ca1022219c5e1022e119407d84331d0e1022820c3970ad140fe33e86ba8e4302140108013010e1c840bb503d87e612ba81dc60d02f540e6009802303bd40de29b85cca06b15bc12150338dbe143a818c01300460792817c4db09ed1c9617987248c0f179c303459384e6164a816c0bd01660a5a815c3010ea5332e0b38cca8c3b18741b9502984ce07040fe502784c2408a47fc04d0155239e47f88f3069a239a812c1c703921732811c1b903f9408606f83e4a03f0f3c199852d06f140762968376a0370e8c72c84b71fc9406604183cd0d49405e06680d317c940560cb8154a02716a41f1500980c24022808c4fd0a2938b60298e2ca01f188c38b500d994a04cc646500b85be181a804c06508a50e6624e8398a00f013c085500584c60c62801c08904d20312800c3c31fb53ffe029852503c93ff6029802c9df7141c2f985cc813b0a2c2ba809d048519ae125827f0cd63bea7fdc19501d6049a7fcc19704d20c627fbc4ed0d9e1b443598713081216b42fc429b81ae02aa14ac29b01720a527fac4c5014a05fa7f9cf5706553fc617f89489fdf203c17e8a869fdb13ec2884feb87d6117c2044fe98976183a7f3c4bb083d3f961fc84aa821f03940aa4109821e00540844fe387e6107a7f0c48d1fb13f7e19e8e5a9fbb15bc2ac436b8a1e1b5c378436186c200641b54fdb81b202aa7ecc4b507e610827ebc6b30db6143c2d884069fab17443074fd387e610927e8c35b08493f3e2fa845a9f9b0fc42114fcb87e210827e4c35b0a513f1e36784ec9d373a6c3624fc58e2217f27e1c1ad09dd3f06282850300593efe23a84091f7b03dc0bf4fbb87e612a278dc2871e353ee62c38fb09f6f161c062477b851a0ca23b0c76105e61dea7dac6ad0d8d3ece2fc87130de13ec61ee80c48d37016c34d86991d7a3b7c00381ee9f5f00540ef4fad898a3a04062808502f53eae19a837c9e473c8c2984fa9809a02a2184c2ed06113e9e02781e49f4b18bc34b4f2586ea3c940374fa382d602427d0c5d103c93e7e25f817e9c03380c702838b1c01380e1c383891c053e7613183211dd9010602080a89f3709942d0858a9f330fe42544f97832a03ac0aa4f958aea0f2271cc4a71c713e4e2f6861680f7036c03d4f91832a047a7c7c3f9096613542544f8d866a3e2e226837c9f1305540ac80f309513e1e2ba8f8589ea183a780c2651e013d3e2218f4e9f07142c2e64f8189823dfe2e9860e9efb02140be4f7b8986183a7bcc5ef0c293dde1a0833f0b99052e040825502953dd619c83629ee71ba4362849e9ee30fb424f4f6f8cb207b27b6c2650c2d3bb606f8eec9ed717b426d86189ed3013c7344f67833a047a7b2c01508b13d8e0cd826306420b0c18c429384ca0a4a7b0c2650b3e0a5a7afc5a70c1d3d760cf83189eb715b43074f598ade09127abc263033e3c527aac32f06e53d4e21481209ea314ac72d4f4f824200a41be4e2d86720d9a167c2cf05961732715ce2d07aa38aa7a6c51b0b993d2e26084209e9306f40f24f478b46183a7a2c0d902ea0f040544f4380560d927a0c5cf0c1d3cde79b83189e7f10fc0924f3d847a183a79dc4c10c1d3ce618c85ed1e6f09c430a4f358bda1852799c52506cd1b06360849e9e5703641df80aa9e230cd41b34219810208a40d9821886730cec19c85cc9db30c641388ed58bda136c30a4eb980861162732c24d040a1c7a390c10b098605ea38fc0cd007608bc386471d8696101a38dc44307011c56302855c85b317d416942d185a2171416c421984960862386c07d1da91c2e03e8f2a8e13016c75c465d80b61972310c0cb0c41000e02e8002842f020410b4705879a3b62381c04f1cc91be60328f148def013c0ef406f80ae01ba0f6c05b03d9025603e8094829f01fc0a7437580ba0dd2048c07d01210e6e041839a86e701741b9437980ba0de21bbc05d06ed053603f814c83e7016c0f941ef80b607ba0f8c05b03e1046602c81188733020c1cc439d81060e72049c07d0125086e040821a8dd31c5438446dd8e2a1ba235fc7150d7d1a0e38a86828daf1c5436e46ab8e3e1aaa329c70d0ca5) (ReplayFast.packedGroup 6 0x34b46f54bbb89021c8c05a806500c637b41f385a9177638123c1c5f10f0534b61f090a91b51347679d84989a2b1c8c05a8d1507ce0f8468e845d08fe11cc23387930f32347e2608fca9a3b018c0328d170b5234845ddc209177534561c3818b8502062a5ddc74b0f0339e42ff4281803e00442e985d106ce2eea0c5c0b507c20f9c2d490ab00c6433468a8d311a3e0344104818b21a234b20c5c0631a2a14b412d83d300c2339c05a83e107520f9c2c690a9018202fc02a801b003a020c19987810ac2347410f82270502183c85a818b098a055c67a50d187663d1a867cc91030a3232866c3bb1e8d432e6b0812f1b353fde7a383e69e67007c0088f328e7b1d2c7fb873c9aff14948574cbd997a35fc0b38cc8997b05ac0b08cbc9a8301940308d410256340a7e8c3f109823f42864c3f309d1431e3918498a18b007c008856d0ad60d92861c40f091d430605f801b1c8e055a85ec5ed0f0530a625a860e97c72f8c5fd8bdf02c62fe25f1cbe317ca059c6144be382d605845f150b984b6093463a859f18bd000600780011e493e9627d850e9bab0a341954d3d80c2017c69e476f85e61dba6dacfa50125351e00f80110a420d9a645c5730c1d1e5e07e840c8eb30a7c3cb4747885a351a39ccdb50416375239ac205040e3192398c06500be322c2968c808e47430439a85e30e46030402f8011003a07943ac874721721cc461c8739040a3bb46324731840e1cc285cc06100be35166a78c49025e36423adc209027234323a3c75b0e8d1e2e60d812d18011d6e2f1878a8eb3004400e81e5003642f485c8d4502161e0c3ac846b0e861d6c0e9879aa17b018c030805f21851cd62f1872300c6018402f8735217a430e6298d999aae04bc6cc50c1816a430285ec01b00221e1c3c1810b2173018c030805f2172306409c8ce2a173018c02f8133025a2ffa6a2c06300c2017c6a2479789f63fb42ef8ebe8eb3004400e81e500c6018402f873f0eb21e5c0e98d45987a04cc6a347358e46178c39a87470f171e0c3c3c78b0f2a12043c3478b88d611bc3c5478380ca01841f884568e8f1d1c23d84770f151d1e3c884810f051cd685c82dd0e4602d4030805f002200746a28c25217a1cd43a38c65040a31240f290c18aa60f9a85ec06100be3094032801b0022179c22b83f10216303485dc129187135166a287230b9e02fc85e90bb00ca018400d80110bce115c1f8810b19d6018485fc1351a8542f6032806100360044095812f217a179c22b83f10216341285ec5cf017e42ee85a84e89a8b1c8c6a280611aea42ec85e812f1b61351639190bb217e42f4030813b1a8942fe39190bb026642f6032806100be3224613842d190542ee391805f21763224030805f184e04c461d50bb8e46018403284530e7e01b43c350b98e46394a69ec6431a7a300c030805f0252307269ec0610c86339602f8c328c87190c097813519c9190e67f812b1a7904660f98643023142de00d8011021542d605a83e121523a5a859d0a90c1d42c620c860ea15302d41f3856d07c1341e095812f1a0d1ce63a181ad0e713a26008801d0ae215d40f347238c0a1c8a6d4c3bb0c1d1cc639c82f90e611d1e2f180bf21520c8427486188e8312e430747238e46173c05a87371fd60f8239dc06d18651cde05a83e68e6b1cfc08b87348e4702d41f38011003a178c2a981e50aa212442e7805f215616a47488615086e1384391830f0e761cdc3a28c43040a317a39bc06300be31346e9820b1b651c8e2d185a9016a0f84008801d03ca006c15485cd09f239f46d4873d0e821d1c39a87370e460fb42ef8e889b53018c0308da90e8a354c0978d949b53006c008810b00c2017c6cbcc1d186604a460147458412081c6de473b803e00441b3806500c61d0c39d873d0e8a1d1c39c834f035a36a46cb852d1b4542be008801d03c942b683e8fc6a15702d48344feb8ada3cea743c3eb1fd63a1c73f50a98b9e030405a85a9052e4084853c5751d2d3fae07e8feaa14b005c0fd50a3849a1c22001c00303dd42862e385cb0395425607880e702f1412625c817e9623096c0f74b0b82160414261841e950317bc30b4a6f84a2033476f4a6b894e3aaa532c4e11d5520c60e281fa8f030e6c2c086cb0d511dfe24e814e8ed70d142e6471d816a02cc19b8051005905ce0288364821f05cc08746b58bb61e0426d86b50e3a2a4c395c2f913691c768418a508d6b1e047b585db05ee1ad425f8805061e20c235ac2f705e21cac179878109b63b547b585db0d6a272c138908306261dac84f46b585e21e047b585db0d6a29ac1878b0a8d6b176c3c08f6b05e2425c53785ad0b561dfc37886b514ca11e438e472ba09a1caa532ca65061e2c0a537ca6f061e2c423bfced50af2136c84a877f21064124540509f87b2031284ec17b1f3e426e0728eaaa1330d141d15097890e40ba590c6f30ac51e062ec878094af1bcc3634781959a0bcc507477fa12a3dac76a82710af21dfc3c08a57062e03145908563072e0f6458550959daa15e47b59097061e2c647c790951641425e76a857914fa3e3c5409095872a158a849d09301f203f442a50938fd203ec4fd402380c607f401180c49d130a8c0a38e88a1231614847c5eb0c2942361f885f50b99422e1a7840d0d6e1aec36f867d0a2a42262d982aea10f0d3c842c4fd0a1d))) (q (q (ReplayFast.packedGroup 6 0x34ba12dc03f016a43541f040bf976e1e6201fc06500be00fc05f8c09174630341c28799180d02fe01f80bf070e0e2414087991a5d02fe032806117f233a201fc03b0e6e132430784f7215100ee01d80bf04b600fc380838707122eec3ca838707122eec5f780c1016a16a45ee83e297772eec2788e208f2b00fc380825b0f292fd60db87088f2b0e1c1c4879517df2edc5ec479587120e1c06080b500c6018402a801d0c1e1e746b58deb1c063d1c39880d1049a36941f18e1f030a0ea42ba83c30796087c66e87951bf1195612986548e0300fc12d806100ca1c046b7812f1b591e7605a83bd218a0f8a380c03f071602fc01d825b0e0213c43ce806517de2f5c7a34bef976e3d1a3cec03f071601943ce8bd197a2368a5eece55052d2f460328061025e359a3cac0310f291e7605a83e3017e00ec12d803f17ea1c0605a80651c4e2f741c58e1d0f3a1c025ddc01f002210743cdc4bd06c500fe05f803b04b61e6c01f8bbb17de2f42339c6510ce52fbe5db80b507c643147284bd180c2017c5e88c1f026230d25e8c05f00ca01841c28c21026230da5ddc0b507c613c402f8bb51e8d2ece0088fdb0e5b15bc307403f817e00ec12d879b180a1cb401f4bb1849a06c4117870b012a0dbc318865903dd1cb6032805f176a2ecc1c28bb0807f302c1eb83a909e2030405a806500c2017c02a801d0e5a32046128c39189231ec0c2803f0c1e1cc42ba83c3190a0a5c10f8bf3079631945e880cb17761c2a396cc0b07ae13c45f78e5100be0194623806318a2030405a801d0aea0f0c14b821f17e2318c5dd82050e592fbe06080b500c6018402f8385189e307c61a8c450362061430787310ae215d41e18c790ab20a5c5f78083079614ac63080cb181f08148514c0b802200747448fa11ca1301605f803b04b61e6c5fac3bd176e39425e8c06300be09341258c4a977708ac1178c3e976f007c00885d30ba20d9a3cdc06500be3224641838518fa1e6c3cec01f00220eec20e83628f37017c0328c8319120e1463e8bb70f3302d4380cf470c1e0ef41f1425b817e00ec02f825b09e613d46398c3b00be2edc30287011a62319a380c06100be309c0c28bb7016a034c7a383e30e0231f430783a900be018c62a824d00ca320c0608055003a1cc42ba83c3190e087c5fa83cb18ba00f43cac22b0e151e0e2b7855e8e6f006c00887368e87006c0088f7f02151cde2e9810a84b702fc12d838700ca01842798d71025e36ba398c0b50b460ed41f1425b817e096c01d4701883642da233c3e3086315c42af425b80360044380806109e635b40978da6817f02fc5e8803a817f02fc233803b08620e2412d8063003a1d0c39b44318e6202fc23387230f3e018402f8bbb184a1e643cd879d0f061e5421885f9069243423d0c6a107251e6e1b890bd0f291e6605a90cd0f1f13041f0473188ce1c8c3cf80b500c6017c3c884790f1e314c3cc8c7b069e1cc43cd479988ce1c8c3cf879108f21e3c00f801106ce018c02f8c53016a1cc61f390ab0a9a1cc43ce478f88ce1c8c3cf879108f202fc00f801104b60d9c1b185d10ae236a212dc387016a018c6f583e70b521e6470140bf88ce1c8c3cf80b500ca018c02f80bf0f2211e48638c811bda0f9c2d487991c0902fe12d803b017e10642e987a108ce1c8c032805f18ee30143cd834d0f1e3d6c2af4c05816a0f9c20c85d320bd02fe3d080bf016a01945dd8e2707c2130420f83f121911e8623387230f3e00ec3d0879108f2126405a83e700ca017c6408063003a1d0e85a8d2d0e851e863a583bb0f412eee233872317751d2e05a83e084b7119c3a5403b80be019401d8c091a6a0184674825b09e62fe60998d3284b7119c01d805f00ca30240318d17016a0f9c2d487991a4100ee01d838704b6062a3ccc2090e851d2e036874284b700ec1c4806104b6341c676425b80c213cc675812f1a0900ee02f8c03181e1d2c3cc8723091630341c2825b0076301a3ccc74b00be303c233805f18061e641c28c0704b600ec5ddc4850f3d00ee02f8ba300aa007c00884d520aa39347998d4706c62fec6058bfd07520efc860808307962f7c01d8bf88f33017c60684f300be1e623a5c05f181e1d2c3918787092e30323a5c05f00c22fdc5fd813109e6303212dc05f00c62ffc06080b504b609641268c11180a3c0c600473d8dea1c3a233c05f09d61d2c39184670e7a1e6660680b507c242a402f8ba31a391cf6275873c88cf13ac391845d08fe11cc2338793217a1e6239ec4810e79199633c866504191cf639e874b0e462eec05a805f00362ed462483e121523cec80350d78d320de201dc03b0c41435600d80110982131408650d38b8e170422b473d816a0f9c391873d0932174c73cc4191e8d1cf605a874b07ce16a43918e790e7a11fc23987928e7b018c02f8c5318ca081439e50d187261a8c38c50cd817e017c20f83f107e613a4644838518f939e605a83e109821e82698c5a50c1d34562af855d0a0214a22d2c0c1016a16942af8573052d1d2e68a874b17a31c8c5ddc49908321e862e990b28e972eec1c48781016a0f9c5dd8389070e34543918063003a34c43d08bd11cf21d2c85ac5251f4d39e68558e229a63018c00e854d1f4e1d2e3a58d2d9a5a081c10585a91bad34b66db82090b5237025e8c389070e02d4031852d17a2) (ReplayFast.packedGroup 6 0x302e17c830105e62022417c2f9060220ba604c9af05ee1fa2603cbe5180b0bf417887d897f30bc444b4bef85c22f525f6c9b305ee1fb25f2c7db05ee26825f0c9b905e2268a5e8c7dd05ee268a5e7c4bf2139052e0c6814a8e1b03343864a6f80fa29ba357c34d0d5d0c2612a83088eff063c3bf4bbd8ba642323cec3d320391c1606f901288670fac219403980723e8a10bc255042d017602e87048387070c3ce46cd80721b325ddc0eb1f2103560cc80d4976f066471c4bb3874a0e8c1f9833708492ec62968000975f09ac0624bab8e2617ea588c1b903f52bae07e904294d7074c28848e58af21f461878a808f6f0984100420d83a208347f686db0cc51e7e013801503c91e7615e81fe8f2706e40ff47919eee396a3c7c595201e17fa3a5c5cb05ad000e06c80ac80030004001410d809e043239fcfef05e20bdc411469d8d3a332c6c0473d8976108239cc351069e239206ac0f314d5010606a80408e6f12cc385c3f309551c06284802c8c4328bc2d2c2f315d5168e29f8e5a88571ce4104873681833de418c40bf81d63aea05ac0b5017e1ef40e987d0817f073c0e887e8816b1e8c3db81d50f49018625f872c80bf038c15f811e80ab194432b403b88ca11ac019c471170d007e39e85fa803b14b45884011803a007c05f803b00c200441c490be8023018402f80f700c6309460c8385183e1e743c88c1b002200cc8048c27085635fc60b82050e7d00ce030805f174a394200ec06100be007c05f85a3003a305405a83e1070e1c0405a8ff700c20eec69f401d8b46007c3c980bf0076007401983870e021d2c06090b307521c04030806300aa183425b90c107760ecc6aa8cb11a7235a42d2807d07962eec6ae40c18e960f041c38701216500762d180b507c200ec00f806100be1e3c5f0803900fa018c60c8ba50b461e4c05f80c100aa00741d490a90f3e12dc1d990c11846304c1e586210b4a0894385479f80be01845d2860e8f3713140bf478f803e168c02f8061174a02d41f3874307c1168e00f80bf0076168c1c3870109ea0184307879d026a34fa380c061176e2f0a2d1c01f0b461e4a233c5cf0931007e01d812b003d044e2608424803f044c00f803b0f26017c09486050e0213d45d384668e03181424b80f7016a181424c83f10f1e109231fc5710ba238f2089c03b0252007c3c980bf007618145db80b500c6017c02a812b185e1e7431f85a517ca30c401c90171f0a12641f083a906b6044c38047998362303a380d0af1859044e0d8824d040a1c045d8863102263dba3c3c49b09d1169605a86050b5216941f3855f0e4713d47ea463f976e18fa34ec16b02c232fa00fc03b02561c8a008c787003e004434e90bd06c51c8e01d812d0f311a76032806108a6347c26487230d3a11cc23c879e8f33017c85d803a8f2700ec07b8d3c8c7f1e7405a83bf07c218fc30747918f3a2edc05a85a91b520f8a05fc03b017e1e4407b8d408f2302fc09a803a8e870f047a34737840e36fa366c16b0196024a34ec79108fe1e4a31fc01f002212ec3cd4431897a3d6a05fc03b00be01940308c21025230da01fc5c7084900ee01f80bf086200ec05a83e10c0a1e64268c499092e062e26083f1084900ee21880b507ce062c05f803b00ca018c030805f00aa00445d78c0318da313460e8c6b07a2064c217832f215616a470c8c5f0a5a0de434e84d117da3d147a34431831600fc218860509ea1cdc23344d180fa0934066863e886310c40c58ce4886310c4275818b017e00fc01d806500be06243a18baf18da31ac1e884f509a21b345d58bec8d9b18cc05a805f00aa006c03e80cb007a18fc85c825907c631a41d4809302be058c80a8c2a89a3017c0328c6d00c2307421783d10d9a13425d5c60f016a0f0c5d983e28e8700fc27a8bd10e851c2e126870a8e87062c307873780be006c00885d302162e8a398d00f0b1d1c2e1298c568b47018402f8ba509ea18142334431831600fc031805f189a13d4302805f00c62eac233418b807e0194031818b0862377468b8bcf0c0a1c2c233c4670c1d10c60c5803f0862168c27a80650e862ef430745a3831600fc2d1873100ca1e646814731831601946ce45a38862062c01f806500c2168c0978ce88b471cdc2d1470b8036004420c8107097e12622d1c01b002242c4085443197de10c401b818b0076030405a806500c2015400e8d630b461cc40c983e31c2636741d4857507860f34067821f19b637d4129870b04560a5c6fe4bef807e2f463028467816a168c2334701845e0252218c0bf031601945e842818e2e17fa0c5c0bf00c20e1c8658387017e0184380803f03160a041eb84bd0c0a10c43a14bbb849a18820c5c387017e00fc5dd818b0f3302d41f387370c0a39e424c4281807e02fc1c3879905022fbc302849508321cdc05a8f4707c52fbe1c380bf177701848654281870e02fc140879980c21c06673812f1a010a0601f80b507c2121c85b40bf807e004400f80bf06ca14841b18417050107b60d881ec817f0eec05f4281976e183a12dc25b18da0e2c704425b87120e14635403f807e007c00d801104b612f425f84bb06c61c0408682808f2b17642fe470180360044086806500be1c04604838b1a551c061c48385180d096e01f803b0992402405a83e10776096c3c3828180ca017c6068d33070e)) (q (ReplayFast.packedGroup 6 0x258a5bdc47d090a2cda5a1cb7b08f2118c5a14b7b966e11b45bd4b0d95ea11b4586516d876a183a5becb7d08de2cea8b5c4571ece11428b4c9b922cf13f483f456984260e542b451658b3218528b1c4fd0ac545861cb8b6a9acb045c6b2515f89b642427bec01302163df2772c4db1dc914be2bd852ea11715dc3074e6f81fa422a674c6db19d137267378dc89dcb12fc772515d9d3612828a5c4fd03aa0a7c8a54b2786a22c9a6b0c6051ac12c9e1a78b26a2b73ee430a515987da0fbc5be5157898610825bbc46916ed4556148832a8e0317c42e685078a0e1c028a9c357084945460e8914ca16f13f485b4281850214428a7c27904211a366988efc8c5b1a3431642818dbe0a026facdf50ac9390672085fea29b17e4720ce4120a12cae1a8834f16552ca61a8834f16511b0636086d8a11b03f4846514b8dea1b64828514989d230ea050c0a10f3543560e990d4a28f05140bc50ad88e642b28a2c4891f95388622f8e20a287131486f497d92fa286a8a0c4c321c944fe0958d5e8acb13f42b247538ea6165283ed07d19d144f627f85df0af614c60f5853094af295c2b1513b8056100a89cc40b1a6242124b5c2ff12d544de4ec82f915f944d61cb83ac9fef3fdc4e24fef9fae1a7c1c9495d92ba3fba899c5e3201544c67bb8382a25f0d4477e8d310a2d43161a890c4a25b05e40bd912b8092042a894c48108d62cba893c47b08ca2cfa892c4811675448e23d89d6a24315e42648fc69757175c5d59070a23f09ac88d511d84fa1e3a88dcf9309d2186a88cc0ef0245445e2f58616a22b09ec13c88dca2270d2468a511187f61732887c017004e042a444c27d111144361f784cb1cfd442e26485630af23f1a37dc6e50df544261a58e74a20f132427651058af21852881c0fd20890ade14f82b6a203101c1d686ad0d6d43fe3128efca1fb0fb471d50b3802e00ac1b150afa16642ba4abc95721f9431e8638a0296af11dc23d8b5697270a7c2ed82b4961f2e4c58750fd924e0bec4de50fb986e27845138473140530de61b847708fe274261bc9d708f227e25c9c47f15e900ee05983e6806700cc61b848300762df2019c03321f62e4a019c03316e943ee2318479167d2e4e5ab84611725407680e8924a1f3120423589d2a1ef125c20f50f5890611c450350f384be035c14b4d73822e35ca7bec0871ef943c61cb8da8a1df39641e450ed879203641f3505f8ba2417a875c35b21d30cdc1d150e785fe26126d4c4cb1b5238c24bec2ff12f943961f88489083d128e0a284a2a1c70fb46d350e18ae2391a69ac3f11a69257617c895ca1bf15b47a0488b83aa074c4454d35891234d2857d0af139943762f985090b99436e0ea81d3112543660368142a1ab075444450d19c8217e2866c5f10b9924460e78910a19712d41f990c980a6013c21250c785fe25c27f7cfef126543167df9084a0c70d3c8438fbfa0c61b827a2c3eb171d1f0e3e18f44910b07540e988849e8b3d147df47c385f20c043e14e039c0617e2860c0fd081142f6239834f080d42ce17c90b2a177014c1b350b986a23f5a85bc1d11c8542ce17f895ea15f0bec49b50ab93820bec49550a987ae0e923f0c92706061f8284ec11f08b5423623d908a9e073c0c370504386061f5a80ec2fb1375405e372870ea02b13ec2eb8e42a0270a7c2ef86f4a01317cc16b47e985f21fa27fbc2ff12b53fbe17d89c89f8f178c30a47c385fe1f0a7dfc7bd05f61f6a7d9c6150af2158a7d1c5d70bf51dae7bc87e086870d0c3b54b9188c611d45c84f91860624927a2c2fd1e893de617f87c892af0be417f895692bb0bfc4ae4f6f8b8612aa7a2c30312413cee1b185289e67012c0544f038d721032760ca0306022172744c7df05fa26ea42ac30110a939e62f786189c73074c3d54e2186a239ca70fc33d074538761f6801e9c33167430a4e098bda1732701c7110d8638c26fccbd106023b02690c2f70fb934766908d1c9b5f069c4154be19b5e2f826fac6f10dae42126d7c2f905e62a0a55cc2f315712a4e1798a929b531b0c7e34da788ea351c2ff4da385e226c26c0c9ad05e2270a6bfc2f315812a561798a949ae30be4544c2f3151135b64d582f1138135a60138eaa9acf05140bd4d63853e0aba6aec5db0bf5355601480190215351e26287110d663efa6a0c4bd1e8134fe17b87e49a7b17c4228401f89fe175c00f4d39891634d62f384509a631ae437043a784d60e9a696c5eb0a9534ae2eb8fb320e1055e0ca80eb02ad348618082f9106534763f882fd1399345e180885a90fb0c0443e487b860221ea5d5cbab0de1341e38885fe99db1bbc674c6fd0b1d339e3028c3298c313f4535482f905e3182672c1171d1d317662e8461140d33761fe85cc99970c044154cbf80320792658c6250819322617889ae990f0bcc5774c838516091a543cc8305e60be45434c83934e0bc44de452f86e214ba63ec6e90de215a25f6c34f1ce9206640c8bec98f30df42a54c6983ba14a23aac0110ea9319e239847516b9301e6058c0698c31fb417e89c895ef11cc22f8af698bb11cc22f89d298ab0bcc5674c4b936a0bdc3f74c45817202dc112802702a930ee2f18618986f11cc23a845f1689309e6108c2386020bcc40a4c21935a307e17b87e69827303c608c2f30602203a607c7e105ee269a40cc3011031) (ReplayFast.packedGroup 6 0x163a93dc099048d15961398564a4f3174c7bd5277887a19a293ac26d106149ce2e982d305ae066c8de8bbd024149c67eb8fc49f6713f41cb90850d821b6426486ed1f653d0e00b8f42a4df15cc123526d89820d6c20f476f8bda139c30c467383d61dba0ebc0d1049606cc01a8229041609fc33981d6a4d710ec4184c298ba630a27abcfc71eae3a42934c5d9099639ea734c3f11f96107c0288e688d830fb427e83510a1e0e5c3605267a10e11e48685265a0aa12ec243925f80a2107a6bdc3ef208d32e692f8d7b1971498e07280e9095549862618424a4bf05ac65c4cb782d6058465b4bb187a62ec26bec26b0449331e9028618886b16d421a4cbb9976059c0b08cc6997732ec0b58d7c99ef33dc6504cf199e2325267ccca519f2058c6824cfd99ea058c6804cf79a06058c67b4cf199e2058c67e4cb9998a058465c4d7b82ce35ea92ec917115e0754449525b839e0744517500fa01e165249ed25b132e073c49e525b83a6074448e4675835e193c33a52599bde041292bd257027604bc6af5257a4b2306a90ed2570276487292cc13118c9495e6248131182d495610081fd058e0712929c027020949460738104a49f06f47d34f7f89763dfa926c53b0b993d7e7af924b81be0f8a924c5d913a5296e2ed85d914b5491e05b83e2a32300548c85245926a25461798950a4870674092466b836608a433542199932324c10c8c96a32300a41b24693805600a48c846338d2618ca438c871035a20b2920c7ff0f6a07ac43841c18382099c0fd523fa44e080407780c3023d479607591e4a47b010c0854f65824a048c05b8f64a4770cf41c147098d360dd4004c009001e1c2291cc1ad034e209291bc3d509d90ae602c805b057148d62b78240a46712cc26b84aaa463038c091522f84de0802916c19b024948ae139859483cf014c0f3522989723d0274bc5cb0b8a1152379c3fd08ad159627e86df0de615942884ced99da158a66ac05319a918e627091a28b37015c31c43a7874e166c2de860b0955166e2cd826b074e08940158e970745489e0e281fea44b022413380c4a4470f2c19983728e1712d4385453583d614d2910c6b30d3d487e18782e4a43b04bc6a7521b81a201ba348c69106a91dbe15182b48eab1d54008876ea4330fe4270845a8b27188c2c9500fa01e17ea90bc5c90b820b5a8c5c2a10de931b6626852d18d93fb636d86ef1fda15962b281cd042609028bdd02504490c260c68308a12f02948c54fc98ae23f22602c2f9180900e60658038a03f12e48bd4fe3896a3f8a76ec4bb212d1d6e103875a83e314b480f8edd03e1485614582850189484e2f1861504e230ea908ce711529483e36d8516a41b17ac2c486169f373e6c30d520b8af2163a904c05106c5481e193920586260c4406252038622185c900c265065147fe1238245050a0892641c099190547f6026805102ed47ee042808b079147e6043808b095d474e08d91d2a3ef046c16b51f585e622c28f9c3f307ee3aaa8f8c17f02f6039480351ef953a47b617989d49ad314146b451eb87f60d1a888c5f5222147a64fc8efd142547061228247050e089279dc8a3072e22726f9c2f1123d365e44d847f1149190e3218d969be301b41c74dbb86b20fd42124db980da0e4a66ec5f119b935a62b58f3a99a737c46698db899b335a410f4cd581164702667cccf1be633641168dc0999f333c114822f19a9333e667822b1b75479e17c82f105f6247a8bdc15322f5088612f8220a3cb0654090516181720f827d7c1971d55381e05b83e09bdf009c7d74b8f971e45845cc4c859bde32141048e06a3830cdc0164abba3822a7c23c8abaa38311d48e051b185fe46c279dc01700563cea8f1ca1d05e62b628f0d0bf1a0a30340978ceaa3bf0a3412350bfa3ba42fc61251dd825204ac61c51db85ca37528ecc28d04820ca48ebc269044947562d48328a37346e449b51d39cb6115a8c1d183144d474616b82d3239f066c09051cd87e2125a8e5c34b075d47266388dff041237828e3c26d03f947162e88740a2b30be44d64f4581b20f825c1d1591e8a2e0a8e1c1510955464e2f991af0b991d168c98c430e8a36ca8e0c47f153146fe4fc82f3157546f616b91bb81de17328dcc9b7042a28e28d7c2a5235d3cae0268f2aa36f0afc2e651b5888a46ce21d85cca3630bcc4a451a387f2461a8c9d1a3232546be153802ca35b09bc0fe51ab88fa120c59951a9956a0bcc4f9512581320f825c3cde11b8e081c6384b5796ae44945c351a782a612ba8d2c4c31e8d468e1058205189946862cf8240a33f17d41fe82a70b9946762618e33005a040421048bf917e0bc417c8896917f22fc44c519b9552466617989e096272c3c17c90fa948711d45214b0f961e2c145898473163d2c3e587847908ea2bea8cbc479153546568c783dea25311dc89451939ba61d1462f519185520ce254ac051021527364e682f905e226da4e6ca9513993f3e08e8fcea31f12fc7a040e781ce03a42e6518d854e0b4a8c5c4c51f2946267558176a30f12e4254518585420a7c524518385e62b8a8c0c0ed08ad45fe04c817aa2fb031404c8bcea2f71004255517985e62bc28bbc9b505e2272a8bac2f311a522fe17988bea2e712fc307517181320a2c1214b0d88fa2c325bec3ff07452d165be847b08ca2d128b7c47d090a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7464a8253004e111a0c7c18f194200a47a8418f831e328c1418ca91ec6008400d8071018a031c3368c9d0f3a32540758c8f01de094c014852d07a632440c1870925ad063e1418ca91ec6008400d8071018a031c3ce8c9501d6323c1298027079e063c650852d1922060c223cbf52499063e014837d050632a41e78021003601c406280c70f3a325402d80eb191e01fc07682530852111c653818f093a02c436484d2a033060c648470980fe197438482b125590a0e7b18021003601c406280c70cda32743ce8c9500b603ac647807f01de094c01480270c26329c0c792d719460f3480c863d0ce23af41128c9717ea3adc29582b10b160c642c6831b05220a0c64c4f638cda32743ce8c952572326c7b18c988cdb19b407780ed177240dc014866d256203ac647807f04a606343ce8c9500b6008400d8071018a4b5431e866f01c2009c1128c97036e052c1818216a5af39641d184b709554b5696a8ca707a20f346508ca32037406c1c152d5a576328496a83cb19454b562c583db07454aee2268382a563006c0108071256119b600d802100e219b4958c0c7018949361128c96a43703b407583d507a60f3c6538ca11946111c91d466d995203ac647818d0f3a325402d807f04a603840148027044a325c0db82ed0cda086c2b08ca31cd602c4325814f2147126c72c4e6b81da03ac01483d507a6329c650844706f919b603f825301c219b4767864b0c6e053c1e983cf093632847358ca28f3b4af43ce500d977201c409285f124991e7601381fa84a7094c124802703f6094c3ce8ca904ba4aea3cec2530492009c3ce42538036325403882529f0f01c4090473782423232327c20924350cde13280c4835f4ad46514181806e327a0b2c3d102ca3282038c73700e2403464e416587aa0f346548ca3067a168a038d2b1191a32440678195191e01fc0ce8ca700e2325412c805b030202dc5dc83370e3632a464d859d07ce181427590a319420f44058864f1f0e326418e8165035d3e1e2ce9247016e0f9c7c38f60a4d716841f3500d8336152696a8c908233034c6484079993e393c650407180f204645ef92bd00e1046603c80c317720cdc38d8ca919360b1410081190a9249aa03cc07920194aee95d8c9ca01b4034654833717bd403680680b7002e11646488bdf25ab04bc64652d3992e324c64c823f0452220a038c0c303f602dc03852b397be4ac60978c90a50b066430c500d81861e762a081fc8e6f01e45ef4337866e1c6e65284cf8276324219bcc9101862ee40978c8d19360cdc64a82c5040204640fd85450876071219bd00d025e323464d860521463284067818100ae066c64e825d032a323c03f80b10d923b7c32c8699033a1c6c2678429066d133e3ce837900da4a1219bcca7191e060424b849509d61cdc267849d194639641d2833707ea044a851c4431f560df424b8495067e12ec212471b8a5614b438d8ca0a01b0f548518ca7033a4032851c3d307aa0f3c6508ca724ee328a320c5410b1507ce0cd8126823307ec013812280b3396c19a8c9e800f4acc1f140058322016415980051dbe190432c800b03e50016002800702311e6604081b70f32428c649820925614b4622c8bdea59f08fc114820b110d46ee07691baa59b04bc965c11f19194b261c484f319494b1e0af8154a58b061c12786a49e43020412a8ede84a709341298c991e42325a961cf7706f93ff619c8ffca583326c1628c8ca57f067409052bd858a326a95dc2c119352fd60408bf4a57308141048c93008a2f7a95bc52d07a61a6432c8375001e007295ac3b121d14ace1d88c9ea5633b5c5ef52af9772183a956c19b024a047c21f8015194a0e24344c07317bd19d6344831d030e19d281bc53d206d4aae2b98d14a55302640bf4b5796ae46ae24291aaa54f11f42418b8499e72504670c2f505f6268265cccb919e532be099813902763382655ccab045a08a46574cab995608ac6a54455823a17d422a47c9a54e1f2407e87bca54f03e407d8926a38712e48e1494185f20bfc179894097df173c5f752a590ae03f43f5528b81b20f041f04e9b87da3a6c24f48df91be06b40d387aa91bf237c0d287b4a0bb03c40aa48e191322214470505385fa0bc440541e786ce00ac0f3502b802e4a2a7bec56f20b93d662b88f5899f30fb407d84088d3b1a7467c4f5989820d6c8fd4d77810a02247ac4cf7897200848158f7c94af0e5c52b849e99df2c4411f4cc3845a08ac686408f811e0eba660c0310e1932f68298cee82cf33046bb816719f5310605d902b091a12242744beb82ce330a5f4ccbd19ed2f9e5f48c4117ce08a45f54c41845608b46204c5787e2121c22b4c3f88360d9a5f4cbe9187e08bc62b52a387f212c2332c665055d4a86015802905514a7e2b78f40a53b130c82f403f89820d6c01f8fc8a1a34344842529b8aea391a7eac5731fa931a62b9835f18d14a66122929781ae02a294ac50503b63f22949c4e11e694a462e885cf0abd25fe81a874e9223229450f81d11259222e445891112fd3b2e7658906978f16a42af4bc18b9e04b409b8139178e2f045d382e905ca0b0c947cf2906514a360e88926a51700ac1b35289a42a0ca2943c0d907c53afe75f850ea50b003c0f75283877e3ea242ec85d01fa1fc2940c5f305b549fe72d845a8a63177c298527d8af6) (ReplayFast.packedGroup 6 0x44057cc8d1d664aca031c53f070100460008ca1001e01c4090844d02ca329a000c00f00e2000405780108003003c038800105624b2c05880628003018c7598bdf000e046402e8c95049a08240358023195200041c38c9f022a07c40d74115801e01c421481150e6d018e0078071002300447a9806280d714b40c8406380d60f2c1e88ca300c6329a035c00700ba3254126811900d60642031ceb317be06e41c392c900c506e6003805d192a09347598bdf041204645d88190802300440c8c023195100460c8852b1d662f7c003805d192a32341268209023201c45d883d300d60e240088bf5085e329464b8ca709e60f9c8018ea683233234003805d192a09347598bdf041204640118ca90a5a0f4c0358761022e1972031cc9f07620f8202ec05d04ce325c1378ca9000e2ee40318ca10a8e3c4c72d8fdf0682328c2b081910f2644440e18c9a8323325c1398eb317be324c11f820b0321018e03181af00ba099c64b826f19521584031826d193a001c08c827303de06e410c831d192107be7598bdf0416324c0dcc1b91ffd018e7598bdf193e0e1c031805d04ce325c003827303de1e4c9678c9283df3acc5ef826b1921018e02e826f19520f4c1338c97010209b464e8249000e04647598bdf0a5614ec0fa81ef19464ad464f8037065e0e1c0318f2483df32a464b808104e63acc5ef85610666018c4778387193e3ffc649823f032308a444740638a560f4c08c8eb317be015c00780711772082c6498c9b1ffe327c1c384cf06ea329434c81ef1dbe0644646405d80c6001c08c8eb317be015c0388bb91da2328c04182b31942095c1e583330416008c6498c9b1952408c7668b11058a0af416382510a5614ec64e8c8d0b9a064476f869906ea0de402e8389070e10a46538ca5193e4b2430290c28567018c03880c5004a151c72d425780c601c491280c5192e008c65485610e91053e15992ca800f32642d48007004632a403880651e3a325c12b814f0e0a0ea41e492af076a0ef46518c9f079e1584198839b0d521b2c2c1400787922ee465080230b5232a41f1814f000e06041d483d31d662f7c12f8c97255e0ed41de8ca3193e15841c3839b1e3e0dd2003c333065e001c65144d387c6053c72a445987620f8a1e4c459192a14ac1e48f01195214b46508fdf0b521c147278295029e3e521e4c5a908b2325429584d31ec232a42968ca11c9e15647ef8705029e15c41e444d388b23254142852b00e2008c654852d19421be40128e5a88b314ac1309027205216a414b82450ae61562227c1c503f9111e1288ede86df003c7c3435583123242135c12f258101e61c4838b00f107be090811f087611148db4023804603745ef8c9b1922003c0388bb903de14dc29e826b194a04bc9668c8d057e46cc090426b8046037414141ef804603745ef859d1936324438a813b1949008e038826b03de326412680231936324408c859d001e01c41aa8ca50c0a0f9c2ae84f30a5614fc6538ca102ca06240048429085e1cda1aacf270507133c5ef402380e2008c95c8c9484d73254011c26f0a82008a129c3350b4507be2ce8bb9031f037c13283e3029e060606f8bdc829f0f8c25e83e681c33aac64740b1830a3242035c52d2572002634d800906f1016e1328f14803b181424a401b993a400c64b400f802a1a242a4825301c200a40758c8f00fe006c0c7800f19520994138826b04de326464e8c97192a0464176805b003a01ac65092bb194e406c651877f079a3b0a035c01b001e32a41378c9500d609ac64b80150172099464c82831d6e0ac403881250036003c654826f192a09ac64b81b704a6005405c826519320a0c02d80eb191e09c464e82ed023203b40c7807f01de03840138bb925a606040a7864d0c9619bc058821707a2089c65381e3089e3d320c0c015003602e40078ca904de32541328c99050609ac64b806b036e094c0f7845917be016c08c818f01d6323c03f849b06aa18a431b83cb06de328c3278e4d03010d5624d801b001e32a4132827101d609ac6478c9d192e0bb400a80b9193209bc64a828325a606dc129845917be00a40138ecf0d1e085c10d822703c6396428685251946327c1998397070e00dc1aa428384124b42035c01b001e32a41378c9500b603ac6478271193a09ac64b82ed04ca326408c818f00fe094c07080290cae19643248edf029e0f2c141401d801e32a407780ed177240da007c18f003603ac647807f01de03b41298bb9001e32641308447003a3ca45ef806b1cba3282035cc9500b60f4c31b80cf1921007622386570036003c64c8261192a016c0758c8f04be325c0db818f00fe094c90d863706fe328400e8f2900d62f7a223c0eb191e006c0078c9904c6327412f8c9705da098464a81b7031e094c07080291d9e192410d814f0ac20a0e24d8e591945003e0078c95193603b40778027058a40340ff400fa57204641418ca707aa063c02d80eb191e01fc1298edf0d3218f475e8071088e3284296801d0cba003c158837908520492223c0ef01da00a45dc8e5e80b318d42cd852b006e0162141c02905060f4c7c58ca08507046400a8689031e016c0758c8f00fe094c76f802900e23e2c650852d256e19741c482b11e7e32920c7c0eb2032323a00dcc91050632a473580eb191e060c0c78f630042006c03880c5018e)) (q (ReplayFast.packedGroup 6 0x1aac1a583ad075e103477e839502e2286431c87ec8e3719b42b7888f0e3627fc83d8a2b0ba2391c40c471b8cda174c260929b0e35223e0b484811445216e72a866c8d1f1a3c73947998bb211d473d474982d211ac51146a7896e437a303c0b707cd11b65db8456839707dc0e5416993ba11b4353899b105e05a451c846d05ba3a7c303848d0f3204243218f2906551a9e353874909b628323a4c4290f3222ac23687ed02d228e435384c90866045c4ff84bb091a3a3c29ac0771d5a109a250c5e106e214d2236c74912ba05a451c85cf097e183c455846d146e1d244e4827d0d4e136c50684d714320fbc26485730aea28ac4f789dd069a165437e86ab0d860ebc250808d1acd1d2635384df0ec61d940b48a390bc6480c062874909ae3aac07287a181b23e7a3cec2a31d291d2625f81f102f605a451c86a70ec61d9426f85e30e92480c7d68fda8f331a9c0ce8819097e048407580e302f11dfe7f9832682d3206435384c909ae286426d8a0d07de176433685fb0e221b0c250814502d227fc25d84df0ec61d947788749a42a0ca40bd8099240905a635384d71432136c50683ef0bb2132423185fd0e221acc3618e99094205a43f684bf0e911d862ba92788e930fb474c84a101ee451a39cd1f1048d1cde07083648e6312fc27b471b8fda0c0c307857512651c5627d85308e0b065c0ac46a78d4e11b451b87630eca1c1451c848d1876484c7e3848b13ba27fc2bc8a0d0e2a27bc84f83131de11c5688487150d6d1c16382899b21063bc2382c46d146e1a9c22e87050af21cc471a47158c46163a384c7310bf11c16353845d0c363b548478a311d461c3c33f86dd941a0c1474a82a313651a9e35384f68d9711c46b2468985ee26ca236c68908da28e4364c59d1f8d1aa62d4832a88db11b477846a7897e2062236c46d0d121d8c3b286a70c1e0f742dc8cc68d4f1a241eb89ef13ba424451885d7097612cc4ff8a1908f20d2c87f446d93ba15ac515856d13de0d343449091146213ec83f86e10d4645942f68a0d08da38ba347cd310a1d1a2634484d714311a2634489ff07ae27bc4ee834b0d4e3bf435c87190d1e28e426d879514191a262e986891ca11a9e4ee868f090a28e2347c68f0c0e179c24585530d4e27fc25d83d700bd1a9e3478553145622ac4ee84d514320fb41a7806d08f6101c3d086b68d1f2774347869b8aa628aa347ca0d0d1e0f5c4f7468f8aa228c41b884fb069a41fc37086a311561a2e2378df08d1315bc336cef71265197e26b8fc6837f06fc28d8fa681ff03fc20644e389c6470a32ec1cf03a228b232cc5ef23a1195e67490848cab1214238847d165d193e8949127166611bc5ba464d8982107a162c41b0589192e0288c3e857f0afc6558cac8c6b14048664633a5423dda2cdc45701c645aa2c1c92305e6250a2c0c2dd089515267298f0b187514f616a82d704da113a267cd951aa604bc626444b861e0c9a223c4fb029d017e1f88fcb083e01441b2802906760cd42288457033a047c02f8bbc885f0bcc4a943cf85461c1a1e5c6ff0dba14c21a9c03d06a618cc04943c9898605fa1cec1e103ca15bc784439b887e47921cccb2b16720d345b2437985e623421bad17914750dbe553835585e6277a1a2c43f24850cce902876f1f6d0b1e2a0922e856705540ad819909510a0e14182b311e90b160288d5506cd0afe0468cab1a9208bc6ac422b811a08ac66942bd93b2273c1a889d08567239c141834b11d90a0e39c88e684d74a9407d80f913f9099e2f5861884af3cdc30c421ba4623c1c3b7811e84330f341cc41f5816e16a41f241f182f601240bc41ef86a244e20dcc56f185106de02480a8835f13648e141938b7239520c8c191032630c41038d928327082c1028c2e8323363461682091b15061e1a283a082cb1b6c33b90890a21057626090de829f0d44287414986ba044a08cc575048d04561878f6a81c300a400c8104816302c407d80fd0fdd02c642d80f9140102be0cc8eaa80f306540ae4071851a0c92035c56f0aea0f8a032c0df07cd01762b9852880b3130c87b40238b72183a00dc2f51359004606c80a6801f17242e082d280130424321400781a6111a002c19702ed0006057800101be0dbc0028ca1088632947598282800b3acc5ef8c99000a32541b78429000e329c21f871a800f09347598bdf04120f441aa8001018e01ac0044005801e01c495e811e8003008c0008ca1000a14ac1c0801b000e0d546534007889a433a002c005194632a40008ca100e2019400d80b12006325c2b0805d192a06dc0088007049a3acc5ef8209001e195432b865f1d9e1a9c345821b0b0216341f183a9073a126c0a480e0803700146518083000232840088065000e017464a824d1d662f7c104811900e201645fa811500350166003805d192a093408c80051946020c7598bdf00220004650820900b214ac1c08079194a110c2a441158022001c02e8c95049a3acc5ef82090232003c038865d0562053a058cc9d030e3242002c00119423f7c29580b1193a000465086690022001c08c805d192a09342148005191a112c19e8bb91cbe003c038811f057e326a058c00119420cf400880651d662f7c003805d192a082408c80712006325c1be8fdf0a564ad432a8799193e3b2401b86270c9e0e2c652844324ee32340c98ca68023) (ReplayFast.packedGroup 6 0x1e3453185db0d0a3ec45aa4a6796c213f41f68351210a3cdc36c85d50bde1bd41518a668ac713ec15185df1d7d0f3e5a48b3516ba0fb45ad8397079e2d642c290910fa22d042648a61093e1b143898e34879f0fb45ae84ff0bae158c2bc87d1168229841e78fc48ac70e5c52b856309921bc484186e905462982360ce8b15f23a2c78e8b511d862bfc84884c905e21b045804aff86a20bc45828b0115fe32645878b0d1e320dae1cb836a96a32bf47454b4196ba319c2318b511daa2d02745cf1d15422a6454e8aa906a20fb455283971ea22a8c2c290911dee132477e8e8b093d3d461a88689153617b479b4f1d9e3a3af27a6c755064e0c4c90a832a9e3b3c747a691ed1e3a3d447b18f3f1d9e3d327b1cf1d1e9a3d4e17981689ea33c7474e8f4d954a2a8454c8a9d1e7f0d441cb86c122420daa78ecebd1e3a3b6a79bc39706a23cda78ecf1d23da155478e8e9d05e60d442f58fb302d13cde3608d1106d53c96264908e9e3f482c8474f1d954a2a8454e8aa9072e0d441f6836b218a15e477b4f198af23b52781c0272275341e85c8d069def2a6455d84631daa2a6a655ccab0d6d3bc65508aa9147e2a7c2ed86849db72a64767c2f313a1255617a82f112a93b267648a9695f30bc457c4ecd9d862a62764c2f115e53b0e1788af495fb0bc457e4ebd952e0bcc4e74ea395423a7617989d89d3712d42468e469d1312cc27b4e7f89ae1852735c4950bda3f945dd90809cb33cb44604e4789ae13da717c4b309ae117427b4df1858207026e8c3570c99364e07181209b1b46ec0904d8ba07e358a297c4ff0a5d359e259905e9acb13b42c78d1189924412686c46924d130066888c01040e34326acc273201d3546263860e9a9311947394cf3896a3f4a674d13f1a45336660c8205182d33360c89257027604c490e8205183133261038d50998702ac0bb4cbd8ae649e265ac1171a8504660528118995b15cc8c74cab89f640ca654c41b1529329e1058c528fab1f541808934994b09a42df4ca39b7a18146e04b93868a48b461d438f89f60e3a4c2c57d0b1d246e2618426922307ac5c94893862e1dba199c333240a3e4a445c88b1221059e65e816702d6058465a468785e62512114c229199909de13b827d130919261cb8e9a861312ec213418d9c6610920a6c18d06120bb43438649029914ce2e6851388020ffc016427b9236224c13d88e2871f1b7c35086eb0a260e3c10385329943012c0f242599d120be412c47f185ee0bcc3f84c9f816e02e426b80c10c35327620d8108975f02245d74c9b832e41720c7c5a9031d32662eb90d0992f4afc16d4c9586020bfc76d4c9389ae423a648ccc3000132366468176991f05dc0bf84b91f5d32368248078810302041258ede8193033c0648cc898f30d44781814e88c3118473a92210719312e27d907e987f17bc26b861898630c549064bf7a586152a5fad26d0b8e3f225efcbdf224627e25efc48108ee27425eec15b02ae03cc014927e977306640ac4bb784a248dc75a4bb1890243625bac4ff0a61115626e845496cb04c45fb4b45810a08fa59cc02102092cce08d80f48367396c86941b1836606c46e84b2b87e23f9a51cc6b31d31217642e80fb01f2280a51bc299047d20862e4853c84b30c04410425584b209546e64a31a13212a22dfc5c50b7e172c8bd481b98960bcc180881a83e703b40f942b3856612ba515ca2b13520bdc3f14a2b86020bcc4084a2385e62ad250cc5d31fd5086e071821a8fdb030c3f64a0d81be49aa0c9c4bd032527fe11890f293df13c494549dd844e33ca149c0df0525272626091529367021478c499b851a48d24aec56f23bd24ce25a8fba91eb0fc493248ed81b24a0a473c56f23b122ae15391bc911f15bc8e0485b8bca31e23f6c311223d1d9609691dc8cab19545a24763854a437219fc335067e10923a5c04f1d391d26082810900a23f8a36ec0b701723ebc66c80e525511a6e2e1874a8d1f09b4100468989f6118c347468586a211d4938416982d23bc202fc48900be3a92336c56f24f10c1e183879c85df17841b884fb03d614ca0b4c1690d360f7c1778a390b9e1a2442d87ec85df19b43e8899b05de28342ec8169144611a42fc870f0e3219fc36a84ed09921b7430d466d85de28342ec8169144611a434d8a370af21c22177c2ef111e2772177c933147223d447687ed115617c41778a190cda05a45118575014a49e487189fe85df24cc51c88ed0fda23d426287630eca0fe427084ab1366331c30c9083028a0c144cd8e3505461c4434282ef0e9219b2455c8ab126628e45188ea30e1e19fc473869b0fa20c3c4a9d2010b15239e4998a391462175c4cd88e71dd124ce47687ed11ea173c42dc4c510b519ce2ef867291eb05a434d83de91db057c40c48e7860a19cc4d947498426027235fc5850fa11a6e336877b103219b42b787630eca1afc50c84b90c1e16e434d84c9198e185464191710e3706ec6be469b82d219b42b79229147206e44ff869b141a1e6451146bf8d3628343a481691446132c276869b141a0fbc0b48a2309961b4435f830f1cfe266a34dc66d0ade277434d89ff24f220621cec56f051a0e748ef469b911e1c6c51c88ab0d362346036834f1fdd1c6e447871b145641ec683471b911e1c6c3888ea30a9a28c238dc88f11a21c6c4f748d18d66))) (q (q (ReplayFast.packedGroup 6 0x2aa6172832a954b0d5476e82f315522a6c55285d909fa39623cad04d167e05a43ca87170c4649f44ed85eb1e3e480c26b84df12c92cfe4f0847113a52cf67e392130b15221e0ea88868f2b27843ca89d29677095c0028618966f066c22d48e991d2230259ac0d705312cbe5dd81789653171c2e58bf6964f1e840624b0f853e0c043fa483d860220f2586c5a10c3520e6422846310712c0e32f8b0181720f8a3aac75506020c0c49147558fba0bfc3e2465f8e62137c32f40ad81ae02b20c6c75503192bfe3aa8bae95fb1d5490345338eaa14ca289c7550a251d2e3aa874a8eff1d543bf45078eaa141a380c7550e010cce3aa833295f71d547684af98eaa3ff257bc75519a9016e3aa805a866f1d5419b4af58eaa4a22579c75523252a9e3aa8fc095431d546634a9d8eaa3d5a54cc75524292a5e3aa920494b71d547db4a3f8eaa46724b4c755213d259e3aa91ae92cb1d548be49618eaa3a124aac75522a91c563aa90028dff1d5478d46898eaa3eb2342c7551f71197e3aa8f1485231d5414840c58eaa0312016c755005916b63aa8e328b57211418089e08b4f1b9c29845938dde1b9a1aac3550d110f3e26b923316fa12b21aac5ab1d9e0d5432f83cf09724a7c2d586852286169c2c985ad05ea450c37f896112d225941f5845f21891bfe8a1896711d62ca45aa8b3f03a2404437086b91a91164e27085928d0b0f3c2d583550cbe12e494f89548cbf16ac3c4868506aa297432f46858d0a1a263c485aa8d0b2f841aa83cf09721a141fc85ed09c24244841901f2386047c84046858b561e141e7835517c216ac2d38033091e12e41b0856f0c1e2f6417982bc8b4f1d5425c904f0d0a183c2d383dd240a0ca2342c755209e135c2de85b9035e456a288c3f91ed606bc76c43558a220d541e784b70ee2197e3c285aa8caf0b0c916459387f230ec18990830bc6407c2c986388a2314441ef4593823e387c22d45118a220d542f183cf09ae413c32f8a6b0c320c4c302875500b60caa288c5ab0e2a1a241aa85ab079e144426b84e105e22bd45798afb15ee1a12288c68906aa16ac7e3857905e22bd457983510cae2c021aac5ab233216ac1aa8a3f0b5a16ac1e786ff17c2144426484e100660bcc4eb8a5b061e1f442bc92490b25296e52d8e7a8a232a5c84182f31d9e14442ed898a8a230bcc4eb85f90f121e142ba80a50e22351c36d85b10a22073403282468dff1d542d683cf147e12dc26b904f17c20f6454c8cc7240a1bf437f85c30baa17b430d86ef0e2612a42bc85f9072a458c5a14a998eaa0f642c7920520c928fe51f8ecf0b5528fe51f83de952f0bcc87d4a6b8966391a51fc3cf0b5a16ac17982f713c212cc26b8a3f08ba118c8178731107128fe68389ce8e2b0bc458146a78eaa17ac663468995fa16aa2d6ce9d0b570f3c2d586890d4e1a242d58be111820f3c54c8aa1152e268c0e985ad153e0d4446085170db21b8437286b91c422a6c2709083147e3f1c84885790e2a2a8a4b1c3eb21891a262d58a9915420f3c5538689152e12dc4d1877112870bfc4a147718aea3d02344c5ad153e11dc342c3511fae1b3c37e84ed2242163a2d6c4b30f1a391c54d845d07d6431455245ab8ee216ac4d182ff12862974180880a8b570f3c550877117c22aa454c8a970b562a641a88aa909ae12cc848908315461a2454d8e6b205d16ae54f8abb06a21a142d585ad1f7e143a3b8caa915420f3c5538963153a1dc451f830f21061f4426b84e10af22aec54d85d90b2717e438b859306511dc625b8a990ee2176c4d185fb05fe1c444a186db0aea0c04307880b014a2be454f8da70b6229ac4604af98eaa16e426b83d9198d2a764b18a99079e2a5c54e908309ae0f7a54ecaa915423bc451f85db1c5e42e47e24a8388fa341a531c2dd061e1f44530c59f06491d660e9875894bb4a6c2dc85a9023241bc4eac1bb094708946be82690c2d05f6052909702fa0e5425149639df22a0a1e7c3cf11df1e142b248e985e6226a3c6c48b205d1e1617a82f3124515964a182ff13450f3e2b285cf079e4a6c3c2878985e634823c2c5cf25361d5e40586c18602268a2b2cedb17c20f3c3609199079e2f8436082f313aa0bdc17982f5079e0fb43ab89230fba029494d85b90aca369c4eb45658eaa1592360caa90eaa2a741f6877113460bfc18089431016029494d8da70b722a7c2b2cbcf016e137c66345638aea029412245618c4615942c843cf9d7a3b6c1e78f1d0f0a0e941b0878d0b021d5436088ef169a13f42f188e90f120d442e78a5d0aa22d2c2b181eb1f4a0fa41f586d9244e2cf43728de9066614c405c856122f6373a477c3511e7e23bc4b18a6305ba3a7c187845d00e244bc0e8896892c70fb42b1855116bd1e365a48aa116b60fb41cb896309922be427f878d14ae23945304af98aa22d624b1d09121062d64530878d89fe1e323c2cec90f0a3b323c6c2a30bbe1ba47b986f122151e161e791370d822be479f8ee68d832a7479f8aa4879f3af478e8e8b0d820f3c2ad85850fa21e145a68b31169e2c9c52e84fd0546176c3428ebf168e0fac8af8b3c8f0b1d5475383110626424426485850fa21e3459b8785167629641cb84fd0546176c7b983ef165e0ccc14882f512c615bc06c895d14cf3b14121478d94ce1d547538311062616143e885eb1e6e) (ReplayFast.packedGroup 6 0x462590cb210d6d096636d905322ce0962665cccb13893f8e07d80fd0fb93c760918125004e030c1124dafa29a13f486881cd069215a258dc09901891b2e58d8f650d95330e0928ffb246202dc6614b1b8d9648c476c482d938e0c0441649bf937e0c044124861a47221823ecc7e30fb60c1c3ec482b905606946d78b1a9da314047684a938b8a2a4a20ac4151e3907ce16581f293930fd44e44ef3848e3bcc12241818b52060202fc5e700bd3f7e2a692aa845709cc1154fd381a64b1233ac0d30ce914be2ee852e965f13f4842905122ce499c1a481cd0ad2278a437d231165d15a62b18569212d20ae41581ad10dd3b3617e81ad0fcd326e64d8463232d326e2388ab69653170c5944b638ade3dfa534c34f069a29a408b8b6285670e8c1594a938b96326c919436980a20da24e5c5cd0672105490449af869e0d3455549a780520dec4d74435822e10d474a492785ea0bfc4da46878d0e249c17a89a68d0f0bfc343417d869205f2395c72b1526272a395c2f10e552a367668a8d05e6271275fc0b71d7d0a6e04683ae846f08dc14d473d824648c41fb873c9f8b46042e64fbf9f7e1ef417a87d89ef30c047bc4fc188ea118c5034fb986023ee43df4f9b9f360ca2402c30110093a2e5128475140135262ec85db14e91fa66a487e9105503d62e385c90b8203d46d1c19d033618626bcc4e71e6933c66d189c6996f0bcc17c8a8e958f2b4c2658ac697d70ccc05b8954972333c465b8beb1af12dde5c88b76864f0c9c189895494ef175c53b4df387da411a3d1ce8b0f460bfc3d2493992720bd4179891c927324e417f898689c7138c1fc901f2139277601489af87f645aa0cfc329033e066c229494b929626bc17a892e928325044ee8df312413efe1818fbb85ee247a7dcc2ff20850856151821494ef17642ed8a76998f13546634aa385e62a8a518c4b314613b6e76d82409f6f253479f4fb38aea3e0264dc4d7193525464a88fb094a326741798a509937326c30c4fb1926a0bd44da44dd89ba331a5fbc5d317ed3eb606c8f329ea32d440a884d704ad1f563ea8f5106061fba589c5f716251eae44c83010f55192607e864892970bcc17f894a9f4f038c95f4fa5818613a2518c5c709ae28c2130d02904c1041e0738106992f17bc64b90829f33012c027817e9f2b03641214f8b833a0b6a7c3c3171d9d3dce7678f63862a161c5404b8586b22e127abc4e11f313d4617f87d49e7f24c417a89b0929b0bfc179894c9e6f27c40b483971435254617f89509e3f0bcc4624f1d81d22a5278dc0c3016e0a5a1bcc3791159098613081fc9e2b037c14b4b858a020d7c5c24ef99de204126a3d1e51a8d3bde4df82f11351098613082409de317d48e94ee7834a21c276dcf33048535462b585d11aa13b666388d29026a3682768c50303653b3e1ed80c49d073a0c0734b4d8bde0c5c5a64ecd85e20be44d74ec98966183a0f1c02b0032078a75fc4b902a241d2271c3f909c50ace1f984b50566039425748839d7e0bcc17f88829d87468c7cb92a29d7f225c17a887e9d7b435445148ff82fe05e447f8e9d816e3aaa745c2f70606220a742c5d30b9939662e983f30b99391e6e7802c970b174c2d68af296ef2ddc5c24e35862a0312719ceef02d133fe07c81a519fd38be1ee80c4994309046508242965723d45954e21823604126e7d25f0841369e47a848716570d945954d4985fa0c044e24d4781c61a72455c8ab23a10c3618680c49a770fec3804d2d813e0d92690c0f724c1331e25d8cc699ab121c5954cc7890e13da64cc0a5098a05ea3bfd04d0efe1cc20bec4c502f920e641c883698fb174c25d8f468f130fbc7b94757848606f465044d19eee397a1aac7570f0a13443ab83550cda1e223abc75709a20d543368564842b085463e4c679d4e156a360c7f50602262a268c4d105ee1b02405c58b0c2d1346268878910152fde1f88700975f18341234b5d8976391a3a4d2630e912cfe0cf84e89607150429b927289a32f841aa84c30ba6183c2688b030ee22d7474f8e5303c22ebc1e4807704362cfa5d7c1e1078e01d48a0891b24622cfe2c18b3f13b22df690e8b7d1b2204cc69d49d9839e07444ec4b7da43a30b25aec4d117c20d545acc48d00ca2d2e302832a968703545a14b3f85ea2302581c35517c22d2c1ef8b03167d2d2e1aa84d1091a0f7a3cac017043d13461aa84c30f2a13440808b5d16b2170c1f98b4a96b30d543ca84d102022d6426185d30c1e2df42f683bd00b12df65ae8355098605ec3ca84d10202174c3078b7d168e0ed431c4b7d86aa174c5f0879509a2040c2618b5d02f61c840808b590c1e01641ab83b9005a07145a1837d16fa185c193832904ca162c3b182e496fb184c2aa85071a592d0e5a1861896bf1d3c54b4b5d86aa1e5426185d30786183a5acc4c30ba6183c1e1817b16b63ebc7558b5909be099a5adc4d7076a24ca5accfaf1d56030c5aac4df0b16186a5a8cfaf1d562d3626f861889a3130c2e9860f169a05fc1e384d112352d361e18f9e910f221c44d47958f2a0f7a5a5c17b1f5e035430c4b498652487c1954b479f5e1dbc7554b4392663eba5a0c425239a246a3cac3550f2a2cfa4a1c2f312852cfe26185d321151e563ca836e960741345818aa594d61cc419484df062225923cac35517c23b747518aa50f29)) (q (ReplayFast.packedGroup 6 0x29e42ee8a7e831b177c2f08b9682c305840c64483890611c44b94da181be0f826ccc31302a92d56061831316a935de08b8d608d5f0e5c3574b3f9f8e2cfc74842d58bde0b5495f861899fb123472944e39c3e138a65dc34504ad2d8665d8cfd000118ee7b38b6083d318ec0f486169a173ebc75581990c352d8675d861882b305640cb9284969f13948e14b1f9922342a425c34b069e212a521c02506ce47ea43aca43149120ce58f8833035a21d2419cb1f10652cb65b08b2d072e2d3a6b3c1af018934ee15f812b17cd34467c284f3076a12a2681d06b0a2612aa055c0ab02fd34066198d011b3502ae74e80aa868f172c1a34b71a53209025b3cb6717120d2c1a78b7096cf0d341a78b66963f069c0d28b1e9a030e1c6ce4cf5a2f608fa674cf7708ad2cae2438cd5066a2caa5f1c3ed20c5059e0b38be29233243c48c4cb19a8a081c6cc45f18be2399c2cd4be997d22f8c1c38cbb000232c40b18cf499cf337469d802c996334041c38d02994f2ff41028bfe92e345bc23d8970994b00a41b34c8f991e0ca2644c4c3098a0d8263cc22504851be670386f8989f15ac282852897232a5c7cd416782ce081c5c849a38c9a3d642d6425b84b6268a1c2cc51070a313a39acc790e6a31241048dc098f3375c6538db698b301441b34c05980a08246744c059a3204ac6ab45438702150c1be41e78a4a079a5fcc31101892cbe5978c52976337f46fd838718bd2d0e7008209165f37ac1c38dec95e73e144b485768a87150c7bb4a89a0e6414251ec5711f010d1e2e4834693eb48b49218618921f23e41cb890e9347268c70649bf8dca1ac21e7c4b3079d07de0fb9272937b09942c549b9860a4194298416f82de0eba4d1cc71070e38524c4d07d1a2242b2230c34b08c10f2e1e5858e930b13ec63c48d799ce30e242bc34b06e21182416caa712ce2ef20c6c18d007d20a61fb8b42831b3d641ad84c10ae236ec877804b031a4a54008482580520552411c5ef1cfd141e77d850715e5207e23f84ef1cee38da287c6db0d66143c2d8c5b1081505f674c8efd01ee05f23ecc29f1c391eae044808504891cee23c89de8e530c044e046cb85e62a12322ca891381125e2b991c4872335dc37f927b01890b9e2e28d7d194a185a15cc85110ae0dc441b407b80ea01ec123425987de404a0d1cfc113ea11a44fc416186b633ca0a0c141090a2f820a0c1411c65050e262905e828305040a182f905e2261a0a1c14113120bcc51e414199121f0c0a08c0519122fe412c814302c2176c2fc87170c4617dc1738bb104fa0bf42c8857905f23b54365416184b22fe46448c050282050c2ed85f90e1e19fc17e82f91dba1f620a1c5f705ce050c2fb8109176209f424c88d71db1050e2fb8bb105fa15742808c6900e6268c17c8c3300da1f720a0cc890f8630146448bf904b2176c2fc87190c8a1c3c33f87170dd617dc0d181410ae6176c2fc87190c8a1c4433b85f705ce1eac0848161060226f44dc80fb00da050c601816f00ea00020b0c82319621f6a0a0c2e70f5644f4416850118d201cc15c8301137201b459789bf022e04fc0a08c1d02c22eec61542b98fb6207c14f806d165e209408b8e95183a2eec78e8c2b18b20bb440441a38bb6068c2b985f90e2219dc2fb82e702121cfc24c8cb11a5236840b687da8347176c2fc870f0cfe1c5c31186eb0d4217dc17387ab227a20b42808c6900e61cec14f830105721ca424b8829103e10a44c2806d0b1e30cc2ca83930722068c003832f21ad32264a08c8917f233e62e8857322e532c62ed85f701fa32c46b18349039a3452665c0a523e20462644cbf904b22504605c5d125360f7a602c2590e552fe612c88618bee157a2dfc07500ee05fa12cc5bf10c20962597d055090e01dc638486190c217dc1738bf917ca0be459782fd0bb617e438b86eb0d9630142a687ea980b13fc78c85308d9717dc24a86cb0fc52fe62ed85f90e221acc60587db17ca26f467c8d6713812f962b58f7e943339140ff49c381fa1cfa39dc7db138626e40d3873a90c3176c2fc87190daa286417c82fd1f861f9a24bc5f7092e1b2c4308da097630be4597c2fd0f4928666058be493470be476645bf84b216fc46cc4bf20bd23568b082008b7f250412c85f705ce4a742df8a1905f22fe424c8045134516fe2fb8259253a176c2fc87110d6619dc1738a19039a417c25c85bf093201142a6879311aa236407e88989433417c24c8a5d1ad2223c03a81751db1268e2a6879311a9235e7948dfe91ab16a48e445bf9ac6270c4de904513810c1e2b780b9051e16fc12042bd860202d212cc25911aa322417c88d484b3235415e82590bb617e438886db05f20bf439f90870fb909662ed85f90e22286412c42bd9282235418382f90bb60af2183c3070bb617e438886db210a0d2446a86ef07e2335417c9261128203dc6d782f111ae2cbc38c8645035a2ec44d14b2f93ae459c4f448d7913a459c44d430791aa301446a85db0bf21c3c33f88d705f23bdc18382bd8bf21c4436d90850dde36bc59782bc860f0c1c48f9151112d235e336894091ab23542ed85f90e221b6c665905117ca0c0471c48d5951a176c2fc87110db63f9c37784fd20a242140e683490ad2176c27e88d51e5a45a44dd48d591ae459c46a4fe79fee4144442c88511c207444904fe5a456) (ReplayFast.packedGroup 6 0x17dc0b8828d12ba010418087d30f4d05c60b7808d1f7105be046816d112a1ef46b48c071b2e023e4ae804102dd02362ed8c070f7a05b46b481a1011e30dc2fc87110d563efc4ae808d008205bc44e91cb113505be146854d01ff07fc2fb87d2811f1ef40d0816d1ad2023c3ef87a50a9a1fac2ed8c0702d205c42fc87110e2e1acc3758b750fba15e41a58e751daa1f8a047c7bd0342176c0b68d690ad6301c2e881710bf21c44359808f113a226c1a580fe811f301c0b681a10f7a35a40b885db0bf21c4435987170dd61aac0b4854d0ad617440b7808f206a257430783dd13de2e42047cb750af23b54047892512464424494416f93da276c1a5826b0819023e2b58b750af23b5404783490a5217040b78616811f39cc04789e482e311e4231817113a506863de81a90bb605b42a68d6903fe301c15a85f90e221acc18081a10f5e1eb41a5879683430c0c17f83010f8a1f1c1a581a086070a344ae80750e8a395c39a42b588f211d441e41a982da1ef46b481a9180e1ef40b685db0bf21c4418086b30a9a35a40ff856b0ba217dc76482b5051a257403a87d30f5e1eb41a587b2856b0bfc3e287cd06961f1a0d4cc070bee11e4180883902e33b542c38171044a266a0b8cf6b02df0f745af416d82da20143de816d02de345c500416f8bb61ef40b6816f13e21cec4ef85f906961c4435980b1081905be0b6816f06021fbc14f85db0ba217ec38887d50d6615cc764886d07da1c1c27c805d10860d2423c840682df176c0b8830102da1f5451289f102de277a0b8c5db02da21e443987ef0f7217ec23a829f0e2e1c3c3ea86eb0cfe05c443b81eb16ea007c15a857907d60c147c9886682e3140402e8843069224420b6c7bd02da05c40d483af060226340b483011c2a17442b98ec913260fb41cb830317562662181c50100ba0c0c4c543af90061f5c3fb8fb90ba215cc76487fd07da0e5c1d78bab10010ebe280805d0fea0c0e1a48479220105c60b687bd02e206a671a898e82e305c40b68301132a36e44c684750bfe1c4435587be82e305b42fb87f70ffe11d42ff8db90f1e1c442b982730d562eda0b6c16d06021ef40b885db0bf61c443558847103e1daa0b8c16d0bb617ec388830107be1c5c37586b30ba205c43d7884f05fe44f43e3884d0ae61404764805d106a21241a4827a82e305b42ed82f305fe0c040b887c0834324443aa41718bf61c44355881e82db176c2fd87170c46301c18d81691c6e273c0d08b9702da1f9c3f5858f08ea39ec2bc8f2482db05a4603831b0bb617ec71b89cf03422e5c2fd87bd060617dc87d89310a0205b41a4805d12460d2c7c8416d8e321b5438886b30d5610340b68171075e13bc4f441a182d21c6436a87170c461cbc39987a50f9e0c0c23a858f0b2a13bc2be857f0352068475a49cf9c6e05a42ed85fb0e221acc35589cf1c8a1f7c3ee834b1c71391618182f70bee34542b9891e939f38dc0b485db0bf61c4435986ab0692273c3ef87dd1c7311e43848e75226a15e43f192930fc9273e1a485fb0f7a0c0c38886b30ba238e449289cf0ae611e47648e009c7317ec181871105ee1aac40f891e926317ec38886ab13da207c4984e378f7a176c2fd87110d56278c3f0881f8ae6207a402c805133938d618087f89c2b0c0c48e47cd8fc20c0417f8ec90f991fce18082f30fe538363eb82f7130d1f3677e87cc9c03278c77e89e681ff3b2407f4daf933a26344cc81691b5e264a6dccfb91b2f410c48e47cf8f9e229206dc0db048d35661809240922317fc38b86a11b71207e6ac85f7176d1efe2b985f7133a1e3c1398bb68f7b1efc60387bd0bee2444706416f8bee15cc68a83490bf61c44355816f103d2ede123808d22260eba488c95d13360a3403a81c10fa70b943a247bf8f7e1f4c3d4c2f30f511f4e18087be8f9f0c043da47bf9c021ef41138c07063617446cb88a50e5e1ccc3d288950bfe176c38c86d509de06840d487bf115a266c0dc88a31a1a22841f885ed1bad1efe2ff87190daa1e3c5db87088f7b1ef47008da08f7b38043e78e0d1c2a301c3d187bd0bfe1c3c33f854d06020ca43df87d3060a24423decfbb0f79385617f8fbe9c1b38041ef4b0d8522137c5864e018ba232542b98fe8992b32547df47e19ef21f8239dc73b14011f3e3aa847f1c021f3c17f87e69c030c0c180892c918b0ff42f68fc481ff3bf407f88a28f671ecc77e87b0836f2dc40db80b90449230646288c1119209ee23c8efc84ef09dc13d4dff8a72434a56cc4b71eb528de55a839715b102f60448085016602f451b4dfd804200942014c63862e38d218ac4f312d20c5430c4c519f5a415a591c0b709d1217e2158c51040a318a13bc277164609dc42f4dfb837a3e0a22fcae31582117c5674ded8d661b3a527c1c11aad29063db832892e725cc56e44e38bda18e427084e285d71b0c37782eb21f91b3e36786fd1ac925ce5cb8ade846f012c11b45678ade0e42175c2eb0acd21d65238a4110ea25cc5274daf89fe36ba6ebd025094536ee188920c9b6f0a8c7914daf8af60e5c676495f872e164a42fc27912bd0a1e2b780b9050e09a476d83c10485214e42f885107de214a2c9d0710b2644f24dcc4ff137219ca5cbcd5d202e44f22d3c4fd1fda169a53fd22d0ef525ce1cb8d2a90bf0fb41f5885e8f33132c3cc418d831a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a60438089010a40ec1224825869e0d3458348218026290a40bc089168920360d48140808f011c1b347fd86ce316405047ed996e33c2399c7d3147d06a639985f70a1a1fb440b81a90abe0294146895d20de06ec2bf81e48d1305940e98e6089070ef48b941a9902e1fb4399927903520f0c4028b5b09be2f3a0d4c80d0e66205c3f6850d06220c4c2418355090a2d7c34485ff01361c443cd86ef02022d1c31c9293072a15e48b181a889071fb439988170ba6120c2628f5b0bfe1c3c33f8311060a17dc28682e506560a5c04d87fd1106074c49e81d1123e1e7449448178e661fb441084c50aea02947fa817b01ca205a410c5f71552203406f8b5e903f200c3a54817a3e2042c00b8ef2901b17dc77447bd8f7a2f6a402d04d07b21a9e3538b908ffb130c2ff8e410e2205a47de81648cbf1ff4142865e900700ac65f47ed8fda143443047fda09a2a923f9cf3d23e102fe78380bf02f11fb62fb850d23b61f9e0f082a28e671ccc3f384c10ba6395464a47e78fce206428687f30fda30423f3c8190a1a1f9c60787ed8bb6499c1aa47eb85ca01c23f3c7f31c191cce28687eb0fce1cca3f5c3af0fcf1f9c18087e705ee1f8c0e687eb1c8613f40b447eb8bb6261a3f3c7e3039a1fac3f985db0fcd1fae3eb85db0fc607343f3c5fb0e221b6c28b834d06a906de0db8ef288170d4420547e38546301a241c48305fe43d239bc4211b9e1cdc20f401ba362006a3f0c4b91a051f561ad89a285cf071c17341cb8a12072a3e9c3f51ba110d62f084348f9f021c71747cd8be62c0a3e3c0b315e91f1618d8ee68e0b0c3c64b465fa09a197a36ec6dd0e091d2625a87491fb11f0641283a28f7b0e1c5ec47b384ca3c5232ec65d248914c60bd817f01ca3eba151c53105460e463e8830f0b3e0ca2151c7bd0bee0a8c2b7828d206a320c54b81f885470a8c2bc858507221f0453b8939110617ec3d9871702d23cfc3758b748f831c942fb82e517d50a8e02087bd05460c4c3a785f705222aa23aacf6f0c290a8e3a785f703f23a9c30b8f930c36175426487c11296220c3d9816909fa42dc48f891d124a24a449582a30ea91f0675f82908f7b1ef4298454b8a9630223decc950bee01043de8f4512b91efe848855a8f7b40d41ee8a9718cd1ee618087a8828f051c4da47b383a640544a642a1853e0a84458478f85e6230a3c4d04d1acd1cee1798aae8e670bcc180880c8a970bcc18088168a63010443043af8fbe0bdc4d243918082252a192c1d312690a6662183871b8907e6172832483ef17dc2ad41b1a5420d0a0b8c1d5111901062fb804102e2003c3c7850100ba153405e81b118d20d644b385f30a020ba40fb8b848363003c280878f00ba15cc2a68171008242cc2f98ef3009a14c41b18b7104820cd404c82991e0207e42a5405585e6326a007c3af008217bc3c4873302e217442fb856b1ec61e3c3368d6904c2015429482e90e76003c0cd839080ab19b45ab866d1ad2089c2b585ef0562143413084991d5a0ba46388b871b8e378401a84a3036237dc0ec80551d6d1ebe08d853c8f5b162c30a478f82e225023c4c3af11b21cca3b5c2f113751d561cb8788836f01240db473b85d21cba399c171180d1cbe2e388208cd70fc41ac8ef108270d7c1ac882c82e301040b884130fa2174450684bf1ebd15fe261810302fd15f6261817b02fe040475541a9835205a20b8c413008215f42808c95051601747d4857f0ae60914280805d0be617448ff8171204915fe64a85730afa140402e841305163ea41228285216608922bec4130bee3254146855c8a6317cc8598363066a3bac6be854a83970a940e544ef87e23f2c6e780e11df1118e38b862309de2542209c041061e0ca2206d18d257e0b42181c0b10f9209e43d142b589c2420a0ebc1d705e619aa0b8c4130c1d023682f855c808301042e8808d0986322c0b841a18b8620a2046c08d008217dc0a081a1056a05c424b8a51060636bc179887514990c0e2b985d10bd63f7c859869323fe027c1b142b5834201040a085d10ad635a43a08171056a266a0d0c041028206840b8857308c505c649c808d8082174420685731ef60c0c0a0840d011a15cc2ed85f70a62163468a85fb0e221acc355858d069217dc46082f302e22272298c3791ad2239a277c4ef05e60bfc4a6927d129d13be0b4927d1e7d118e64183e286070c0c206c08d11050ebe2fb855c8607125c02040ff85e6251a046c5f7011a03fc0a0408d80824a740208d69011a23640a0899b092e0ad63f68224811b1744020856b0e82153404682b5053e0bfc179894d128e38744a242b5811a06a617f8ef48343236402041718ae634548598349053647fa046c08d028217dc07f416f924a0bd44d2416d92560bd44d540ffa4962aa2046c041253a05046b488e70bee010446c90fb0a9a010446c856b0ba21d042ed85f90e221c5c38c86b30dd61b54046852909f217040478f3f0a6215e48838614811f27e44f489d7069647a2046c5db0bf21c6436a870f0cfe1c5c37587110d661aac0b483491c0247a479f84ed099244d44dc89aa8037006c496404182da1ef40468d69180e05bc4ae8041011e153460380ff0f61023e180808e81ff0a3407f416f8f7a02343f0408f82da1ef40468d69180e227c04787e0811b05bc3de808d02da15346b481ff180e) (ReplayFast.packedGroup 6 0x62409a8d13099e038c067805700722f2c02481c9033606546c1811d2462293400680a91cda041c7e4841b20da0d52006c3d11bba10a403f8dd901860124042815f0016071c016832d001a0dcc34c8edf049e374c118821e801b00e45e5906d1e560efc583400b9bba01fc6e6825502963c8431e800d00161a64337821706e6089c795906c823b06546c1807f033637640618049010a378c0c480e305620a944b3811d020a042c196815f0fc2106c1198dcd04aa0bb40a68ac3093a377c19e8ddd07a241b430e414d85da01fc266814c8467376410f8227046208cc6e983230e8a0c7433a88dd0996236a0e4c049010a17242e28183099e038c5e58b331b1a0b2c15282d90852110c6ec810f02160cb46ee83d11b06106c03f906d06e61a647908edf1b9a09746be8de4834b14943a241839b2a060c6264185888210e426840959952376a040c6691bbd00e601c8de501ba313402b80d919a200c403e8d9501be374c05b80b3179604ec2678135166637846898d9301c610a4221843f087611146ee83d11bc606240c280950c4e18ac34a8fd301023d541b98dd91b9a376c196887703920144016418581ba31346ca813b1bc2133c05b81351a26364c22180e3018f32a4836409580ae037406f80c7016601bc3a2859d0e960dbc19682750c3900e606e8c4d1b2a02546f080391bc6060e2678135087e3e9c6894039812a378401c80df1ba615e406e8c4d00ae03646688d95016e0f540c48a6f0d32060c83680dd016e3d3c2674183989a365426781351a26364c214844306ee377204ac0dd1b2a04ec626403981ba31346ca8b45168e37741e980df1ba6094406e8c4d00ae0364668807d1b2a031c0c186370c5e061402980310a4a0d940f18227012a00e41d48d13083620da0c2c07d189a015c35286710c6e18bc6e98745034a36ca0c1cd950312060c0c28de31b060e6c6a9436586ca192c1d486cd1a252d1e06e8fab168e110c2674b4781ba31346ca8b4582763782599cd95189a133c09a865b1a252c7e2f18fc71eba185a58ece7f1a1525865a789608a27144c8d3802c95ff138459e4aed8c0a193c39a471b82321c6c8374a358f6203e444f47158e2a2bfc30b42d992ce0b624e8c4c51fa9116622c8aec8b63145435c85b08e3b12fc4ae8f99073911661798a3487630ec4726845907be3d0c1b091910e3a3f821e6c4c9079a38aa046c08d0ab51fce3f981e0906f14941b0462d8c5a1f7407d89d08c5b3f8c07c8836885710ac39a421989ae12f42de85b9095639fc30c819704e225a2049c331075608643168092960f0f84030924682b70ac408b86050702056c7b29231190236b409a8d3282b718146b740ab8156056a455c3ef11552c162428354800334ec0008b1e9303005c92943779eaa0ddc708852d1bb524de92e898124b6436c49b4981922e496c4c04b038ba2438226ac48b09a92abe7af832880bf130c02f435987e212242f3914122ae0d6454dce5b0b35274e4e982f315352a962a7835495472d3461880c485c70aec1714a9d83ba076c0164a57a2ea22ba4e2caa313b5256e137854124a907b6126820503d909fe2e6851b0f3d0696069822f1e5e069413f48e182fe05ec072923c90e3222c0d68835906a23844e281cf12b51f1643887c5034e2c72528cf2700e602dc00a811e949b110c09140cd8bc60d140668c3a9487014c0268ef291ff130c7ec915712360fdc47f48918336364a40fd031103d221e4488886941b31bc639849d185511a62348e02900b135c40248078602201a498ca5305e6267a26ac4d51d11217e7a18ffe863302e405b8318819b066c65d4081819a02023a3c0e7200d10b678181bc87670ecc8b6442b926210ac3a3820510be10b460c4747988e10b460b442b8856082c10487468eb704e43ad813319c527e68f08caf13f21d9409b8c1493f332bc5b28bfa91fb119423588fc926324c42168d4b1992306a4f2cccd0e69273e0919119002a00a421149c99e4e01cc05c90a4937336946d683871871268e2d08a9c86870d0c1d1499996460f824c6c56f00ea3c9c1478246930f07043db823e929b00546524947817202dc18c9148920f22dc08b890681b701d406d8f26928b098c748493190be36fa496c68f245e3a42422cb05108a33fc4f049259a4e300c1c38d24923f283454e42998532370a01fc5ef061e1034841400f807e003a427c5c3109d0f466ee83d11bc524464738910923b471c8d68e90922315cc77947af8bea259c3d7802c86bf15cc0ee835f1a29239e2b9850503b614a2471c5c718d216b2461c4b70ee121d62fa88749183173c94d48ab8996295a416c2a71059113e0fe8f03089d1eee47182fd0f7520e62f9883891371fcc67a489183a60744491488d83a64a321c7c37117da0e3c35b4325911a0c94448488d83a2075445648859d7a43540e8892a90f314ec90b4001800232441178d1a90ef10ec167433f81c20cfa16ac027054a0b5243ac2a723ed21ce07089c890db0d0c1d048678bd2173c427c5c70b9622aa424c34f13c5211e23d8796903b1f4c51f835d0206109a211cf4b06ca108a37dc7f1136e0c0440e442f885e24dc17a89b6885f0bfc217452fa4fa1bec2974843a04a2dc241ec30f187d20e680480e323a120d62868884905b0ff45994315969a17bc18a457f813e15fa086c79f0219)) (q (ReplayFast.packedGroup 6 0x17e417988130e221acc38783ed1dfa404c1a587f6825f20ec41f87dd0fb21fd2064c2eb0bde3862041c0830571023641f827b10d501a6643816880af154c1eb91a90aa6153422c800700ae0dc40348083173101a62a9854d08b2001c02b837100d2020c43484bf0119020e2ce8ed480d3154c2a6845909fe001c02b837117ca01a41808a1d140628441cb83ed06963b542038579164101a62a98be50b3a0cb202bc5532335001e003859d0a9a3b541c0403785ca0aec782400797ca154c75982eb07ae143418e84f7215216742d484bf064601042928fad065e04ec0648007090a01a44dc8e1b19be389c03f812f1b12055c6b740078276020c02b83411c36337c7138dad1c52381401b8331075606241e68691000d0d0623e8b7b16620e5c592432f98fe320463b8bf1090a11f41d58b2486470c8c640832d9daa1952191c13b165a01b448c413b9b5604ec712431d8ad61c8a176c30110810bae278905e84eb09d47578e5a85b30dc45a18c80852f28dc57742759cb6393c1a0852884e31d1452b41958b3a065212ec45912120dc447842558ba218d2128c93d112a22040ea88b8849f1f4c723424982820b8449b8745053223c2119c73d196508c607d80f9131d087e0bd81f10127036404942178b861e220e4c07511c1051e0b489b5028e28040e48a1b07da21842e88927103624d4581857313e23cdc8b98a251d1617fc38886c305d6127c718857909923cd450741d1a2120dba0e4c86112a215cc2e887411035051e0e483df028e12144ef414783a207240a38a1b133a1ad476e8a3109ae283c4ef85f90e2e1c3c375867f0d7a085c1828e95086a0a741b88e590bd628ca10bc61b04ce15e451984a1115907468bb8147107a286a0a3c1c903a21fbc76e8a0f07de051c36287130bfd051e4f88169028e38ea0e8c1c90ece1cac0e88a2d03522d3418782a315ea07820e8c4bb24f23b7450783ef039227c47ea81690bfe1c443618e3b028a41dc06c817a8393206c2e9929b1f61071e2ce8f631f0e2a020d2ce9103370f6c54b417d87da05f20cacc6d18e9036e02280da83070c3c3bd414d9776490c88c84aa823b22840e8892881d312f425f87e2818f135c73f82710c31016e02d80c71c922d3c26291fb12c20f6c5fc40c780b613148fd80c701d23d045a484c523f6008c06f8107852e2a5c7b6405b8aea15b408e85cb07f2100402d81071e3640b478b870505ca037c57e41079692016e08e840107e613148308581029a36ec02d81fb002e041c194818301362a5a0c1c10b191d041e02d84c5023a0fcc2ba856d20c23c6c78b405b829a131408e83f30aea15b44029061020e2c0c0f083ff07f2171c42d85bf03063c6c02d418395da1d120a6c4c5023a0fcc2ba856d0c1241842c08b0303c2170c0f485cb0b8e24b4850853303e2129c59e411d960615d4304811d0172060c0f0814d1105060e0c187d112b6112a0c1c2010bd620c20a6c11d01be05320b1cd4d188604bc6c7414d898a2014581832b0b7e15b41da8f57029a157a08ec4c523f22d3c402856d152e03149068107023a3a4457f826f137a2bf40638eb3029b0534302841f0c9d0536302873482970e0c9509130823b13145a791f9152e15b4062920d1606155a083c575110503a62b181190aea425c6418e4b04be2d3c57d40c7960613140f080a50aea392c0118b4f1532275412140958bae118c2fd4093878601ac7ed408187760f8425d836080ff058c049407d8aba156c2d481a480f31464073400b8016365201cc49909862d02018c109020a03a420f400d81c632a2005c00b189a00e4793400b80ce04d409d84cf1a263784071800d0016110c52688390701002e0068067027637840c18de3026a344c26780e3019e377403e8d830062002c084840508361c2c6ed906d006e0cbc08280e1009233440b1809306a6377c1d483a08017066c0af80c31bc6062407180cf1952002c32c81228017019c8368ddb1bb2360c1e88ddd00ae2f2c214843b088a041c668917b001500c603e8067027637840c1800d026a344c26780e31796048421d91b50062334404280490e022a9c8958d350ab500c66c183d11bba378c0c480cf02c600c40718121085201fc02b8039195204746ed8f5501261a6403c8dde80fb019c09d8de103060f446f18189026a344c26780e3019e06540878cd1258e47942148ddd01c600c403e8ddf195204746ed9223075636d203ec07d23ca10a40ca80e300ae00e4654811d1bb63d5434c80799dbe092457d400d80ce04ec6f081831bc6062409a8d13099e038c067805700722f2c2e285c9001a334403e8031018e0ac416582a51952376c08e80811bba0f440a580951b0601e47cb819523ca2bec8d140959bc6062406781630129052e06182491b1a3b7c21486991ea902560a28dd90062378c02b80950296373412a814c829701f410f8d7d044e3794048825d0c3d020622191e51b06058c0498080823b038c6548ddb0062019c83684430cd20df48f28ddf01c2360c0af8092818f00346688067027637840c18de3031204d468984cf01c6033c5998eff177648c452680c31b0610a46ee83d102c6031c04ac095020f360c6ec803100fa378c02b803901263d546ef86970d3218bc7908edf01223734127825d044e374c6f283a7052d00362e485c500ce04ec6f081831bc6) (ReplayFast.packedGroup 6 0x23c0638581144d031e0778a1f011e006c6c085f7018e15d43e88b050af217fc2b0871681df16340f1801a811f03bc51389951aba1c4438b86b30c46275c13b91bf21f6085c4f4808f0b1e0d2c2bc929304d9085e00d82170472287a13bc217143e006c2b99279184d09b68df8a07034639ca077c0ef04da46fc10b8a1f132a006c4618a13114a0fb42a78a2109fe15ec2ef8db700b909b600d8217143e15cc1368f8113d109b600d8217143e15cc6148a13072e085c50f89950a9e28842c988a4842f36040d48a270b1a0f7c2e7801b1186284c10b89d7237e2f7c5f1417d8d661b0c0be426785e2017212bd1bf069e281c62e838e849313ec83f86e10d460d341b8868a84732744610421985ee01720f1c05d1816307a063ca2713d214341878c27054607841948a83047249e48df406b83a6145c82c82ae80bb031c8df806b153e01745718abb0bfe1c4435989ad0602205400d89d115620d2c423405d80d6154c035854f22b22a2c4d68add15c2232c035858100b9031e61384c300d61744645801a80d7031c5718a9f090a2b6c03589ad0bfe1c4436d86b303c6130446581d30a2e3a84611834901ee2d02063c06b135a2b6c54f80c71fe106be036914e818f26b40d789ad0b9e031c37086b903c6085e2608e5483c746fc1a78846818f414456f406b80d62b8c4d681e30b02031a0f1cc27153e2b6c558834d135a292446581d30a2e006c371867d1ac603f48df80c18cda0f7a035ca9f156226b456d834d090a17fc38886db035e145a02eca490a5601744b98ae280bb017429580c1153d017652482ff129207ac2ef9185153e01b403591bf01fa11ec33281cd00ba078c27f8ade80bb0bfc4a4857306920d2c02e8ab11cfa309a0f1c7970d72308c2db849707da2b42035c48907e201aa060cadd14922b14060837108de056a0d7c1d31195054607e8d8b0f2d043e2608fd4818f0be454540c18ef20bfc4a482f91e9a2a2a035d26d0047154c1ef401d8046135c00e806b01060502035c02300d6007468e40238182008c2f5904f14d6007426b80c7021e0c541db8b3a821f008c0608c930b12135c133904f079e065c59340c78046135c6498589209e099c25984ad032e2c9c060c0231926162426b8267209e12cc0608933095a065c4b480c68183008c06085010ba212cc26b926300d6324c1338a6b0bd6424400e904f19523f5403b8293021e0c541d183431c3e355417182c90c1e148c0c4874504ee2ec4478410f82a2008c06085010bd62a4c72c8108818303040d7810907e6043a0d7c0c102a301ac535801d0a22043c1f98494821f008c26b82670bd60074919819704ad03060118c930b12413c5a689690182031e0358a6b1aaa12541d18f8e8183135c0118c930b122d348278aa301b229ac06f84b324c617ac84885d307e62bcc40f8cf480d7413c0118c930b1201ac0628a6b09661e3474d85cf0bd625a406e8a311b1a1814004802314d6324c2a0860500d6173c82784b30f1a17ac2c489691462363426b83cf018a037474d801d203e3d4443384a907463554321406b8046135c84884b304ce065c25692470b9e0eca011d04f09ae008c61d921300d60f74062819702a101ae01184d71679008e011859d0ab9008e03584b309ae39fc2e184a910463f1c0118a6b0aaa39ac1eb8bb280d7135c7e388231cfe170c25984a9004629ac0878e6a804729ac259802307ae01ac2e185b91a2101ae063858b1cfd008e01180c100d60f3a060c4d70966170c25480e1074501ae26b8619018e39fc0cb87cf0b15008e5358077003a135c25982170b8616e42f185ed0bde12a40d7923b1a22008c95a83a30182327c035800707c503062e181af209e1a14580858a80d7007426b861b193e0304131826d00d6078c1244217818e135c30c8217032e1f3c3d64217818e135c3d6815187ae0f3a087d0eb19e5015e4e187da803b043c26b84b3003a05443aa861b06262d7c1ec805682a3007426b84b302a202dc1ec8057079d05460a8810f16be0ca20a8c10f0b421eca00ec4d7003a0ca430c861b04ca037c10b401d821e135c8418b5f01be0cac00e8fc705c9007600e904f0622135c1898b27021e2d7c1ec8a31210618440a883231cb105466aa83a2803b043c5af8a6b09ae037c19589331f1e0072087c10f209e086415c410f84f6135c841904f02a22a64195810f0bc60b92087c4d705d6413c13d815115ea0c448418b2715320cac087831d05c90c8e95083a2863b12cc2e78e9b11350bae32f904f04f6054454c832b07e60fe400e42198966086472a42b98966135c13d82b909520e8c0148155016e1a9a15cc5c30802366430c427b89ae12cc91984ad07fe38fc1d141899f9201020abcb5d0e62137c7ed8bce8277421c0b4412f9a62312a077c58d07bd00fe01f82d5235903269168328811b394c2f185cf09b63dac0468ebb01de00a42d18450811b114c74b853f0f21015e3e08f88800f17442b58ec911b2206446c83d700ae2f942a6800705ee0c0404689b10e223e8a046c6ab18262f441d789ab069644d2041d083180d001e1eb8057000e2f942a688d901060324097847902762134400834b0bb61894046413b8a9a015c1eb804111b22f9400385250106032409783a50f2613fc09d87a50fca1f7c3eb8397069607ac6f4413b80ae23641eb85d708f2))) (q (q (ReplayFast.packedGroup 6 0xc8405f81e10a8e2792085c4c507fa425472e86f28143153c04b88c103c23a7c39284c50b7e173c1948f1b04da047c050801707264504085879b13fe26cc850831c8727179c4d384c50b7e153c3fe83f117ee0a741c94399898a44b481d83c722810e4e8b5831d06923c4468f80f700d6252a18ecb0b13f102862f389a71e36173c262826d063a00b489680a1055217c41fc8eaa84db009c00a83fd212a17c46738e5d02f22eec869409784da0e4c2f385cf0de614e407380968727153c02f83df097e1cc426a80af225909b672985cf07260e64136832887330c9475d426d9ca60c8413643939d3e173c2e385c90be2025a1bbc735026e0e3a192c0ed19b90bde1bb873484bf074c737419f8882024a0c0ce9f0302276c2ac806d06b227f423d8b0313da0d2c1c9869f0d561acc1d68efd072a285c7c783de8303153c0c0836f145a01b412f805f06c228041cc847b18f63ca403a8045033e372449a425f945a0dbc74f85cf05ee11ec240825f14010bde26285bf253607841928c488303153c17b8ea300da0ebc0c08e9f08f612044fd825f811e09dc68f4181898a16fc751806d0b9e4a6c7a081e1125e0f0c624827917e63194116818104be316a1d7c54f1d46017c4f5836113f611ec1a58eb318f50bde2f3854f0b9e3b941aa80c700da12044c481e305ee131494d85bf1e820784624888d077a450217bc05f13c5078e1d483de823b0bcc564409393a6024c26285bf03c60bdc2ba857103c201b400d848118920ebc08e8a08875f074c1d742f7898a3d020f1c0931a82024c2628731209a15c410f8559033236ec4b440939ca6180c1ef84bf1e82087c04980e505ed067e2df860d01b5001629580050ab2067c002844a833f067c002852b1d3e173c0f191190ab22c0c1ea84bf1d663d047af83d90a4627921eac0050a5610e42ac41e3833e3a7c72983d503c60bfc8ab89d30a56173c49d896f03d611ec07e8d190c06489a0f1c19f13a63a7c72983d5000a01b429580f700ee0bfc49d829f03d6078c33281d312ea2c0c136c5cf04da0f7a0cfc0050a563a7c2f3855906b2067c58180971aaa2a6a1fdd16b2542396a0cfc00508d214ac1fd819f0bce156458183f907fa172c2e38e9f06b2173c23e8747139644ac2948eab207511f629585591606025e1ef8093897e3d047cf83e3012e024a0cfcf1b1cb6067a234c52b0ab2112e4e88cad07bd100636780fd147100168a1844b080211a400285a908e33a7c2f3819f0cb6047c1fe845113de3232002c469000a154c02f85e708a61bcc2d48479200e11c223cc9ef191d11c62958e9f06521a3c4f244698a56118e72d844f8bce3a7c2e7863313b9112e295844b0b9e3d1c00c80731d3e00ac0ff84c3097e193c2a985a910061cd2225c4011d6612e42a98e530a56450c4e983830802130c25f864f1d3e173c64486030b524584064844f070a2d0c0f58c7b184a29a453a44018b9e3d1a1eac44b228614ac1ea84010896154c02f846317be00148ea8e5306421cd43cf90071d7627e2002c075251e01dc2df8073000a12e400a918888c7173c25f8f46889714ac1ea844188821562222c321020e02e440544419dca10e658183de886b3a7c25f81791d662eec4fc44019d3e0f663478a4087ab3a7c295892d07aa3a7c4c881eb0a5615644e98b03232a183429085bf07020e121eace9f132207ac29585cf0aa6274c504806d041a24a42b782170472314c87c9173011d0f4e47483d1822e0dc423783811ade48c469943cf86021fea1dec3bd07bd0f3694d8882870b2cbc1c2838b0712379a1dfc30110c90ede180889e867f0cfc1be43b59e7605a21d7c1cf12e9055e32f8156874f121423889d287373acc4fc4377871e1d6c1bb812d19b10e3e6008ca70416082468443778eb61e2a03fc03d00fd0996132894486e70fc42cd43659b2230b409c8cfa86b7347c42f8fcc86a70f147ad42638b3e3a441318b1e868741440b4416186b605845fa804f00610d064498f6301890cc613e8594806300c421342dba3ae0b6a07dca3501f603f43d2407980a20384082807902e5056e44c88a905ba0dc40ad8894865f16f4594432d8bb211a2191c793130d0c76261881c8527170414942f7803a2d420c6ca7703190bae0a38a3a85c7019c65842b987f633a215bcbb917b90a4e2dd872e83cf014c0f3427b816e1f1a0a2c3ed11d2087c23d814522b909de25f85d3090e335426e877f0cb6120c17285e71e82315c2908b2a829f11dc0a783510d1909b625f8aae811b3b54245808c84af0b7475240ef80e2023a01cc0390aa6460a038c2f300b900e62fb828d206a023c17280710a9a0c1434780ef04723f5412b8b53122612143a291c90a4a126420c80391ab1095e2eb8257116e23ac24285f90e1e19fc15b8beb120d095e2fb874503d6149452f848500da472424c84190072300c07c87fe811f006c6c0808f144a031c51388a5049226540d482e5143e153451081eb01dd09266c087d1011e16745124239808a263210bc7930406266a0f1c68f185e314c09b813117fe3c1c60c40ef80e21a3c00540c7818e023c5128d810aa2288445289d70b0226542a98a1f0bbe281c12b824902ba27a2063c08f144a006c6c0856f0eba154451088a513ae16044ca8553143e0a340b485a70af2069494989e90d5e284a047c1691b02) (ReplayFast.packedGroup 6 0xbcc013802306c1009e474834b075212042758e9f07be16748b085511c460804466852d1bd5001600085cf000a009c44e8067018e01ac2a885531152017c453889f09f6053c45184b91e8d01ae1ef8067800a3a7c2e784bf0e6210d426a84c901ee09dc451889f028a45ca013c0010b9e0f34002c5e71d3e173c00281090142067c2a880670f4600467d983de800b00142f38e9f002203ec68f905500d60f7c2a88e4e8023001447688e90f4a179c74f8011004e01ac44f847b0d3901ae1f8916b015a115a008c34911d20db472785510a9e229c0088181113d004623d850f0d3e0e32002c8e91d663a7c2e78fcd113e03ec23d8c0d1a5e0d3c1a58387114e2274699854f0aa615c413a84d301aa0e6a000c005000205d40088eb3011a03b474f854f0aa201ac3cf811e80d703b474f85e50aa2024c2e385c90a7214ec8b5809717be01aa049c0ed1d3e17942a885cf012609fc08fc6070639024e06385510a8e024c07680c70aa21f740d3811f17be18b4682411f9a3e0f7a076ce9f0bca153c2a885cf02120dcc381854700ce2f440638093890201ae032873480cf14e408488f524a100460ba8001000a019c75985e50aa2173c0088dff00d60fc44fc925100a223d432683de80d701ac2a78ea3021201b4606847b10a90046035854f1d463a7c2e78bbb01260424076811f097a1dc40f084f71ece005419280110a76059c03680b517f9047e74f806b0126153c2a885cf021204dc08f8f670f3e0c9429d8065071d047e69e83fd023d04de29c8325023f181c08f40ed8aa20f7c2f289a70a9e15442e780ed089a3d9c13f879f07c614ec06f838e81db173c923811f07fa03b472f8d38812717942a78e9f1ca6086c7298e6909823a7c7e691910c7501ae2f2854f1d3e173c07b90931a3e3f341f88f43232245ac1548e5c80cf3a7c00085e502ea154400285cf00d6024c3168067069e03e4179880e80cf00140008175012617942a78e9f134e173c2a8806700d60bfc3e481c32176064463d81371869070e0e982ff0f92064462481d3026e30b20c8cf2900ea3c9c03980450172005c112823e81273acc002800102ea019c72985cf1d3e17942a8854f00d604240e981650cc6024c1cd406b83020dcc29c80e7020a01ac47a83de8303347c82a83de80d70fc468f84c106e6373c29c925080cf019c0e98e9f0bca269c2a785cf00da06440c083f11a3e3f341ad9191069245ac72f829d00d604d41b2418183a63a7c3168b0f030106460e989a701ee04241b983f11cbe0a740c0c2af0cf21b7c63082ec82eb0014515412d8246032400a929681272ff4108879f04e6083a013cbbb08da114a000c0051d3e173c04985e7030203dc0008027008a04b409c8fcd04d618b405381eb02ea0e1209cc52500a607841ce8558825b009c13680d91e660f047a040a784621fe407e87d6804f179c72980a7004e0c841468285101502b60768096804f000401380750159029e01380750002029c056c735026e0642053c0751d3e173c06b80ad014e0054096811f0e863c6a096c0f713f1009e64a802712ba0a2c2e784d2804f009c937895d0ab1009e00080f7025a009c17b8f2700e602e43ca40279d3e000409680f70406009c111412d8002179c7298e9f025a070c10780f70bce00540398735012e1f2409c8be6812f0ff40148015012e3f32101c11f016e3c9c1bb81908387172c07683fa825b03dc2f381c30f92333c09682be83870fc47548fcc800303dc7298e9f0406070c0ff879304021edc00b8027005602e40618073041a047c191903d00021f220c0c0051d3e060410181ff0f2608043db8017017208341918c94841b029c76980a88303024c0028181041a0dfc2d4855886ff08342e7855306fe0a2c269437f8aa6394c2f3820d0e4a111218ec11f13f109fe1fe8fc4841b3a7c2f380a11d660e3c13f845308a2172c106427f8bce3a7c050831d06fe37bc13f437f8bce146c74f89dd0b9e416c4628a9c863b3a7c3cf827f9ece27e2136c5231fba0782106c5cf0bce3a7c729820d07fa083e75d8328841b09fc8b5419f81c2396a0c0c463012505d63198e5a81ab02dc1bf811e81430dcc08440979d0a1464211409393a6024c0028e9f00da025c05081eb1d6603dc74f80d503fe009c085c12313f103566298137185d02864c880f90ff5025e4e9806d012600147298e9f012e3acc05080e1070626040ff80d503d60f3c4c840d5930204244e985cf070a314c30190b5090201e461e808f17ea3b2a050c06d0b9e3034240860314e607ac5ff923f13f1025e75980931d3e025c4c881eb13a601b4050892d17fd02864e9806d1d3e024c4c881eb000a0284494820d1412001c5078279041e1984372913d02d1028608484bb1faa4a7c2ac409793a601b404980051d3e0c043fd81eb053e19940e981cf10c61f2c2b980db012e3dfc0844097981a11ec7bf88508127282c1df8005800a024c2a880971416450c4e9806d05fe25dc11c866d014102fe0e98351055e19e433d86df0b6102864e98b6914162de407e847b069630349088c7a812f024c002914323aa15447db8e530642154c02f85e70aa2113c72d929f08e21bcc229847902ea401c4ae4093800a024c0c0819f012e028446085cf1ca6179c26280bf02163a7c7a0839904da45ac06a845284db394c2a784c50b7e)) (q (ReplayFast.packedGroup 6 0x78405691430e4a041c39a892d154a009c74740ad83c210a492180ac806b00d403bcb0302c2042201ac035014e078400084291d3e01bc921803d011e02b40174035807a023c00084291d3e01bc92185e30e4a029c0f0846b005e173c3a0805b0d26014420a83b90a2607145be8035127901be0008e53014e00bc2148e9f00de12dc0a68077016a2c0c0f085e300b630ec30a825306420b1c21540b580ee01bc25b8e9f000210a40a68749021227e203bc077014e325203bc06f096e16fa037c06f016a01d403b879a816b029c000806f160607842628e9f085221bc0178b7d127a33941aa406f800200f404780a7005e10a474f806f246204244c086f717ea01dc056c46b16fa02d449e81a7196901be000803d011e11ac2148e9f00de01d47b280ad0996178c3f281590d3902b669b8d75025236c2037c0011ca610a403789f8814f1dc426284c10143042400084291d3e178c4fa839a80cf15d46a0403d807a12f43b88c951d3e0004214803d097a024402f80670b7e173c017917307863e7c0508b7c8123490c27b40678c7e00f202fc63f03c100f6033805f007a0244017800108523a7c32780a7015a031c0648d0f04d618b41b883811b9503260e787c91a46082c1028c0d14323462063c5510a9e0af46878dc10f9209e405840ad80ca394c190859f1d21029e0f080a70aa60192053c00108523abc0f0854f07063a7c3c980451bde048c01781e7014d019e01e8067008a017c0488e9f015a153c2a985250f2601940008429005e3a7c0648381014f193c0538b43181a1d9461240ad807a019c022800108523a7c3cf810a814f18b46028c0c80cf15d406d85750f56230c02f803d0122000421480671646029c14683e6814f2a5c19440679ca6019c2a78603005e00042148e531d3e27d461d8381125a0c842154067805e00047298e9f18763f1c19082c7071e10a484980a710b2074c2f0829f09fa414418086d910a61bd202fc03d1fea00bc0488b031d3e000401e84c5085221bc03380fd237e11ac02f406783c210a4033864f1a1d00f604881091606173c04984c5000210a474f9231005e193c03b8771007a028603b80a081270424803929b1bdd02460488093130202b43ea804f17e902b60488093000210a474f9231098214d401787030ee22df4050c1cf127a33942c1409781720f9a049c4c1084200042148e9f223214d44fc40918122455c48d83c9078e3922048c4c1000202442378771128502460488e9f09820004214886f160614d40178fb319ca078475188870079024674f8fb31271019e0e9894a807b00042148e9f2462351201ac11705c63092017c001006a00f4017800108523a7c0338097012248c40708fb301260e841808895076a35ca048c067007a00bc00084291d3e028488c8f4b0121028601e8067000210a474f80a1022e33ac07c8d4313f2069c0b580750466031a04bc02f0f45024e01780e1056600f2033c02f0f521e9201ec02f1ca600042148e9f021203ec01e88fd00ce1e9c3d287b50f62045c7438ceb099201be32b8c3a80cf00f400088fd005e03ec0848301011e069c682403d805e03ec084800108523a7c033803d012622543d28117086633ac264812300de0492049c02f0f71024600084291d3e048c0968d4680df351c27b8015016e12f40544067805e0004232803d876e1ec2017c001005e00d623788e8805f00042148e9f005e153c01a84c310de16fc474927920be0de401e8117117614bc45e403d984a0e046b783870a4235aa01ac02f0a9e019c0008e9f007a00d444a88a9113e045c21488e906960e041b88e1b1ade39c409140359e3e000401e8e9f005e153c03782a1006901be2ee85e1117500d607e8aeb0d7619f415786b905e60fac286815f0b6e06d401a8117116100d617f80fd15d61aec33e82af0c8e1adc356813d027e033c01a81d90ca6194431886290122472c037403d805e153c033800108523a7c44e88b311ee23cc07e83d2805f00bc033809306c202b474f8e53000210a4033803d0aa2028418d866d03c223fc6a780f711d210a41e8815b02e22452049c02f015a3a7c000842900ce00f42e78d6b234a0a0a01ec12314fe0352017c067000210a474f802f10de032425f9020805f02b40af8e531d3e0c6c6a180ed0642357c0698111005e353c08f8075184a024c11a81d71ab500be18d8e9f1ca6019c05683211abe00bc113815f1d623b5c6ab8c250126093411e8096805f089c6af815f01720264659811f1a9e2c446ab824d0e1a00bc01e81e51e8635aa08fccb31abe07347328a4f047d04460568e5301da0c846af815f1d3e0c6c0f08d4f02220364659871f1cca092c6ab81c11ab5044603383e500ce173c2bb917281db0ca4033924a812727e4056806724f235541b4809281ab005466140ad8002045c0504027822e04441288d451b223ae4094802681433a7c8fa8894812f33046594093850635aa035ca5b1d21017e07b90bf00ea1e6a013c1e119d6343c08b82508003000400288a105e6231a002c001000a1ee401380051dca01c2013c00500023a7c013806b00be153c1ac8f1e80bf23a424084eb1d3e017c1b0828307be16748b08551089e388c10089011cb637ac2968e1a80d70004033c5cf0799009e00080050b9e0f343c7840511d2120427583a906961e5c35b86a1071a) (ReplayFast.packedGroup 6 0x10c174877b1a29017e0268bbd1da2017c20b8fd480bf01341f88255177a00bc2b9800f0a0a010c2fa82e904c2345416d899a805f01345de851f19aa140c1f88255197a017c7e88cf300ea00bc54e40758bea0adc416405f809a2ef47b48ed108323f52007c04d177a140c28283f104aa15cc02185f50ba614f408d8fd50976130426184b5030e00bc3d78413153a0d7c1308239001e01246ea805e801f01345de850507e2095402185030ba617d429e811b1faa12ec260802f0f5e0d7c11c8a9d0826130c7e6800f0886375442288331a01010e021857300ea122402683f1177a095428f87ab0cd5010e051914500ea12241f88dcf009a010c01885f50ba60ce494f924f017a28fc812856302e5010e0218104814701d4244804d0bea0fc42e9860d0982130c20e8bbd0672028c3b18a430845028e2858dfb002e210a03ac489009a0fc487291410c9a3f343068bbd130206fc0db404d809a01d40518cd507bd00de01b832a80eb01d40268cd5004501d603a80a3009a0a9c15283f10912033c5858fcc80eb028c03a804d19aa0302051c04d054e0a9405180c680eb0a9403a81cd03ca033c22e80d307e201d415281e521920114818804d19aa029c2d54075809a335415283f100ea10940db856f07bd01d60268cd50fc616ac152860d1de61eac03a80a78192034405382e881a3034441980d59baa0f7a068cd0122c21be2064c60d009a335415285f507e2174c650916122f5028e260857523f6028c0c5802d020a0cf484b40c7809a0a9c15285c907e213042ba91fb0146062c016810523d632641cf80c8809b013415282a7018e02140168413100603441ab83df060e19b405440d1809a0a9415380c7010a00b41ab841307e2174c24384bb0e6e018404c83e2818f013415383f1018e121c22a9055198e2f3c08240c7818e0a9415380d501a20f7a06ac2a5111e1494152888f009a0792068c3f1098215d41278f5920623bca063c5d3082e0134244841b02fe0a9406380d10c1d034e2a58e4110310346152904a818f3bcc2ba80c6809b0a94051805100a6013452180cf0c1a12240bf80c681470fc42ba80a30292013c77940cf87e2373c30684c314863f3473681b681930a9c0578fcf1d55031e3f186fa816b1cec4f340ad81a2093473181ec814f0a341ef40a1805a1c84082405f8fc60ba4419800b1b36363c6198d9f198a081c1d588f8808700a40218c592322192c2e9811b0bea1bcc26084ef07fa0a9c72e40438ba2005408d85f5193a3b44928402380be17bc011806f21d2010c048c4e11d864862021c05f00de43a402183410a9a224c7b185ef0ba2037406f80d90122028402085530b3a146430b919f00ee104c6a88d6923fa07f47ba82bb04e102860298eaf1bde104c1b140918bde49bc7ea81db0946415a037c54d1ec601bc0fe9023189d01be037859d150101de7d7863902a901be021805f004601bc1a080df01ba17bc03b811b1d7616742e88615089210fc2e6825b0a361d1447440778086017c01185ef00de0c3c16b855305d101be1a080dd0ad617bc2e885cb0b920a9c294859d0c2e4a4c15d82cf074a0d1c3a586428047010c1a0854d0ad63d8c2f785d11c9e396c01580190a063ddc29481df03060b9c011405f8086224c7b940438166010c18787d1206a3d841944043805e00d65818c06805f02cc1f04027855e03f434340239dda3e52001c1a9254d000601a8eb30046154c0188003004e00042148e9f008600bc3cf900713f100be74f80010852009c001804307024584100802f0b5210aa021ce07024900c62e7803109863d1c011c0350046156201ec52324f100c60188045007a008e0138003004500f674f8001085200c438189cf13f100d601380030aa20f7a018c035005e00042148e531d3e173c2f18c3b1f8e27d419082c7007a10ac7568e53006a30ec190800108523a7c2f189f5005e3f1c16385cf007a10ac02f860d084e010c018405f9ca600d461d8321000210a474f85e313ea00bc7e382c70b9e00f42158075048e325201ec53f029500d60018027000210a401a84b5133100d600084291ca6000c013803507e600f419081f5229100f60008429000600d41f98fa507ea3a7c01e8b1103f6017c4c08426807b00042148003006a0fcc59183f507ee009c0378f0d007a109c7ea885e80df0004214837d1d3e490c017805f08563ae4213405f800210a474f9243004e00bc756837d085624b42a78dbb1e8607ea01ec1e11e1a149421340358842107c01385cf0bc601e2001c035097613dc01e8035097600042148e9f004e173c7af805f07c602e400180d904f63f5430987370ab20cbc0e08cee800700d425d802700be0f8c05c85cf000210a474f873d0a6a00f419f8f5f005e000c037854f040210ac6f78f0d02720c22037c0350976009c02f85cf2115017e63e8034807b00d421a8103004e055a01ac027005e00042148e9f0b9e028482684bf0e6216fc04880351f3e05e406c8199018a0f8c2a8800705120f641c087f3085500d672980a1097e1cc401385cf22e63d7c301821f065203943098b1c804f3acc74f80010852009c25e8091014e017c01e802f16fa18fc49e8ce513b2248a013ceb3000210a474f806f248627e401384c509820422013c001007a023c23584291d3e01bc92180a7005e00d459185e300ee)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c33f82f302be343408e88c71d2629120afca4711923a4c56a411b82be132c08d415f823a26a445086731321047608e8a0a82bb139c59b876e82b70e444a04157862e3e2c73c415591d2240c48488f904ba1182063c59d13321852061c56b24f2325205ec0c30622161c88d40599d5e37bc201405580b202f402a8155160602f402c80830e221acc17981571556031c556415780b2020c38886770082073417980bd0d660574157815b0a9a055a0adc2f301fa2adc2ec815a82bb0164041871105e602f435985b50b5e15340ab82ad0812056e54388e50e11055e55f81d11599055605e805901061c4435982f31936304c51580c787d6430205ec0c7192a016417980c702aa02f425d84b500ba0c045158d0d1025055604187110d863d643ba877d0eee1dcc3938d7b05fa1324841876c817b14040c481db039a016404187110cee238c28085d10be62e1405e85cc818f140401e8188817b172c14e87510849016604187170c4601643e886bf0af2163c0a34059818e140405e818901061c5c31185f719c205540ab8059180d055e490833110fd01660ed8721170a238c02c415599c20e9c6038cf91242447443f40bd8a9a02f20a7c897066226820a6c76b134902f60a380bd0be6023c0d180830e321b5438b86231ac9052e6b2808e818f15340a340bd8c7e001c0a380830e2e188c05e91170af216441398e79099205a400e87110d86031c1948c06818f33e41948957215637cc80e40bd861e301c67c8940810702f40418edd0106003c00d85ff08fe020c00788ee810717fc0a58b1309b617fc22e80c70105052e08a91ab0bfd05267c28f3d200104f62ad80070ab902fe1a881d3017e16cc2da85151a62102a09dc1830fd504b68188828821b239c8eb40bb85de26fc5f64081869a2122008c08112820044035c06b01760c4c4d1832880d70044040806b02720044059895480d72d7c4bf806a810300440968081206a06942c38ecf06261dea040c12d1182209c09680810022173c1a98011025a0574008812d07ae230439f821923de0d3c239810d03561ca2086cd9b0c0a3692040c011025a230409e813b028a47bc286808102ba209c0868b61069e1cfa086c56f118205744d1810d048d0206008813d027602dc2868081253d05160cb8199187504f62868f7c827700440968ecf0dfe15bc2e785871d2209a43a18242825b00442b7812d1c0e45841f080b301be0364533804a825b00442b785cf1ca21b240084129a2f63c0c112411b9326285c4518673135503ee000900a819f24b4033c1eb0c0a002a008c01114360be403340118022033c03382f900ce03ec8f787530275019e008806702361914067812d110a47bc1a785170dc6199c09481af125504b646e88fb114604a6000845d23de2214737411b92fa019e00891ef00ce286c5c08b190002117412f837880cf046c46e801111f6160445a91ef0bc626241a780110a1a242c00085e3011a27d403383611ac2045c482411ba3de004428685e3023627dc4e08581069e26240008993011e02344fa8067140a0d846bb411ba3de2ae40e9908c8063123400040118062046c0b68001091a004208dc0311ad903ee13e88a2806300c467e83df09821dc407f403182720b7c01882dd05f22372018d1ef0a1a074c03682f90062123476e8eb300022c542378c49025204b45844031a3de01b417c81d30a1a178c07d803113ea046c16f8b1514aa04f408b80451839046e8f7806d0272046c09eceb3188504e63028000823700440f040fba3de046c17c81d30a1a04e412b804d162e0a540f080fb0902328a09cc50d1ae2178c16e9083061e1f442ac81378a821032096c85f069a31ea094cfb303c1047e07f816c8237286c1798ad6822335c46b6410b8172259207fc2ff01fd04162f1861905aa2474206403f861e1f4416e803e81f74454444895881f310ec88c40ed99a608ac1168dbc81b7178c43e40d5896e3cc2069c4e5052103462f186fa819f2ae44fb40c9830a150a063c4bf205d03060d883a2815712fc2e185cb10da02ac0d081f081570fdc25f8157082202ac0bc40bd874e17fa053c1090ba6494203ac5412359004e0098b3880bf0c2c18640538eae0902026c00f009a00c6244803122650136026800f02823ecc76e85ed07e2174c6eb8052809b013433684c31dba174c72a83de80a70f7c2b7828d206a3e54199404d801e0b9468e8fb31dba0352025c56f0dfe091a021cf09048d00be54c832a801f00bc0e6800f008601341f88bbd00be23d4029804f2192012c7e6814924c2183403a83df051a3b1c3bd407588ba13e468e82810fd1017e1f885d3001e17d47a4802e809343240f2402f801e010c3c1805f009a0fc42e98efb005e003c0218075048a09040518fb3009234b493040a3851a157a03ac05f009a2ef429d83f10ba61d8c007804323ae17d416982e90ef6157a02fc00f0086156a017c02f0ade15d4007804d07e2174c02f8efb1b4e0f7a02fc00f005e010c2b78554805f017c0268bbd001e0fc42e98075005e3974285402f805e01345de805f0ba6142485881b280eb00bc2fa83f10ba642c422b405f809a00bc2fa85d321620ae2017c02f0206046c3d5800f008601341f885d30a0e156a017ce21002e00ba024c7e31a3900be0248ef2801f00bc2b987ab00be046c209800f1d76) (ReplayFast.packedGroup 6 0x17b462a805b10ae47ba02dc5e31b520bcc14b4059853e1ba438386f10dce41c489e890e80a3178c217804113a20342025c5e31afd010602085e30b49010602580410bc617ac22c875900a20fac6bf40518bc617b462a404b8bc617bc49840418bc645d201ec5ed0bc600ca01bccd301da08a466b401b953a091a001c03d0006006c7ea801f0a0203a40ee81db0ba200dc020872519cd0106001803d0a0217ac2e880370b9a006c7ea801f01d236ec762863f009612ec67c8dfd00b6314201bc01b00063f5400f80e9007a17ac02081db0bee0aa4010805b006d0106001801f022a015201ec01f004f17dc09e401f8036009c00f872506262a6200fc5f7003e2aa2013c01f0bee07e400d80030072019200fc003003600e42fb801f00aa157200fc30f0ede000c00d803900762bd200dc00300362c0c64a401b80a21d3c00f80030082006c2e8804b007a12ec64a8f99015606f4013403d803e00f418980030096010464a84bf179e3e647ed403d8006007c00380510082006c2e8804b0c2e3dac4a9850100790146001801f000e0c3c3e8811500aa254a00fcc950096000c0208def003e420c1c880af00fa000c02085f7200e2d2411b8176803f000c020851b003d00f66f78050803f000c020803d0bee0b940258003008237bc81c81cd0036174400f8beb00a310b402c9066804f174493c84c30b5a149c28e842501ce419a00fd1ab0bfe1c4438b87190c461b5400f814b028d007e33b8027053e24e200dcc950006007c020801b000e17ac02584bf1f322d547ed806e803f000c31f801b992a17b40018051018617bc2f5804b160624e47db801b0d0e007c0b4816f012a0bd44d48799135502564958929072e0cb200fc0ff05e60a7c17f83ed003e253a028c5eb012a3eda001c00306260302001c0510352000c4a5406f82f6426c0bf4003813a01440d4806f0096034c00180d7013e0c4409680c5013214c430680d51905027e30c84c909d201343c0809e81af014404e80030baa17b40d4804b0bf21c3c35e80ef1cf62b1c1798997142a443450440d586223b148b88a9681a701440d4809d00de4a6c2dc84c50ec2029402580030bfe1c4438c86d501a613b426485310c31034e5cd817d237d027e0478b9b16de2e7432491be80070e9c0268002813b17dc0378051013a034c32f904d009613cc0858aa100a201bc04e865f0bee034c0258bcf013e029425f85b902920a8a069c3131dd10276037904d0fce0274060831112d103062fb80511dd10276826831306522c3478d407d8fa20c3c39083291e360cdc06b857c80b72a64145805a80df014403e405b89be2a82028c1f70bee1afc2af404b80a2027402581b91929012e04e804b09c21324037801d00b6060c0d48d4916ee39ec07740bd8336185a04ec06f10c101f60d4854a80b73254028ccf7009613942fb805115322d22028c5f71692088467b804b01a601bc3f3805b03c212e403e85ef0fa2041c4de80d71d02072c0bf815300a22a54654873280fb01bc05e404b80fa03540379083035202742e185b90baa17b42f583a70bf21c442a586ef0972461c396839505e6012a04ec07d01aa420c0d4806f0c3218542bc854b20d612e40d4806f152e026495480f705e6292c2ed829f0bf61c4438b86770c460abc2c781cd12ba2ba203ec0d5210606a4037875f00fa12dc72a85bd0b7212ac30c8615152e0a2c04e871b188901f684181a900de265c2ed801d011e152c06089fb08ea17e408d807d1411046e38886b313f627ac8848354818305a406a9083035201bc2e981b9126601340a38395074e34ac51485eb018103560379083017b06a44a5406f8ba2046c03785230e8101be037801d0bee12640378109003a17dc08e80bd1a520b9404190830e32132436a84ed01dd02f603780d5016202f464a40d58b1a035400e83de823b00748d540d58ba2035208dc5d101aa0102037c06f147a010203ec2b509c501be86584b51faa148c292927924b233ca025cae915ca41c45734023800e00e4011807d0282149403785ef0096301c24b80c680fb154c01c89cc80f717bc0ab40238046012e4e8810e8047001c02580230236125c2f780c68047012c00380228097154c01c82e10ae6001c2a688d5023a01ec08e80410aa6153401c8573027601f43a68143253a091c0aa828f1e0235e402541438aa6153408e807d0082154c01c87ba82770474003912511d904762a980390082347448880072249046e3f1855300723472087c039180d02a676d8d7d002e02a402140bd892e15cc2e8860f01aa05842e880d50ae606e424b860f0ef60a1c0af4039872200e42a987ea8073059c81a828d000e15cc05e8039009a0ccc08781430652057c8b8410fa06a00e4199804d000e174439683db098d00e601c80070ba21cb42b992790aa604ec08780bd02c23b144ae88ed021900e61c8828d023a046c2fb803903f1047600380bd0ba21cb41468573098e0eec1e088e718f1046e1468329000e02f40a1815f0a9a0e4410b8381051a001c4cd80450aa614941d28033091e11640aa8c85165a0b645c7403982ce0c1400383910072153408e811a82cf0c442e8872d0372125c853815f02c30a34628899a82bf475c7628d68823715341c885f702760c140038039031a43d42fe870f0cfe1c6436a811b09d904762fb818d0bf6)) (q (ReplayFast.packedGroup 6 0x744b283dd003201e411f8baf0f1a02e405b8e5309ee000416f80ed0bc6004c2c58e908027156432b810d002627e2076c5e301fe03b43098df1065e042a076c5e31d2214dc2a080ed250103fe15282248033006424680b700f22ebc3c6823f003a178c27983dd0c321b748bf86051f8e178c59e853701da002200cc01d00e6006403c8baf0f1a005424684030172178c07f40c5891a2a1a03cc0c51ca6000403c88170263178c06c84f10c32318c16f40c589ea01e607380790bc64a1c2798e1880f3205c0008e5309ee137c03c80b9018a2a8c16f40c580b233e4030855880f3036406240598002301a009c01312d201e2020c059008104b602c81b08257016456c412980b204a2064c0590191049e02c8e8281270164049405380b2014a08fc0590c6501e602c8078823b01642cb411b80b20eca08bc0590859045602c884e82230164716410f80b221da085c0591bad041e02c8dfa81ff016467a40ef80b21d02076c0591b1903a602c8e3c80c3016403040e780b23952071c059031d036e02c8af881af016493a40d580b21a4a069c05922e5034602c8762819f016470440c780b23e12060c059038902fe02c8f3c817b016419c40b580b206f2055c0590b99027600b80190a15025602c860e811b12dc008406b80b24a6a008c111017a02d41d483df016a00fc06080010022122422e80c70b1a154c0358b7f015628541a581510f2e0bfc0e686b712f62574356829a80d701ac0604011817e01640608011011a031c00080bd0922130c437803f0b1a154c04e872d0156025450a85bf00da25ec0f08117039e305a05fc0bd03c602d205ec0c1011a12fc0638001091621bc24681c9007e02fc53688fb017a2dca05fc0bf05e6232405a803f069602fc06080fd000211743cb86bb05e6191c063806d027e033c08b8a46819f0304000848b158502fe060808d097e031c000848b10de12340e4803f1326228c50280bd80da045c3028c1c816b023406780b5160602f4060800108ba00fc05f88a311a227da05fc0c1007e000422e8ab904be02fa067c0cf018202342618771023d033e060808d13ce004493c8b6d0ae625aa063c0c10b020442061c24908e6101a060c0c301821912061c2f105f226aa060c00323c502fe17988c8817b2b4c1798a148177016421840ad869e00fa055ca7b0aa629f204ec553121902565c585531719023604682f31a7d02364098301135501f606e84f307cd0166759805880cf46fc07e808e80b70374834405980fa4a442c685d10b9e00fc04a80590716019c04e819d089a3e341be8f1300b600ac0148019179a3e841d3812704122f24457891705620754056406780ce016494883d70119027604a803f00b20e2c2e885d300ce4a441eb836102662f0a02cc095013a01645d2409d812a04c45d3406780ce025604a80ab1769025603e85d10ba6027404a80bb17b20cd47c68c59178a04ac5df40bb80fa13cc05e4095813a02ec948859d00fa0f5c05e85d30ba218243058821012902f62e785d3087a123a05dc5d30ba2173c057c03f013f009c5b3409d813a023601f85d10ba60d8404f808c8157174c04fc07d0b9e13cc24c409da5220f5c2e985d10c12182c41084672522167404ac5b9017a071c5f7408d8f7a0e2c1c48bd680fb4a442dc8e1880b301645d685cf0ba618245e08ba301c644ac8038ba1048e2ea41178971007d019e2e785d316ad016e02c8bad07162f4a02cc5d10b9e2f1a01fc355007e27142a78058807f2f8402c852b00b6173c00088e900fa02348b9803f125a019c360407d80fa016c93c8df880fb01646fc858100b601642e7874123de0164474800100fa0164000845d06aa154c1b785e31316297c2008a5880fb14ac067407181fa02fa02dc05b0c1a0d547ea878480b718341aa8fd50ac901668cd800317c1014601e810f02b5009e028803d000625040138003162601642b78f630e42016c1a08893051e0264533856680b7016400185f705d229742b78027003e124c5ea8741018d016600180590e56020c38b8623150e2a34683805b039a3f94037c14d05f21b2a02dc0830e221b6c1a190511ddd01666058027807a01440118059003a2d340858aa3004d016625f906080a3000c603404b897a2082020d1730f85008e0018940803f012c00f801d0046178c2f7803d0bd6116402880410bda2e0c2ea805b01fa2e645ca805903de064c5b5405b807a2bac17986b12026294a02cca7917322e548a589788047178c2f7803d0045014602885e3003e001c17590e70bc6001c1758cf901b50146028863f003d0146028801f0bc601640b4898319f221ea02cc5e3003e007402885ed170617ac22c85ef0baa01644cf8a1d13e6257c457405989fe007402c893f19f2201a028c01f003a178c2f68b830bd611642f785d505fe267c50e816909fe18fc4f98397042a26da025c5e30096431c025800312ad012e0258003150d012e00f804b19f2178c760404b803e00742f185ef0bd617b402584591706280c5388b890eb2240a025c5ef007b000c0a0401f8bde00f400f8140808313ec27f8b9e807b178c01e802394060104175804b00a2008c51740518bc622bc2f785eb08b217b4508899f01762782025c5e3085d01062f185eb0b1a157201ec0710bc610bc068804100a2012c01e84970bc6288c2f185eb08b2) (ReplayFast.packedGroup 6 0x1b461d84a51e8101b609580390bc6042c0f484a3043a02240dd806d163e184c7fc83190ade0ffc1d184ad0972167c054406d82662a5a030cb4b0001017e2708010807b0bcc05e4039822e00e4086401d803a1544086401d803a154401c401d8aa2045a003c0bb0012001c05e801d05fe02fa00ec0090072018406e400780be007c0048007003a00441d4802b072e00f4073806d0c2a132424f86c70d5a02bc89a406d80120074008802b072e001c00185790b0a458c0368128807b0024015800700063b5401e85791511017e00e80110012001c001805f0af21614094802b072e458c036c6f10dae312c01f405f80123dfc2b780df00123dfc2b7805f0c2e2d7c059921f064d017e3e88f7f0ade001c01f80090bd604a42ea801d002200ac00184fd1dba312c36c86ed2082044402f825907de462c037405f818a0bcc063403d8056073401f850d003a3b5476e80110af200f41eb809f06d602f40ea80be807b00fc76a85791dba00ac286856f01d2027c6fa8213234100e63bd8039206a0f7402f91da807304d401f8039000615bc24c8b570472025409680e3021230340368051007a42341a781cd1a5e25741e28360825b15bc09a8b57093208e404a803f007201ac64480af18f601b4096413596c606e401c804d1f6626643df413381b22572001c0030c4104c60018374825b000c52b41298006116208bc0031399044600191b8821b000c21740ff80061bea076c00308bd039e0018b8281cb000c3f840e38006217206fc003215d03760018d1c81a7000c3b440c780062b3a062c003142102fe001896c817b000c4f940b7800626da051c003133d02660018a028107000c55a408180062bc2037c00314a501a60018ac080ab000c4694051800622ba01ec003120500ae0018068804f04b41d1402387e60042001c03d01061c5c3118003004e008c17882f9029e1caa013c02b004e4a740284023804e008c0268003007a00ac02a872b007a020c38b862300062a4403782f324fa271a037d27d151d00ae0018a8d00de203404187110db600ac04080a30fc5020640680830e221b6c03780990056073415180230102073440b8273101a02fc2b780830e2e188c2ca872a810302f404081cd004602fc2b783f3101a020c38886ef002201bc28685f7016e38cc27e9041042615fc2ab81cb0b5902fe93c8080817b00f405f80bd01061c4436d806f018a05a48b3803e818b074c45f40bf81061c4436d85170692020482880bd06860594690882e817b00ac151806f01061c4436d80a3839a026628b834d007d01be03781a901061c4436d802b054607348288098810320340518a83010201be015806e816f00ac15140a381022a1a04ccf531565020601f80830e2200ac15181cd241e020417989ae805700fc04c880d01061c44011802b016e0bcc565804d01462af41a7920e816f0264180880d01061c4437784fd00461b6c82881cd210a0d242b4803f210e00ac05b880f001e204205bc2f3013100ae04c880d01061c4437786db004602f401584fd210a414417c8349039a15a41798003101100ae04c880d01061c44344880d01061c44359803f17da00ac04c80f705e62af405180b719e502f61808098805702641798099101a020c388802b01ee05940e98023004e003c46380bf005603dc406809901061c4427e816500221c3c2ec83ef017902fe04c880d01061c4401580f701460592015c80d01061c4404c86db0056074c05f80990056074c0138113119e13f404c81d3101a008c00788c707d2026440680830e1e176405ec2ab0de900ae011880d01061c4404c802700561b6c05e402b898202940bf80a509821b6c2ba80f702ca0734779802b21de0d2484280a2817f0d2484288ce817b414440c40b78692483a051c1d3119d0266001880d01061c4436d8343039a1bbc0b4802309fa42141a48569180d01e6254801080c7040c930404b869600fa017c4bf1faa018c01781390095018e017804b0132413417280a300be0ca2025c4bf065608ec04a402f80d6413438e9247005e04e438e855e808b15b404a40418a761514055401980da00fa009ce0f1c1612746c240098012006424685e3021213cc27a801301ca087c06340138212186400e912b0a61002600c84f31f8e0024009859901a5004e00c84f30bc6004c004804500823e7c1e19286808b41343d08aa0801300642798fc70bc6122c24680130c0a38640318009007e3acc0718bb106062492004c5e3003213cc302861909161234756804500120d8c31f83668013006430284f30bc61864245848d002a473c00440459d5a178c05e81f30c85010e2908094803300044a08013802600640008e530086021409880be8087010c26f8019000200745e78c068087006427b8e530bc618647ce860d0086415c90982248033004c02284f51faa123400984f5017e47c4084801d091613cc2f180791f8e045c01f80b70c0a167400c83e301be0cac062815917d2212c6808925026a31aa00cc013091a13d405f91f10aea012c00c40b786c22534088857500960c541544019862a006203cc0631f8d004e00980df0026099403c80011dd901e600984f501ce13cc1f185a11f8d0066246810909162e4c3028642802701e45d785e3047e1e34009801909ee1234909801d0251006626f87148027037440b80b70172))) (q (q (ReplayFast.packedGroup 6 0xbc0298fb300f3078432e81ad1b1d014e001803d009e016400e801984fa0194759801918bd013e029804b0132002c261803d003a01bc00183df005e3acc3218411009201ac027406d80d60312029c405007a007400580031d660f7c321802f00d6024c027c0a302c500f6001803d008b001c1ef403d807a002c2628044807b01b400183e70172031c044400b9d6602fc04c80ab0006001400580b904020e0400386430836030c01f806501521d14027851b00f2029a005c0bf013202ac001800501be014c321898101c2106c38181ff070600fc01e800b0152034c103819481bf000c1f340bf8156000c00e80bf005e0376759864301873acc04c800501c2106c381837d007e01943a280a8817f272400e80030c86260404b81fa815b001c2ac40ab8212030a02bc0bf015a3f5c18f9078808703cc07880aa8013005c02140018002015a001c0090005035e000887081a700043e240cf828a000a066c105000500d6000803481970ec400140c980022cd2063c001063103160008940817b000441540b780023ce2059c549000502a600088de8147000441a409d9882000a04cce530005023e9098002810b3f1c00140839876000a040ce91000501fe245800280f3180400140718bd2000a037c5e5000501b62f1800280d31814001405d891a000a02cc001117d00fe001845d0c0a01bc46b803f1b3501560008c0680a3000416f404b80022a1a01ec381007337146e1803f188500c605d83fd01d6116a000c003007200c40008009092100e6001800109161814787832a8063000c00086050062032c3548559147a0f7a019c91f0005009e87683de8027009c009402f8a9e000a015c08d0169009e506803f0139007e001860508ba02cc5068013007e007c7098e1719b601fc6c3401f9866000c01f80c900dd005e00184c300b1003e0118078800703fc001806b0219000e02580e5021a00bc0078429002e13ac025803305e602f404c8003019e43c401540038ae6000c4b1802a801f00e4086804b007a012c179802b022e003c84180a31e6a15e400b80ff0132034c05e801f025213fc1e58050803f045c00b801f0c320c441898f350af22a64042802700aa000c9378fd51d8a415a02ac35106d5009e84180910152009a007c017013202f4264805f001e00aa00bc04b000a005c01ec2f30189005e02580e5009600f400b86fd0d02015200bc069005e045c261846b0096001c377805d00460bcc17584ed099200ac03c9083002d01a636986230da21a0c02ac04b000e0bcc175802b0b1e001c1758117009615e402a87d1060a1e74051405d8d8600bc2658d7b005501562bc857b01ba185a017c117021a0154017808e80ab0bcc025c10d022e00bc05b8083000e0204015805d01fe012c09480cd09fe15ec35b86d300aa01a400280c700da11ac0118ced09da0e54264807880ab03f423b9103130a02a47ea80028097020c07f805d01ae00140348007010202dc02a804b00e2000a025c5eb1faa02a405f8ded0095035e2f5802b010603fc003808100ba02dc06380d70006015463086db08d61b3a06bc0c700ba3f5465e80a901da43c2066c62324fa04a2025c04b017e3bf2065c55116b20002057c0410592035a04ece171b0e1274709404d81963492008c09d015e0042007c39701990016002804d021900162448005001e0b7c752400f801e037c24480051281037e007810c81bb17ac09440d58bde259c05540cf81520252042c085163503360258f711f6a44d2017c02f01fd032e601803f1a4d030e7598642813f0d5c1ef4079813e01e200bc017004f17ac0138078807f0e1c01f40bf88e600fa05dc49b1d5500462558010816b12bc00840b389620042057c4d9002102a625c8010813f12d4008409d89660042048c3f9002101de0cb80768113001c405407f819601fa01cc03902610016214800480c3183410f4017872a41c40944007802e001c18d8941002e0c6c044866d150d001e01c803f0aa6005c18d8089003a01842b7922900220fb40038a8d0fda0d3c65590bc800f001c133801680c3479c00bc03900c20224048866d00d600fc04e88250ade03bc0088a8707da00740038017013e271c4dd812f0185027e42386b70dbe0bcc5478447150902762a98a8c8123005c53189408113325400b8183180d01be6ce86051b5901b602e80c71156020a029c5530071005e01c8017000e01b42ce8b3e802f00e42f180fb003a01bc00b84371c31005e01c85e30aa6057400b856f1efa1bfc0858052802f00e42f1808901f6005c01f8553000e18140f08eb31a0221c414c4017807202442f18553003a03544a68367002e0aa404e80ce8123022401c85e3012212248054091800e00e40368089128e00742f18381007e154c0488e53125a033404f8f270c8610440938ca901520a64680874507c2237c03588708153200c3cf8107016a0aa204fc08904c600e2048c2df011300e4030c97f01120c4c1488060811300043028a611d2101b601c85e301f600e4036809f01123a443a7809105224012048c0390c0a0224748812b000e0cac18c83e08113022425a811c8113007401c85e30256022404880070921027e09580071c0d024603780908113178c013406d825601b2024c0b5009101b6003856f00da0f846d08f9480df047c72d406d8072178c08581e90ade) (ReplayFast.packedGroup 5 0x2bdc2e582cb0056020c21f8786802b004c0008005129a000c0058099008e1244059833b021d004e00080052056002c009808100ea0b42009c00b000a000400883610e4a026463182c50156026c0bb40118026020c0008005129a000c04c801100ee1242008c001000a0d844a68015011a0042009c001000a25340098015819e02ea009c099000a000c02f8490800b1c940008003000e002c0388099000a103c05680d10026479400c8043002a027c016401380060004003809f0002001404c800b081e1c9405680d1082e000c20d80070026005401680d501ea1e1c06580b4802b0004001800706ba0f7a009c0010132002c39280ad0006103c00380850a6e0f7c1ae80d4801f1d1402c4001801601c40008005001e00540668083026e0202007c001000a0264043802501160274771800f06fa004a00ac0010006001c1ef8015147a02b200ac003000200140058317002a172c01187cd0f0e021200ac02f000200140058317002a0484001800700e202bc00d806301b9006e00580710002005405780d1005e000c003802d00e607941ef803310e601ac3a28c630216036401b8ee0802b00040028003000e002c010801500520fdc06a80191122044c1ef4019801600fc14940018006026424880190092000400380030c0e0f7c0058071013210dc04880310236004a000c00b0006001c04b800100360b2403880c10082471a00dc0070c820202000c099000612440058875000202cc16840018132000c248800b10ea001c00c804900760f9c06c8065003a00e407b801f007a01dc0bb8cb90162019c025800105f6015c3e480bd0ae6006a01ec0070006046c1ef401f8006001c1ef811b0132000c248800b10ea00f4003801900920f9c06c91eb068e01dc90b8f0b003d012600c803901ee026400184910886190a00cc0990006006201cc0990006006404c80030922001c01c804d087a0124047808506f6162a01cc0990006124400381091aaa012421c80388093026472d853f087a021201cd10f0212000c00383df003a01ac74680390006035a01fc879001500f60058099022a10ec34d401187720252005c0070022002c04c807f0c0e10fc05b803c8023002c0918029024a026407c83451ff600fc1be8607248e046c02e80110c7e2534009403f94a2002a01ec09900160d14041401d807e026200cc00700fa016c042400b8006006401e801d00de002c1ef80650c0e3acc262802f009e15d4052811919321ce48f98048809f07844458162803300f400e800b0006013c02c8053000a006400e83df098a01940178ccb00f1014e01e801d00060f7c04c8003007a013c02c8491003a)) (q (ReplayFast.packedGroup 3 0x2400180550016001c75989f90002003403683e48003000406782c323ca03ac5328082801300240848003000e01b41ef4009801e002c0018007002e015408080090b960fd420a802300f602ec8518061004d0026004800b002e107c02a81010206001c2ac801101a20d5c050401180060112004c00b002e002420f400f800201c4160808104de1504044400d81b205da005c0690001001602880018006011401a8001000e002c04c8011002600340568c31000a03240bb8054800b0004002902b0026006c00c8015001d006e0058075059a020200cc00b00e2004c6d18011000200144a6902b06c21c94001809901b6) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27516 : (runProg 6 (evenMask 217) (s27516,get4 s27516 0) p27516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27516 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4961,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5379 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3105 116),Z7705,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1205,(R Z5503 u117 117),Z1205,Z1205⟩,⟨(R u12 Z2260 12),Z6865,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3574⟩,⟨⟨Z473,(R Z5152 u84 84),Z473,Z473⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5594 u100 100) u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7074 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩,⟨⟨Z705,Z5301,Z705,Z705⟩,⟨(R (R Z1816 u100 100) u103 103),Z5765,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2848,(R Z7303 u80 80),Z2848,Z2848⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4980,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5398 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2185,Z6757,Z2185,Z2185⟩,⟨Z3328,Z7812,Z3328,Z3328⟩⟩,⟨⟨Z291,(R (R Z5079 u84 84) u90 90),Z291,Z291⟩,⟨(R u57 Z1242 57),(R (R Z5526 u93 93) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3656⟩,⟨⟨(R Z541 u76 76),(R Z5195 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1637,(R Z5647 u117 117),Z1637,Z1637⟩,⟨(R u116 Z2598 116),Z7121,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3881⟩,⟨⟨Z762,(R (R Z5327 u90 90) u93 93),Z762,Z762⟩,⟨(R Z1919 u103 103),Z5954,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u104 Z2914 104),(R (R Z7449 u28 28) u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4998 u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1124 u94 94),(R Z5420 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5549 u93 93),Z1372,Z1372⟩,⟨(R u126 Z2391 126),(R Z6932 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3733⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5222 u93 93),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u65 Z1701 65),(R Z5674 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),(R Z7195 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5344 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1965 104),(R Z6174 u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2955 121),Z7518,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5448 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,Z6831,Z2244,Z2244⟩,Z3508⟩,⟨⟨Z387,(R Z5121 u84 84),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5569 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2439 127),(R Z7038 u80 80),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3782⟩,⟨⟨Z653,(R Z5247 u100 100),Z653,Z653⟩,⟨(R Z1759 u100 100),(R (R Z5703 u100 100) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,(R Z7249 u28 28),Z2735,Z2735⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6714,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4966 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5384 u90 90),Z976,Z976⟩,⟨(R (R Z2159 u46 46) u58 58),Z6741,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7741 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5065 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,(R Z5513 u93 93),Z1217,Z1217⟩,⟨Z2271,Z6878,Z2271,Z2271⟩,Z3610⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5163 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1579 u63 63),Z5600,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z7082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R u7 Z714 7),(R Z5314 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R u127 Z2869 127),Z7379,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5403 u90 90),Z1077,Z1077⟩,⟨Z2189,(R Z6764 u80 80),Z2189,Z2189⟩,⟨Z3352,Z7829,Z3352,Z3352⟩⟩,⟨⟨Z295,(R (R Z5083 u84 84) u90 90),Z295,Z295⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5530 u93 93) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2342 u125 125),Z6900,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3668⟩,⟨⟨(R u12 Z547 12),(R Z5199 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5656 u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2611,(R Z7133 u28 28),Z2611,Z2611⟩,Z4071⟩,⟨⟨Z773,(R (R Z5331 u90 90) u93 93),Z773,Z773⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7467 u80 80),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5004,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨Z2228,Z6802,Z2228,Z2228⟩,Z3443⟩,⟨⟨(R u7 Z335 7),(R (R Z5107 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z5554 u93 93),Z1378,Z1378⟩,⟨Z2401,(R Z6939 u80 80),Z2401,Z2401⟩,Z3754⟩,⟨⟨Z615,(R Z5228 u93 93),Z615,Z615⟩,⟨Z1712,(R Z5681 u100 100),Z1712,Z1712⟩,⟨Z2657,Z7203,Z2657,Z2657⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5348 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,Z6370,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7542,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4927⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5027,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1169 71),Z5454,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R Z6839 u28 28),Z2248,Z2248⟩,Z3517⟩,⟨⟨(R u65 Z422 65),(R (R Z5130 u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5574 u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2449 u103 103),Z7046,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3787⟩,⟨⟨(R u30 Z658 30),(R (R Z5254 u100 100) u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1763,Z5720,Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z7266,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5366 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7606,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4970 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5388 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2166,Z6747,Z2166,Z2166⟩,⟨(R u127 Z3255 127),(R Z7747 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z268,(R Z5070 u84 84),Z268,Z268⟩,⟨Z1228,(R (R Z5517 u93 93) u117 117),Z1228,Z1228⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6886 u80 80),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3635⟩,⟨⟨Z493,(R Z5172 u84 84),Z493,Z493⟩,⟨(R u127 Z1588 127),Z5614,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7096,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R Z5318 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5796,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7407 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4988,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5408 u90 90) u117 117),Z1105,Z1105⟩,⟨Z2209,(R Z6782 u80 80),Z2209,Z2209⟩,Z3375⟩,⟨⟨(R u7 Z317 7),(R (R Z5088 u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5535 u93 93),Z1341,Z1341⟩,⟨(R Z2347 u125 125),Z6909,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3707⟩,⟨⟨(R u12 Z553 12),(R Z5203 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1666 1),(R Z5664 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z7151,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5335 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1951 104),Z5998,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),(R Z7483 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5012,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5428 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,Z3489⟩,⟨⟨(R u7 Z340 7),(R (R Z5112 u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R Z5559 u93 93),Z1388,Z1388⟩,⟨(R Z2426 u63 63),(R Z6961 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3760⟩,⟨⟨Z629,(R Z5232 u93 93),Z629,Z629⟩,⟨Z1729,(R Z5687 u100 100),Z1729,Z1729⟩,⟨(R u116 Z2697 116),Z7216,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4200 u93 93)⟩,⟨⟨Z877,(R (R Z5353 u90 90) u100 100),Z877,Z877⟩,⟨(R u7 Z1995 7),Z6434,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7574,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4931⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5037,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5471,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2252 12),(R Z6844 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R (R Z5136 u84 84) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5584 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u104 Z2482 104),Z7055,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3805⟩,⟨⟨(R u30 Z669 30),Z5275,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1773,Z5741,Z1773,Z1773⟩,⟨(R u126 Z2815 126),Z7275,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z942,(R Z5370 u90 90),Z942,Z942⟩,⟨(R u121 Z2112 121),Z6724,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7633 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4975 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5393 u90 90) u117 117),Z1046,Z1046⟩,⟨Z2175,Z6751,Z2175,Z2175⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7753 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z287,(R (R Z5075 u84 84) u90 90),Z287,Z287⟩,⟨(R Z1233 u84 84),(R (R Z5522 u93 93) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6890,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3645⟩,⟨⟨Z519,(R (R Z5188 u84 84) u117 117),Z519,Z519⟩,⟨(R Z1600 u93 93),Z5629,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2589 116),Z7103,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3863⟩,⟨⟨(R u71 Z746 71),(R Z5322 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R Z5812 u117 117),Z1893,Z1893⟩,⟨(R u104 Z2907 104),(R Z7419 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4614⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4993 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5413 u90 90) u117 117),Z1115,Z1115⟩,⟨Z2217,(R Z6789 u80 80),Z2217,Z2217⟩,Z3385⟩,⟨⟨(R u71 Z321 71),(R Z5096 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5543 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6922 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3713⟩,⟨⟨(R u12 Z561 12),(R Z5208 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1694 65),(R Z5669 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z7180,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5340 u90 90) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z7502 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5444 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,(R Z6819 u28 28),Z2240,Z2240⟩,Z3501⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5117 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1392,(R Z5564 u93 93),Z1392,Z1392⟩,⟨Z2431,Z6988,Z2431,Z2431⟩,Z3775⟩,⟨⟨(R Z649 u93 93),Z5239,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,(R Z5693 u100 100),Z1746,Z1746⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7227,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4278 u90 90)⟩,⟨⟨Z887,(R (R Z5357 u90 90) u100 100),Z887,Z887⟩,⟨(R u104 Z2071 104),Z6614,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3021 57),(R Z7588 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5051 u117 117),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1195,Z5479,Z1195,Z1195⟩,⟨Z2256,Z6857,Z2256,Z2256⟩,Z3568⟩,⟨⟨(R u12 Z452 12),(R Z5146 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5590 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,Z3825⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5283,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1791,Z5756,Z1791,Z1791⟩,⟨Z2825,(R Z7294 u80 80),Z2825,Z2825⟩,(R Z4396 u93 93)⟩,⟨⟨Z961,(R Z5375 u90 90),Z961,Z961⟩,⟨(R u121 Z2121 121),Z6732,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7663,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4962 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R Z5380 u90 90),Z969,Z969⟩,⟨Z2131,(R Z6738 u28 28),Z2131,Z2131⟩,⟨(R u116 Z3106 116),Z7708,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5059 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1207,(R (R Z5509 u93 93) u100 100),Z1207,Z1207⟩,⟨(R u12 Z2261 12),Z6866,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3575⟩,⟨⟨Z484,(R Z5155 u84 84),Z484,Z484⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5595 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),(R Z7075 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5308 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u103 103),Z5766,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2851 u63 63),(R Z7322 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4981,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5399 u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2186,Z6758,Z2186,Z2186⟩,⟨Z3335,Z7814,Z3335,Z3335⟩⟩,⟨⟨Z292,(R (R Z5080 u84 84) u90 90),Z292,Z292⟩,⟨(R u57 Z1248 57),(R (R Z5527 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6895,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3658⟩,⟨⟨(R Z543 u76 76),(R (R Z5196 u90 90) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5650,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2599 116),Z7124,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5958,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7461 u80 80),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4999 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),(R Z5421 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2224,(R Z6796 u28 28),Z2224,Z2224⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R (R Z5104 u84 84) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,(R Z5551 u93 93),Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R Z6933 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3735⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5223 u93 93) u100 100),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1703 65),(R (R Z5676 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),(R Z7198 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5345 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1966 104),Z6202,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2956 121),(R Z7523 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5450 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,Z6832,Z2245,Z2245⟩,Z3509⟩,⟨⟨(R u65 Z415 65),(R Z5125 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5570 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2440,Z7040,Z2440,Z2440⟩,Z3783⟩,⟨⟨Z654,(R Z5248 u100 100),Z654,Z654⟩,⟨(R Z1760 u100 100),Z5708,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7250 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5363 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6715,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7594 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4943 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4967 u93 93) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5385 u90 90),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),Z6742,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7742 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5514 u93 93),Z1222,Z1222⟩,⟨Z2274,Z6880,Z2274,Z2274⟩,Z3613⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5165 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,Z5605,Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z7083,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R (R Z5315 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z5790,Z1833,Z1833⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z7398 u80 80),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4985,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R (R Z5404 u90 90) u117 117),Z1079,Z1079⟩,⟨Z2194,(R Z6769 u28 28),Z2194,Z2194⟩,⟨Z3353,Z7837,Z3353,Z3353⟩⟩,⟨⟨Z296,(R (R (R Z5084 u84 84) u90 90) u117 117),Z296,Z296⟩,⟨(R u30 Z1293 30),(R Z5532 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2344 u125 125),Z6903,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3672⟩,⟨⟨(R u12 Z548 12),(R Z5200 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5660 u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z7145,Z2613,Z2613⟩,Z4112⟩,⟨⟨Z774,(R (R Z5332 u90 90) u93 93),Z774,Z774⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R Z7468 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5425 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,Z3446⟩,⟨⟨(R u7 Z336 7),(R (R Z5108 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R (R Z5555 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2402,(R Z6942 u80 80),Z2402,Z2402⟩,Z3756⟩,⟨⟨Z620,(R Z5229 u93 93),Z620,Z620⟩,⟨Z1723,(R Z5682 u100 100),Z1723,Z1723⟩,⟨Z2665,Z7204,Z2665,Z2665⟩,(R Z4182 u84 84)⟩,⟨⟨Z859,(R Z5349 u90 90),Z859,Z859⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4928⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5031,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1171 71),Z5461,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2249 12),(R Z6840 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R (R Z5131 u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1455 30),(R Z5575 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2454,Z7049,Z2454,Z2454⟩,Z3789⟩,⟨⟨Z663,Z5260,Z663,Z663⟩,⟨(R Z1764 u100 100),Z5723,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2809 126),Z7268,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4358⟩,⟨⟨Z926,(R Z5367 u90 90),Z926,Z926⟩,⟨(R u57 Z2086 57),Z6720,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7608,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4971 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5390 u90 90),Z1023,Z1023⟩,⟨Z2167,Z6748,Z2167,Z2167⟩,⟨(R u127 Z3257 127),(R Z7748 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z269,(R Z5071 u84 84),Z269,Z269⟩,⟨(R Z1229 u84 84),(R Z5518 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2291 u76 76),Z6887,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3641⟩,⟨⟨(R u12 Z499 12),(R Z5173 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u127 Z1589 127),Z5615,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7097 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R Z5319 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5800,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z7412 u80 80),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4989,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5409 u90 90),Z1108,Z1108⟩,⟨Z2212,(R (R Z6783 u28 28) u80 80),Z2212,Z2212⟩,Z3380⟩,⟨⟨(R u71 Z318 71),(R Z5091 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5538 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z6913,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3708⟩,⟨⟨(R u12 Z555 12),(R (R Z5204 u90 90) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1672 1),(R Z5665 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z7154,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1952 104),Z6002,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),(R Z7491 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5013,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5429 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,Z6814,Z2237,Z2237⟩,Z3491⟩,⟨⟨(R u7 Z342 7),(R (R Z5113 u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,(R Z5560 u93 93),Z1389,Z1389⟩,⟨(R Z2427 u63 63),(R Z6972 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3761⟩,⟨⟨Z632,(R Z5233 u93 93),Z632,Z632⟩,⟨Z1734,(R Z5688 u100 100),Z1734,Z1734⟩,⟨(R u116 Z2703 116),(R Z7217 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z879,(R (R Z5354 u90 90) u100 100),Z879,Z879⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5039,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z2253,(R Z6845 u28 28),Z2253,Z2253⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R Z5138 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5587 u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u104 Z2485 104),(R Z7058 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3806⟩,⟨⟨Z683,Z5278,Z683,Z683⟩,⟨Z1787,Z5753,Z1787,Z1787⟩,⟨(R u126 Z2816 126),Z7279,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4380 u93 93)⟩,⟨⟨Z943,(R Z5371 u90 90),Z943,Z943⟩,⟨(R u121 Z2115 121),Z6727,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z7639,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4976 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R Z5394 u90 90),Z1049,Z1049⟩,⟨Z2177,Z6753,Z2177,Z2177⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7799,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z288,(R (R (R Z5076 u84 84) u90 90) u100 100),Z288,Z288⟩,⟨(R Z1234 u84 84),(R (R Z5523 u93 93) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,(R Z6891 u28 28),Z2295,Z2295⟩,Z3649⟩,⟨⟨Z535,(R Z5190 u84 84),Z535,Z535⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R u116 Z2590 116),Z7107,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3866⟩,⟨⟨(R u71 Z748 71),(R (R Z5323 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5817,Z1894,Z1894⟩,⟨Z2908,(R (R Z7445 u28 28) u80 80),Z2908,Z2908⟩,Z4650⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4994 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z5415 u90 90),Z1118,Z1118⟩,⟨Z2219,(R Z6790 u80 80),Z2219,Z2219⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R Z5097 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R Z5544 u93 93),Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z6924,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨(R u12 Z564 12),Z5213,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1695 65),(R Z5670 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),(R Z7188 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5341 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1961 104),Z6138,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2951 121),Z7508,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5445 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z6825,Z2241,Z2241⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R Z5118 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R Z5566 u93 93),Z1393,Z1393⟩,⟨(R u127 Z2433 127),(R Z6994 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3776⟩,⟨⟨(R Z650 u93 93),Z5241,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,(R (R Z5694 u100 100) u117 117),Z1755,Z1755⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7234,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4286 u90 90)⟩,⟨⟨Z897,(R (R Z5358 u90 90) u100 100),Z897,Z897⟩,⟨(R u104 Z2072 104),Z6638,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5052 u117 117),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1197,Z5482,Z1197,Z1197⟩,⟨(R u12 Z2257 12),Z6859,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3569⟩,⟨⟨(R u12 Z453 12),(R Z5149 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5591 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2509 57),(R Z7068 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3826⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5286,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,(R Z5757 u117 117),Z1805,Z1805⟩,⟨Z2826,(R (R Z7297 u28 28) u80 80),Z2826,Z2826⟩,(R Z4403 u93 93)⟩,⟨⟨(R Z964 u84 84),(R Z5376 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2123 121),(R Z6733 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7689 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4963,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z5382 u90 90),Z971,Z971⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨(R u116 Z3117 116),Z7714,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5510 u93 93),Z1210,Z1210⟩,⟨(R u12 Z2262 12),Z6870,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3591⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5157 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,(R Z5596 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7078 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z5768,Z1820,Z1820⟩,⟨(R u127 Z2856 127),(R Z7354 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5400 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2187,Z6760,Z2187,Z2187⟩,⟨Z3337,Z7819,Z3337,Z3337⟩⟩,⟨⟨Z293,(R (R Z5081 u84 84) u90 90),Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2322,Z6897,Z2322,Z2322⟩,Z3661⟩,⟨⟨(R Z544 u76 76),(R Z5197 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5653 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2602 116),(R Z7129 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u12 Z770 12),(R (R Z5329 u90 90) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1921 u103 103) u117 117),Z5962,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u116 Z2917 116),(R Z7464 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5000 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z5422 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,Z3437⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5105 u84 84) u93 93),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1375,(R Z5552 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2394 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3737⟩,⟨⟨Z599,(R Z5225 u93 93),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5678 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R Z7199 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5346 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1968,Z6218,Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5451 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2246 12),Z6835,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3512⟩,⟨⟨(R u65 Z418 65),(R (R Z5127 u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5572 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2443 127),(R Z7043 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3784⟩,⟨⟨(R u30 Z655 30),(R Z5249 u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1761 u100 100),Z5714,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7253 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5364 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6716 u80 80),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3046 121),(R Z7596 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4968 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5386 u90 90) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6744,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7744 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z247,(R Z5068 u84 84),Z247,Z247⟩,⟨Z1223,(R Z5515 u93 93),Z1223,Z1223⟩,⟨Z2280,Z6884,Z2280,Z2280⟩,Z3620⟩,⟨⟨(R Z491 u90 90),(R Z5166 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,Z5608,Z1585,Z1585⟩,⟨Z2560,Z7084,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5316 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5793,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2878,(R Z7400 u80 80),Z2878,Z2878⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4986,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z5405 u90 90),Z1082,Z1082⟩,⟨Z2198,(R Z6779 u80 80),Z2198,Z2198⟩,⟨Z3372,Z7839,Z3372,Z3372⟩⟩,⟨⟨Z297,(R (R Z5085 u84 84) u90 90),Z297,Z297⟩,⟨(R u30 Z1294 30),(R Z5533 u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2345 u125 125),Z6905,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3675⟩,⟨⟨(R u12 Z550 12),(R Z5201 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1659,(R Z5661 u100 100),Z1659,Z1659⟩,⟨Z2632,Z7146,Z2632,Z2632⟩,(R Z4122 u84 84)⟩,⟨⟨(R u12 Z777 12),(R (R Z5333 u90 90) u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5986,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7470 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5007,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5426 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R Z6808 u28 28),Z2233,Z2233⟩,Z3447⟩,⟨⟨(R u7 Z337 7),(R (R Z5110 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5556 u93 93),Z1384,Z1384⟩,⟨Z2412,(R Z6949 u28 28),Z2412,Z2412⟩,Z3757⟩,⟨⟨Z623,(R Z5230 u93 93),Z623,Z623⟩,⟨Z1724,(R (R Z5683 u100 100) u117 117),Z1724,Z1724⟩,⟨(R u116 Z2693 116),(R Z7205 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4184 u84 84)⟩,⟨⟨Z864,(R Z5350 u90 90),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6418,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7568 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4929⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5033,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1172 71),Z5465,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,(R Z6841 u28 28),Z2250,Z2250⟩,Z3522⟩,⟨⟨(R u65 Z427 65),(R (R Z5132 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5579 u93 93),Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7050,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u30 Z664 30),Z5266,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u126 Z2812 126),Z7269,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4372 u93 93)⟩,⟨⟨Z938,(R Z5368 u90 90),Z938,Z938⟩,⟨(R u57 Z2089 57),(R Z6721 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7614,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4972 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R Z5391 u90 90),Z1032,Z1032⟩,⟨Z2171,(R Z6749 u80 80),Z2171,Z2171⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7750 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,(R (R Z5073 u84 84) u90 90),Z270,Z270⟩,⟨(R Z1230 u84 84),(R Z5519 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6888,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3642⟩,⟨⟨(R u12 Z500 12),(R Z5178 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u127 Z1597 127),Z5617,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7099,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R u71 Z742 71),(R Z5320 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z5805,Z1871,Z1871⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7413 u28 28) u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,Z4594⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4991 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R Z5410 u90 90),Z1112,Z1112⟩,⟨Z2213,(R Z6785 u80 80),Z2213,Z2213⟩,Z3382⟩,⟨⟨(R u71 Z319 71),(R Z5094 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5540 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),Z6918,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3710⟩,⟨⟨(R u12 Z557 12),(R Z5205 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1689 65),(R Z5666 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2638 u52 52),Z7155,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z821 1),(R (R Z5337 u90 90) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u104 Z1953 104),Z6014,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),Z7494,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z88,Z5015,Z88,Z88⟩,⟨(R u7 Z1143 7),Z5435,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z6815,Z2238,Z2238⟩,Z3498⟩,⟨⟨(R u71 Z361 71),(R (R Z5115 u84 84) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z5561 u93 93),Z1390,Z1390⟩,⟨Z2428,Z6978,Z2428,Z2428⟩,Z3762⟩,⟨⟨(R Z646 u93 93),(R Z5235 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1735,(R (R Z5689 u100 100) u117 117),Z1735,Z1735⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7219,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z882,(R (R Z5355 u90 90) u100 100),Z882,Z882⟩,⟨(R u7 Z1997 7),(R Z6554 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7581,Z3018,Z3018⟩,Z4934⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5040,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1189,Z5475,Z1189,Z1189⟩,⟨Z2254,(R Z6847 u28 28),Z2254,Z2254⟩,Z3548⟩,⟨⟨Z436,(R Z5142 u84 84),Z436,Z436⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5588 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2491 104),Z7060,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3823⟩,⟨⟨Z696,Z5279,Z696,Z696⟩,⟨Z1788,Z5754,Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z7287,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4388 u93 93)⟩,⟨⟨Z956,(R Z5373 u90 90),Z956,Z956⟩,⟨(R u121 Z2117 121),Z6728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7645 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4977 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,(R Z5395 u90 90),Z1050,Z1050⟩,⟨Z2180,(R Z6754 u28 28),Z2180,Z2180⟩,⟨Z3318,Z7800,Z3318,Z3318⟩⟩,⟨⟨Z289,(R (R Z5077 u84 84) u90 90),Z289,Z289⟩,⟨Z1235,(R (R Z5524 u93 93) u100 100),Z1235,Z1235⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,Z3651⟩,⟨⟨Z538,(R Z5193 u90 90),Z538,Z538⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2593,Z7110,Z2593,Z2593⟩,Z3868⟩,⟨⟨(R u71 Z749 71),(R Z5324 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1895,(R Z5839 u117 117),Z1895,Z1895⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z7446 u28 28) u80 80),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4995 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R Z5418 u93 93),Z1121,Z1121⟩,⟨Z2220,Z6793,Z2220,Z2220⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R (R Z5098 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R (R Z5547 u93 93) u117 117),Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z6925,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5216,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1698 65),(R Z5672 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),(R (R Z7192 u28 28) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5342 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1962 104),Z6142,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2952 121),(R Z7512 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5019,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5446 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z6826,Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5119 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1427,(R Z5567 u93 93),Z1427,Z1427⟩,⟨Z2434,Z7012,Z2434,Z2434⟩,Z3778⟩,⟨⟨(R Z651 u93 93),(R Z5243 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R Z5696 u100 100),Z1756,Z1756⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7240,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4288 u90 90)⟩,⟨⟨Z909,(R (R (R Z5359 u90 90) u100 100) u117 117),Z909,Z909⟩,⟨(R u104 Z2076 104),Z6642,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5054,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,Z5485,Z1200,Z1200⟩,⟨(R u12 Z2258 12),Z6860,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3570⟩,⟨⟨(R u12 Z456 12),(R Z5150 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5592 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2512 57),(R Z7069 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827⟩,⟨⟨(R Z703 u94 94),Z5289,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5759,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2828,(R Z7299 u80 80),Z2828,Z2828⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5377 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2125 121),Z6734,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7690 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4964,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5383 u90 90),Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),Z6740,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7719,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5061 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R Z5511 u93 93),Z1212,Z1212⟩,⟨Z2269,Z6871,Z2269,Z2269⟩,Z3608⟩,⟨⟨(R Z488 u76 76),(R Z5158 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,Z5598,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7079 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R u7 Z713 7),(R (R Z5313 u90 90) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R u127 Z2860 127),(R Z7355 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5401 u90 90),Z1076,Z1076⟩,⟨Z2188,Z6761,Z2188,Z2188⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨Z294,(R (R Z5082 u84 84) u90 90),Z294,Z294⟩,⟨(R u121 Z1277 121),(R (R Z5529 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6898,Z2334,Z2334⟩,Z3663⟩,⟨⟨Z545,(R Z5198 u90 90),Z545,Z545⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5655 u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2605,(R Z7130 u28 28),Z2605,Z2605⟩,(R Z4068 u93 93)⟩,⟨⟨(R u12 Z771 12),(R (R Z5330 u90 90) u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5970 u80 80),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u104 Z2920 104),(R Z7465 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R Z5423 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,Z3439⟩,⟨⟨Z334,(R (R Z5106 u84 84) u93 93),Z334,Z334⟩,⟨Z1376,(R Z5553 u93 93),Z1376,Z1376⟩,⟨Z2396,(R Z6938 u80 80),Z2396,Z2396⟩,Z3738⟩,⟨⟨Z609,(R Z5227 u93 93),Z609,Z609⟩,⟨Z1706,(R Z5680 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2649 116),Z7202,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5347 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,(R (R Z6310 u28 28) u80 80),Z1969,Z1969⟩,⟨(R u121 Z2961 121),(R Z7527 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4926⟩⟩,⟨⟨⟨Z141,Z5026,Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5452 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,Z6836,Z2247,Z2247⟩,Z3515⟩,⟨⟨(R u65 Z421 65),(R (R Z5128 u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5573 u93 93) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2446 127),Z7045,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3786⟩,⟨⟨Z657,(R Z5251 u100 100),Z657,Z657⟩,⟨(R Z1762 u100 100),Z5715,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7265,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4304 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5365 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6717,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z3047 121),Z7605,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4969 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5387 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2164,Z6745,Z2164,Z2164⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7745 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z267,(R (R Z5069 u84 84) u117 117),Z267,Z267⟩,⟨Z1224,(R Z5516 u93 93),Z1224,Z1224⟩,⟨(R Z2289 u100 100),Z6885,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3633⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5170 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u127 Z1586 127),Z5610,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7091,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R Z5317 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1842 u52 52),Z5794,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7401 u28 28) u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,Z4526⟩⟩,⟨⟨⟨Z35,(R Z4987 u117 117),Z35,Z35⟩,⟨Z1088,(R Z5406 u90 90),Z1088,Z1088⟩,⟨Z2207,(R Z6780 u80 80),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u7 Z315 7),(R (R Z5086 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5534 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),Z6906,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3677⟩,⟨⟨(R u12 Z551 12),(R Z5202 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1663 1),(R Z5663 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7148,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z782,(R (R Z5334 u90 90) u93 93),Z782,Z782⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5990 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7471 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5008 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z6810,Z2234,Z2234⟩,Z3472⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z5557 u93 93),Z1386,Z1386⟩,⟨(R Z2425 u63 63),Z6955,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3759⟩,⟨⟨Z625,(R (R Z5231 u93 93) u117 117),Z625,Z625⟩,⟨Z1726,(R Z5685 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2694 116),Z7211,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4192 u90 90)⟩,⟨⟨Z875,(R (R Z5352 u90 90) u100 100),Z875,Z875⟩,⟨(R u7 Z1993 7),Z6422,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7570,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4930⟩⟩,⟨⟨⟨Z164,Z5036,Z164,Z164⟩,⟨(R u71 Z1174 71),Z5470,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2251 12),(R Z6842 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u61 61),(R (R Z5582 u93 93) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7054,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3803⟩,⟨⟨(R u30 Z666 30),Z5268,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1771,Z5732,Z1771,Z1771⟩,⟨(R u126 Z2813 126),Z7274,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z940,(R (R Z5369 u90 90) u117 117),Z940,Z940⟩,⟨(R u57 Z2095 57),Z6723,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7619,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4973 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R Z5392 u90 90),Z1044,Z1044⟩,⟨Z2173,Z6750,Z2173,Z2173⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7751 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z284,(R (R (R Z5074 u84 84) u90 90) u93 93),Z284,Z284⟩,⟨(R Z1231 u84 84),(R (R Z5521 u93 93) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6889,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3644⟩,⟨⟨(R u12 Z503 12),(R Z5181 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u127 Z1598 127),Z5625,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7100,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R u71 Z745 71),(R Z5321 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z5809,Z1879,Z1879⟩,⟨(R u116 Z2905 116),(R Z7415 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4598⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4992 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5412 u90 90) u117 117),Z1114,Z1114⟩,⟨Z2216,(R Z6786 u80 80),Z2216,Z2216⟩,Z3384⟩,⟨⟨(R u71 Z320 71),(R Z5095 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5542 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2382 126),Z6919,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3712⟩,⟨⟨(R u12 Z559 12),(R Z5206 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1692 65),(R (R Z5668 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),Z7167,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5338 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1954 104),Z6018,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7497,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5440,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,Z3500⟩,⟨⟨(R u71 Z363 71),(R Z5116 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,(R Z5563 u93 93),Z1391,Z1391⟩,⟨(R u127 Z2430 127),(R Z6982 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3763⟩,⟨⟨Z647,Z5237,Z647,Z647⟩,⟨Z1743,(R Z5691 u100 100),Z1743,Z1743⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7223,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨Z885,(R (R Z5356 u90 90) u100 100),Z885,Z885⟩,⟨(R u104 Z2070 104),Z6602,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3020 57),Z7584,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5048,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1193,Z5476,Z1193,Z1193⟩,⟨(R u12 Z2255 12),Z6856,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3564⟩,⟨⟨Z440,(R Z5143 u84 84),Z440,Z440⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5589 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7061,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3824⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5280,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1790,Z5755,Z1790,Z1790⟩,⟨(R Z2821 u117 117),(R Z7293 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4392 u93 93)⟩,⟨⟨Z958,(R Z5374 u90 90),Z958,Z958⟩,⟨(R u121 Z2119 121),Z6731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7648 u28 28),Z3071,Z3071⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4979 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),(R Z5397 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2183,Z6756,Z2183,Z2183⟩,⟨Z3326,Z7804,Z3326,Z3326⟩⟩,⟨⟨Z290,(R (R Z5078 u84 84) u90 90),Z290,Z290⟩,⟨(R u57 Z1239 57),(R (R Z5525 u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3653⟩,⟨⟨(R Z540 u76 76),(R (R Z5194 u90 90) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1620 30),Z5636,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2596,Z7120,Z2596,Z2596⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z5325 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z5858 u117 117),Z1902,Z1902⟩,⟨(R u116 Z2911 116),(R (R Z7447 u28 28) u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4997 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),(R (R Z5419 u93 93) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,Z6794,Z2222,Z2222⟩,Z3390⟩,⟨⟨(R u71 Z327 71),(R (R Z5102 u84 84) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5548 u93 93),Z1370,Z1370⟩,⟨(R u126 Z2390 126),Z6928,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3719⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5220,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1700 65),(R Z5673 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),(R Z7194 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5343 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1963 104),Z6154,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2953 121),Z7515,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5021,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5447 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,(R Z6829 u28 28),Z2243,Z2243⟩,Z3506⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5120 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5568 u93 93) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2437 127),Z7018,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3780⟩,⟨⟨Z652,Z5245,Z652,Z652⟩,⟨Z1758,(R (R Z5698 u100 100) u117 117),Z1758,Z1758⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7244,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4292 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5360 u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6713,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5057 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,Z5501,Z1203,Z1203⟩,⟨Z2259,Z6863,Z2259,Z2259⟩,Z3572⟩,⟨⟨Z459,(R Z5151 u84 84),Z459,Z459⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5593 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2518 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5292,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5762,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2829,(R Z7300 u80 80),Z2829,Z2829⟩,Z4458⟩,⟨⟨(R Z967 u84 84),(R (R Z5378 u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2126 121),Z6735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7693 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27516 ok27516)
