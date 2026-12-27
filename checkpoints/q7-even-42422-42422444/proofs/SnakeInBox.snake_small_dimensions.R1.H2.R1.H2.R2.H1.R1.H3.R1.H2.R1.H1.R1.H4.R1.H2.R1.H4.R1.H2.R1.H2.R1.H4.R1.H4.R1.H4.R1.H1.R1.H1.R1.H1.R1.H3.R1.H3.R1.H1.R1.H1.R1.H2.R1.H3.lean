import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116553870164008) (lf 90117) (lf 90117)) (node (lf 95119165653132) (lf 1008923970718318650) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 1130496976098770982) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 111063023091786) (lf 3326217) (lf 3326217))) (node (node (lf 647185) (lf 9371765739143089799212) (lf 647185) (lf 647185)) (node (lf 483357) (lf 9150503904843137646664) (lf 483357) (lf 483357)) (node (lf 14832803997) (lf 138001863393348) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 14563942549) (lf 1008911876090232884) (lf 14563942549) (lf 14563942549)) (node (lf 125908377247941) (lf 1080983764853407834) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040425) (lf 909828289194442764) (lf 6913040425) (lf 6913040425)) (lf 3219847)) (node (node (lf 15100813469) (lf 1008906378532044854) (lf 15100813469) (lf 15100813469)) (node (lf 13691871426) (lf 1130500273425743892) (lf 13691871426) (lf 13691871426)) (node (lf 1859795) (lf 7969786161343779700768) (lf 1859795) (lf 1859795)) (lf 918820090991296540))) (node (node (node (lf 1597587) (lf 1080969471201902632) (lf 1597587) (lf 1597587)) (node (lf 11215908654132547092496) (lf 1117015860944044090) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1108003719927611542) (lf 1103478677137915946) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227927) (lf 7969903275824812474438) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 8412616112101741101100) (lf 1812111379) (lf 1812111379)) (node (lf 11732696719070832541726) (lf 9371927884122838220872) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332690018385) (lf 138004682096720) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)) (node (node (lf 50031738740763) (lf 1117002666804314164) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007083520195) (lf 1144050653250650218) (lf 127007083520195) (lf 127007083520195)) (node (lf 8120770601) (lf 101165002522644) (lf 8120770601) (lf 8120770601)) (lf 109955995041803)) (node (node (lf 55528357437477) (lf 8043699250522946633782) (lf 55528357437477) (lf 55528357437477)) (node (lf 120960038027404) (lf 134702523662358) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798647) (lf 828759099599880230) (lf 7986798647) (lf 7986798647)) (lf 8412616103305648078876))) (node (node (node (lf 11074117765) (lf 1080980466318344232) (lf 11074117765) (lf 11074117765)) (node (lf 1387137825643986964) (lf 7822320312737077985344) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043093) (lf 1103490772168654896) (lf 136903762043093) (lf 136903762043093)) (lf 3260711)) (node (node (lf 10182981046450943836164) (lf 8855464070661142249516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115221553312) (lf 9372026963314640552008) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 7969876220142187741192) (lf 15369789635) (lf 15369789635)) (lf 3244383)) (node (node (lf 2214830101) (lf 1117010363385823284) (lf 2214830101) (lf 2214830101)) (node (lf 5973286983) (lf 1130514566271811592) (lf 5973286983) (lf 5973286983)) (node (lf 13503584177088541573198) (lf 765694405394120726) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 1080969471201902603)) (node (node (lf 127005875298467) (lf 9372062982216054931510) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 1130507970409906202) (lf 62128917192781) (lf 62128917192781)) (node (lf 1121531563521802424) (lf 7969885246033140170794) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1144000075715657756))) (node (node (node (lf 106507) (lf 1117019159478976552) (lf 106507) (lf 106507)) (node (lf 9076653869361651925142) (lf 9371909865326282195008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 134704671424600) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 14429642899) (lf 112155286782004) (lf 14429642899) (lf 14429642899)) (node (lf 55531042054213) (lf 9150666041026793046100) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 666609716033650700) (lf 61029808365639) (lf 61029808365639)) (lf 3309935)) (node (node (lf 2214846491) (lf 1117018059967332404) (lf 2214846491) (lf 2214846491)) (node (lf 119310502109321) (lf 1103478675124649996) (lf 119310502109321) (lf 119310502109321)) (node (lf 974947) (lf 8781505945485701529622) (lf 974947) (lf 974947)) (lf 9150359765465805717532)) (node (node (lf 10994520700901422022666) (lf 981894675969933370) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430134467) (lf 1130522264463933472) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 909823887121399856) (lf 3162371) (lf 3162371)) (lf 109955995041832)))) (node (node (node (node (lf 155655) (lf 125351036928040) (lf 155655) (lf 155655)) (node (lf 1564849) (lf 1117010363385823290) (lf 1564849) (lf 1564849)) (node (lf 47834326425623) (lf 138001058676774) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 130854232637534) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 954857684640153644) (lf 1140957193) (lf 1140957193)) (node (lf 434221) (lf 8486457146985404858440) (lf 434221) (lf 434221)) (node (lf 53332690034719) (lf 138001997496390) (lf 53332690034719) (lf 53332690034719)) (lf 3375437)) (node (node (lf 12416458889) (lf 1080969471201902644) (lf 12416458889) (lf 12416458889)) (node (lf 7822338331541218279556) (lf 9150612004428334268512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016393) (lf 909804095912099852) (lf 8121016393) (lf 8121016393)) (lf 3408255)) (node (node (lf 2617548835) (lf 1144014369366425654) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1130514567077117972) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7969849211738563002400) (lf 2040053) (lf 2040053)) (lf 1008892084880883740))) (node (node (node (lf 872488965) (lf 954873077803057192) (lf 872488965) (lf 872488965)) (node (lf 12953460909) (lf 1117018059967332410) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1130511270018580522) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 8781623065464292442182) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 8486421102795223040044) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1130534362850115672) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424599)) (node (node (lf 85232590957989897410068490) (lf 1117004865827602484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457260597442) (lf 1130485978969063432) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630361895557480490) (lf 972858889278717972) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126450682724363)) (node (node (lf 125905692565637) (lf 8265105215404137693238) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1130514567211335702) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 909828290939273254) (lf 16712130775) (lf 16712130775)) (lf 8265096193911231774748))) (node (node (node (lf 13221798021) (lf 1117010363385823272) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544503578646) (lf 8486403099391829803072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272279) (lf 134701986218032) (lf 15101272279) (lf 15101272279)) (lf 3244331)) (node (node (lf 14295408773) (lf 9150620983040286703660) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 9372062994310682837068) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 88521223397517) (lf 1080983764853276724) (lf 88521223397517) (lf 88521223397517)) (node (lf 5436416069) (lf 137997836861448) (lf 5436416069) (lf 5436416069)) (node (lf 17114734831) (lf 792716003158392854) (lf 17114734831) (lf 17114734831)) (lf 1144040757645852683)) (node (node (lf 22542605918217) (lf 963875879145439290) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901283135817486237712) (lf 137999044706330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056411) (lf 1071950177185169450) (lf 2056411) (lf 2056411)) (lf 94561892663336))) (node (node (node (lf 1155085) (lf 1117024657037197352) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 9371954901322555981888) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 138004682702958) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309887)) (node (node (lf 10805764245) (lf 123151745237044) (lf 10805764245) (lf 10805764245)) (node (lf 97926681079912863791333380) (lf 8855446079352376918102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 6493929530858903093260) (lf 135805726941383) (lf 135805726941383)) (lf 3391859)) (node (node (lf 2080595991) (lf 1144040757645852724) (lf 2080595991) (lf 2080595991)) (node (lf 118760746303624) (lf 134699570298892) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023669) (lf 7969903249436533407766) (lf 2023669) (lf 2023669)) (lf 900805692213329948)) (node (node (lf 11544125602) (lf 109958276907066) (lf 11544125602) (lf 11544125602)) (node (lf 8043744303020015894674) (lf 1130494776941264932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 972874282844225584) (lf 3227907) (lf 3227907)) (lf 119852807651368)))) (node (node (node (node (lf 286739) (lf 136347495383080) (lf 286739) (lf 286739)) (node (lf 1958059) (lf 119853881704506) (lf 1958059) (lf 1958059)) (node (lf 119311441748167) (lf 1130512369261789222) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 8781541996272953114686) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 1026915279751823404) (lf 2214731785) (lf 2214731785)) (node (lf 35738356244535) (lf 8265105225299742343240) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 134703731048522) (lf 69825364451407) (lf 69825364451407)) (lf 3211601)) (node (node (lf 828750302433935496) (lf 954873077803057204) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8412670172896167501956) (lf 8855473108646722584676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584129097) (lf 6493929535256949604372) (lf 7584129097) (lf 7584129097)) (lf 85765396856843)) (node (node (lf 11476967587) (lf 8265006136212335362102) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1130488178931875862) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 972865486348484640) (lf 8523817079) (lf 8523817079)) (lf 1116978477548388380))) (node (node (node (lf 1409392645) (lf 1080973869248479272) (lf 1409392645) (lf 1409392645)) (node (lf 131954281685164) (lf 1144040757645852730) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287332425) (lf 1130522265135022122) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 8781623067663315697738) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 9150539918246993887276) (lf 12013723795) (lf 12013723795)) (node (lf 4362477601) (lf 1035937872572366920) (lf 4362477601) (lf 4362477601)) (node (lf 15101296800) (lf 7969714090555602108424) (lf 15101296800) (lf 15101296800)) (lf 3277145)) (node (node (lf 14631010459) (lf 116555346772020) (lf 14631010459) (lf 14631010459)) (node (lf 1646665) (lf 1130493675550572552) (lf 1646665) (lf 1646665)) (node (lf 62129856929871) (lf 7305604289999667413014) (lf 62129856929871) (lf 62129856929871)) (lf 116553870163979)) (node (node (lf 125355869642884) (lf 9371927874227233570870) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 137998776385558) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 1071957877524906022) (lf 17114783927) (lf 17114783927)) (lf 8855401011470265925660))) (node (node (node (lf 581639) (lf 1144034160575987752) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 8265060184905422045248) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 138000521216048) (lf 15101272277) (lf 15101272277)) (lf 3244337)) (node (node (lf 47832446984211) (lf 100059450884148) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235326147) (lf 9150548947436481200212) (lf 15235326147) (lf 15235326147)) (node (lf 134155788370084) (lf 6124985642184786214924) (lf 134155788370084) (lf 134155788370084)) (lf 3228009)) (node (node (lf 121506840682645) (lf 1035951066443415604) (lf 121506840682645) (lf 121506840682645)) (node (lf 4899512329) (lf 1130485979237498892) (lf 4899512329) (lf 4899512329)) (node (lf 7584210993) (lf 909828289865531414) (lf 7584210993) (lf 7584210993)) (lf 900805692213231644)) (node (node (lf 2751782921) (lf 1035933474257109050) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 1103472079396962336) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 101166881570864) (lf 69826438225983) (lf 69826438225983)) (lf 1026915279751708712))) (node (node (node (lf 81000834017446539126980612) (lf 900814488306352172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341803) (lf 9371981922920320254016) (lf 4228341803) (lf 4228341803)) (node (lf 15101305051) (lf 138001460625470) (lf 15101305051) (lf 15101305051)) (lf 3195205)) (node (node (lf 10805764233) (lf 131948912001076) (lf 10805764233) (lf 10805764233)) (node (lf 125907571876035) (lf 9150666042126304673878) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 7305676342096147333132) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619)) (node (node (lf 6375596055) (lf 1117024657037197364) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219)) (lf 1008892084880834588)) (node (node (lf 26941055131661) (lf 981896874993221690) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 134702523777060) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 104465953325118) (lf 3350935) (lf 3350935)) (lf 7113965608)))) (node (node (node (node (lf 1204357) (lf 963875879145439272) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1026943867054456890) (lf 1450033) (lf 1450033)) (node (lf 972895731106496662) (lf 1103500667102363686) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195157) (lf 1071961172301447230) (lf 3195157) (lf 3195157))) (node (node (lf 5436088337) (lf 1144008871808286764) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705591) (lf 8265123239698251857992) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1130534361910591562) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342673)) (node (node (lf 972878685320429704) (lf 1026930672914726964) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 98530627489893313900199942) (lf 1117019159479009382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778593321) (lf 720657309608706068) (lf 6778593321) (lf 6778593321)) (lf 131948911853575)) (node (node (lf 15235080355) (lf 8043681236124437119030) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 1130494776001740822) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 828753601907441700) (lf 8523800679) (lf 8523800679)) (lf 864776897476165660))) (node (node (node (lf 10000343173) (lf 963886874261880872) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 1117024657037197370) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 138001058758704) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 8855419034664868462636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 869299194036617376) (lf 1080973869248757832) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806307) (lf 882806691161735176) (lf 6778806307) (lf 6778806307)) (lf 3440987)) (node (node (lf 18143888236565) (lf 1008923970718318644) (lf 18143888236565) (lf 18143888236565)) (node (lf 40136939708425) (lf 1103478674856214536) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 7969714098252183502870) (lf 61030076833871) (lf 61030076833871)) (lf 7114014727)) (node (node (lf 10846928731713944436742) (lf 9150611981338590085174) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1071947978162028582) (lf 2039929) (lf 2039929)) (lf 9150611967044938924060))) (node (node (node (lf 79791760605864921497911300) (lf 1035953265466703912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 134703329247300) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 10256777044238822162438) (lf 100062672109620) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8338874188302428700867) (lf 8486529211176512684116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986864231) (lf 7010429357724455305228) (lf 7986864231) (lf 7986864231)) (lf 3457387)) (node (node (lf 990879889489084564) (lf 1144037459110920244) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973286921) (lf 1130493675819008012) (lf 5973286921) (lf 5973286921)) (node (lf 16175186096) (lf 7305766419586253045782) (lf 16175186096) (lf 16175186096)) (lf 1116978477548240924)) (node (node (lf 3288670217) (lf 1144019866924613690) (lf 3288670217) (lf 3288670217)) (node (lf 14698586323) (lf 1130500274231050272) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884026638398) (lf 7969849220534656024624) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1116987273641295912))) (node (node (node (lf 112160656171140) (lf 1080958476085526572) (lf 112160656171140) (lf 112160656171140)) (node (lf 11584834533905444192282) (lf 9150666030031676768320) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305045) (lf 1130512371275055172) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 14563860617) (lf 918839882200645684) (lf 14563860617) (lf 14563860617)) (node (lf 125907840344261) (lf 8855446081551400173658) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 792710505600253964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 10625612834976808796176) (lf 900819985864540214) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385855918090) (lf 1103473178103300116) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603)) (lf 1116978477548339228)) (node (node (lf 95119232770189) (lf 1035944469373550650) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1130514568150859812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 909834889216999492) (lf 3211529) (lf 3211529)) (lf 1008906378532012072))))) (node (node (node (node (node (lf 155653) (lf 117653516009512) (lf 155653) (lf 155653)) (node (lf 96768634421388) (lf 1035945568885194810) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 1103478676869480486) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 972888582535184458) (lf 3178765) (lf 3178765))) (node (node (lf 253963) (lf 864785690750566444) (lf 253963) (lf 253963)) (node (lf 532533) (lf 7896161336625625464904) (lf 532533) (lf 532533)) (node (lf 14832738461) (lf 1130534361507938372) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 12416360585) (lf 1026926274868150324) (lf 12416360585) (lf 12416360585)) (node (lf 125907840311429) (lf 1144034160576118874) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121098343) (lf 101164465651724) (lf 8121098343) (lf 8121098343)) (lf 3416479)) (node (node (lf 123708011454621) (lf 1035927976698921014) (lf 123708011454621) (lf 123708011454621)) (node (lf 14631403723) (lf 134702523645972) (lf 14631403723) (lf 14631403723)) (node (lf 1859763) (lf 8781442900588476366880) (lf 1859763) (lf 1859763)) (lf 954848888547131420))) (node (node (node (lf 1597603) (lf 1116998268757737512) (lf 1597603) (lf 1597603)) (node (lf 11216124826914660876304) (lf 1144037459110920250) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 1130500274902138922) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 8781560015069509140550) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 8486403088396713525292) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 8412724213885960978504) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 134704670687320) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 1144024264971190324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023060679) (lf 9372063014101892137072) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605658701896) (lf 855765298430066708) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 116553870114827)) (node (node (lf 55528894308389) (lf 8265060179407863906358) (lf 55528894308389) (lf 55528894308389)) (node (lf 990904631520952460) (lf 138001058545686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 855785095410728998) (lf 7986667575) (lf 7986667575)) (lf 8486403079600620503068))) (node (node (node (lf 13221601413) (lf 1117009263874179112) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 8043681241621995257920) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130512369932877872) (lf 14564384981) (lf 14564384981)) (lf 3309863)) (node (node (lf 10537312403) (lf 9150611975841031946284) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 9371927886321861476428) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 891787498379329544) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 2214830093) (lf 1144031961552699444) (lf 2214830093) (lf 2214830093)) (node (lf 48933166964745) (lf 134699301863432) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584177088541540430) (lf 828759098526138390) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 963886874261880843)) (node (node (lf 15503646887) (lf 900825483422728250) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 1130511268944838682) (lf 62128917192777) (lf 62128917192777)) (node (lf 1121531563521802424) (lf 909820588586516522) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9150666010240467468316))) (node (node (node (lf 221195) (lf 1144040757645852712) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 8265123235300205346880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 16443179102) (lf 52232909840411) (lf 52232909840411)) (lf 3162431)) (node (node (lf 14429905047) (lf 116553870164020) (lf 14429905047) (lf 14429905047)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 2214846487) (lf 126450951569460) (lf 2214846487) (lf 2214846487)) (node (lf 118760746303684) (lf 1130500272888872972) (lf 118760746303684) (lf 118760746303684)) (node (lf 974931) (lf 8781532967083465801750) (lf 974931) (lf 974931)) (lf 819740897712701468)) (node (node (lf 10994736873683535806474) (lf 1008916274136809530) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14430134419) (lf 137999447474208) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 8781560002974881234992) (lf 3187075) (lf 3187075)) (lf 112155286732840)))) (node (node (node (node (lf 155659) (lf 126450682773544) (lf 155659) (lf 155659)) (node (lf 1958065) (lf 1144031961552699450) (lf 1958065) (lf 1958065)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 891817185193279550) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 963864884029112364) (lf 2214731789) (lf 2214731789)) (node (lf 434205) (lf 8855392028460266979400) (lf 434205) (lf 434205)) (node (lf 69825498701911) (lf 1103500669249847366) (lf 69825498701911) (lf 69825498701911)) (lf 3391821)) (node (node (lf 14563942537) (lf 1116998268757737524) (lf 14563942537) (lf 14563942537)) (node (lf 8412634141899923931268) (lf 9150666047623862812768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 972854491232206860) (lf 8121016361) (lf 8121016361)) (lf 3441023)) (node (node (lf 2885984291) (lf 7527136373262611120182) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 1103500665894404116) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 7969885240535582031904) (lf 2007269) (lf 2007269)) (lf 1035913683047759900))) (node (node (node (lf 1409359877) (lf 1008916274136809512) (lf 1409359877) (lf 1409359877)) (node (lf 16174686381) (lf 126450951569466) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 1130512369530224682) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 1071965570348073030) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 8855355984270085161004) (lf 12013707411) (lf 12013707411)) (node (lf 4362592305) (lf 1026930673317609544) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315872) (lf 138004682096734) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178841)) (node (node (lf 120407060603027) (lf 963886874261880884) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035945575462789314) (lf 1130488177992351752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1957999) (lf 1071938082557263892) (lf 1957999) (lf 1957999)) (lf 136347495333899)) (node (node (lf 94569074278532) (lf 8855401025763917086774) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 137998776270870) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 101166210482214) (lf 16712130743) (lf 16712130743)) (lf 8855392004271011168284))) (node (node (node (lf 73735) (lf 1035947767908483112) (lf 73735) (lf 73735)) (node (lf 11437512780695877238806) (lf 900825485704495168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 138000521101360) (lf 14564384969) (lf 14564384969)) (lf 3309867)) (node (node (lf 117108525670533) (lf 1080958476085968940) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 8265105231896812109908) (lf 13356277955) (lf 13356277955)) (node (lf 6778560549) (lf 5682263784414951669772) (lf 6778560549) (lf 6778560549)) (lf 3440993)) (node (node (lf 121506840682651) (lf 1117012562409111604) (lf 121506840682651) (lf 121506840682651)) (node (lf 44535120437257) (lf 1130534357481406472) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654084813030) (lf 7969786155846221561878) (lf 139654084813030) (lf 139654084813030)) (lf 774704900767809564)) (node (node (lf 2751782949) (lf 981890277923356730) (lf 2751782949) (lf 2751782949)) (node (lf 101553901350691461298454544) (lf 1130522264061280282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056413) (lf 8781623050071129653290) (lf 2056413) (lf 2056413)) (lf 900814488306286632))) (node (node (node (lf 42334217805837) (lf 1144046255204073512) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 8486529200181396406336) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1130511271360757822) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 10134659209) (lf 125351036928052) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115941660810297348) (lf 9150593984532266614870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 8781325796003048243212) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 4228112411) (lf 131948912394292) (lf 4228112411) (lf 4228112411)) (node (lf 118760746287240) (lf 137998105182220) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056437) (lf 972859988790345750) (lf 2056437) (lf 2056437)) (lf 954848888547082268)) (node (node (lf 1417261) (lf 1080973869248479290) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 8781623053369664536624) (lf 3252619) (lf 3252619)) (lf 123151745187880)))) (node (node (node (node (lf 548883) (lf 139646432919592) (lf 548883) (lf 548883)) (node (lf 1564839) (lf 1080983764853276730) (lf 1564839) (lf 1564839)) (node (lf 135804250415303) (lf 1130514568285077542) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293455) (lf 909831583702794302) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 94565114003500) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244511) (lf 8855401035659521736776) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451359) (lf 138002265931850) (lf 69825364451359) (lf 69825364451359)) (lf 3244369)) (node (node (lf 972865490509791368) (lf 963880277192015924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 7584129065) (lf 7010438369321756573716) (lf 7584129065) (lf 7584129065)) (lf 85765799510027)) (node (node (lf 12013838499) (lf 8486367065097252634678) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 1130491477466808342) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 1071944679627030560) (lf 8121147495) (lf 8121147495)) (lf 1144000075715264540))) (node (node (node (lf 4630618117) (lf 1117002666804314152) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 131948912394298) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138000118562858) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 1071967769371328586) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 8486466138791496826924) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 8855473093253559795784) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101264032) (lf 828752500516749320) (lf 15101264032) (lf 15101264032)) (lf 3342681)) (node (node (lf 119857237680274) (lf 1080980466318344244) (lf 119857237680274) (lf 119857237680274)) (node (lf 44535120453701) (lf 1103473177297993736) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 6493974572352735019030) (lf 69826572574823) (lf 69826572574823)) (lf 117653516009483)) (node (node (lf 1368103) (lf 8412724203990356328502) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 7305766428382346068006) (lf 16577781975) (lf 16577781975)) (lf 9150548916650155622428))) (node (node (node (lf 1122313) (lf 1026943867054456872) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 8265096213702441074752) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 1103512762401538096) (lf 136903762026697) (lf 136903762026697)) (lf 3260721)) (node (node (lf 47832447049751) (lf 864791188308672564) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 6272559594774731063308) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359083)) (node (node (lf 121506840682637) (lf 123152416636980) (lf 121506840682637) (lf 121506840682637)) (node (lf 5973352521) (lf 1130488178260787212) (lf 5973352521) (lf 5973352521)) (node (lf 62129856716849) (lf 101165136740374) (lf 62129856716849) (lf 62129856716849)) (lf 1026906483658653724)) (node (node (lf 26940786647049) (lf 105560230330426) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 1130494776672829472) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 972878686393663536) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1035922479140667432))) (node (node (node (lf 112710479093893) (lf 1008900880973856812) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341787) (lf 1080969471202246720) (lf 4228341787) (lf 4228341787)) (node (lf 14832853205) (lf 1130522266477199422) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 12416458903) (lf 136347495383092) (lf 12416458903) (lf 12416458903)) (node (lf 125907840311491) (lf 9372026971011221946454) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 828759097855049740) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375481)) (node (node (lf 6375858207) (lf 1144046255204073524) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 1130488178797658132) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 828753601236353050) (lf 2056439) (lf 2056439)) (lf 1035913683047710748)) (node (node (lf 24741897609229) (lf 1080976068271767610) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 138001058660388) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 972881985465417790) (lf 3514795) (lf 3514795)) (lf 131948911951912)))) (node (node (node (node (lf 1335429) (lf 1026926274868150312) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 1035951066443415610) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108004270019068054) (lf 134701315244070) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227925) (lf 972881979425620030) (lf 3227925) (lf 3227925))) (node (node (lf 5436219409) (lf 864785693569187884) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893935570974) (lf 8412697192288196706376) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 105785658228184424395685918) (lf 134704670638160) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375445)) (node (node (lf 972878685320413320) (lf 1035937872303685684) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098313) (lf 828753600833699860) (lf 8121098313) (lf 8121098313)) (lf 131948911853579)) (node (node (lf 8338730055520019054755) (lf 8265042165009354391606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 1130496975025029142) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 828759099465662500) (lf 8523800663) (lf 8523800663)) (lf 7896107269240841109532))) (node (node (node (lf 11074084997) (lf 1008922871206674472) (lf 11074084997) (lf 11074084997)) (node (lf 3691405347) (lf 1144046255204073530) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987498056) (lf 1130507971886301232) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326241)) (node (node (lf 1220629) (lf 9150566939844758159404) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 1117002666804592712) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 891813890416492552) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 18143888236557) (lf 1035945568885194804) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852103) (lf 1130500272620437512) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 8781370837496880168982) (lf 69826438324303) (lf 69826438324303)) (lf 136347495383051)) (node (node (lf 10847144904496058220550) (lf 9371981917422762115126) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843434569) (lf 1130496975293464602) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716307161176) (lf 8781442906086034505770) (lf 206716307161176) (lf 206716307161176)) (lf 1035913683316555804))) (node (node (node (lf 9740205152083120300038) (lf 1080989262411497512) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 134703463465030) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 10256777044239291965446) (lf 1116992771199516724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 9150611997831264501844) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7231790286609372577804) (lf 7449927751) (lf 7449927751)) (lf 3162479)) (node (node (lf 990879889489084556) (lf 1035953265466703924) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502125765) (lf 1103473177566429196) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175186096) (lf 855766397941694486) (lf 16175186096) (lf 16175186096)) (lf 774704901304713244)) (node (node (lf 1400875) (lf 918844280247222330) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1130507970812559392) (lf 14295916739) (lf 14295916739)) (node (lf 140204511772910) (lf 8781505959779352690736) (lf 140204511772910) (lf 140204511772910)) (lf 1144008871808172072))) (node (node (node (lf 112161729912964) (lf 1116987273641361452) (lf 112161729912964) (lf 112161729912964)) (node (lf 532539) (lf 9372026958916594040896) (lf 532539) (lf 532539)) (node (lf 15101305037) (lf 134703328395332) (lf 15101305037) (lf 15101305037)) (lf 3211591)) (node (node (lf 14564139159) (lf 954868679756480564) (lf 14564139159) (lf 14564139159)) (node (lf 125908377215173) (lf 1035947768177016922) (lf 125908377215173) (lf 125908377215173)) (node (lf 7584145509) (lf 7969786150348663422988) (lf 7584145509) (lf 7584145509)) (lf 3506553)) (node (node (lf 10625756950164884652048) (lf 918834384642457654) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 1130494775867523092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 747685504442744864) (lf 2056419) (lf 2056419)) (lf 1144000075715215388)) (node (node (lf 97318390243469) (lf 116555346772026) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 134701180911652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 107764488208452) (lf 3227913) (lf 3227913)) (lf 105557411708968))))) (node (node (node (node (node (lf 286725) (lf 119852807700520) (lf 286725) (lf 286725)) (node (lf 1450155) (lf 117654858416186) (lf 1450155) (lf 1450155)) (node (lf 52232775720983) (lf 1130500274633703462) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 118759604551760) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 900814488306401324) (lf 647199) (lf 647199)) (node (lf 532525) (lf 8265096218100487585864) (lf 532525) (lf 532525)) (node (lf 53332690034775) (lf 1130514570432561222) (lf 53332690034775) (lf 53332690034775)) (lf 3162443)) (node (node (lf 14563844233) (lf 1035933474257109044) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182341) (lf 9372026973210245202010) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145481) (lf 972878683977744396) (lf 7584145481) (lf 7584145481)) (lf 3359103)) (node (node (lf 15101075617) (lf 100062672142390) (lf 15101075617) (lf 15101075617)) (node (lf 119860459299010) (lf 1130507970007253012) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 972878685319921696) (lf 1728691) (lf 1728691)) (lf 963856087936090140))) (node (node (node (lf 106663500726404) (lf 1144019866924613672) (lf 106663500726404) (lf 106663500726404)) (node (lf 11216124835161333661712) (lf 1035953265466703930) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348821) (lf 138001058709546) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 972886377069412422) (lf 3293463) (lf 3293463))) (node (node (lf 5570224147) (lf 8855337969871575646252) (lf 5570224147) (lf 5570224147)) (node (lf 17114341567) (lf 9150593976835685220424) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 138003205570648) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 85232590831888008332066826) (lf 1008918473160097844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023044291) (lf 1130480481410842632) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 891794095449096212) (lf 61030076604459) (lf 61030076604459)) (lf 117653515960331)) (node (node (lf 55528894341157) (lf 9371864823832450269238) (lf 55528894341157) (lf 55528894341157)) (node (lf 120960037978252) (lf 1130507970141470742) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114800375) (lf 882806693175001126) (lf 17114800375) (lf 17114800375)) (lf 9371846795140289593372))) (node (node (node (lf 11074183301) (lf 1008923970718318632) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 8265042170506912530496) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 1103492971191943216) (lf 123709622509769) (lf 123709622509769)) (lf 3162411)) (node (node (lf 14295408787) (lf 1035922479409578028) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 1946329101) (lf 1008926169741606964) (lf 1946329101) (lf 1946329101)) (node (lf 4899528713) (lf 137997836746760) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735783) (lf 7231916392896497319958) (lf 140203907735783) (lf 140203907735783)) (lf 1035945568885194763)) (node (node (lf 126456052375714) (lf 918839882200645690) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750363153) (lf 1130512368456482842) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905573990584) (lf 7969903260431649685546) (lf 136905573990584) (lf 136905573990584)) (lf 9372026939125384740892))) (node (node (node (lf 352267) (lf 131948912394280) (lf 352267) (lf 352267)) (node (lf 9076653869361651826838) (lf 9371927879724791709760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 16845832286) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244351)) (node (node (lf 118209782145171) (lf 117653516009524) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021381) (lf 8412724221582542372950) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 666609716973174796) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 4228128799) (lf 1080990361923141684) (lf 4228128799) (lf 4228128799)) (node (lf 972888033719779464) (lf 1130507969470382092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 891795194960723990) (lf 811091) (lf 811091)) (lf 85765799706652)) (node (node (lf 10994736881380184383498) (lf 1026930672914726970) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14698569923) (lf 1130534359092019232) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 972874282441506864) (lf 3195139) (lf 3195139)) (lf 116553870114856)))) (node (node (node (node (lf 286731) (lf 7114014760) (lf 286731) (lf 286731)) (node (lf 1400999) (lf 1008926169741606970) (lf 1400999) (lf 1400999)) (node (lf 65426780905495) (lf 1103489671985922086) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 7969885257028256448574) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 981879282807029804) (lf 3288473613) (lf 3288473613)) (node (lf 368669) (lf 9150539933640156676168) (lf 368669) (lf 368669)) (node (lf 52232909938767) (lf 138001997611078) (lf 52232909938767) (lf 52232909938767)) (lf 3457357)) (node (node (lf 14564139169) (lf 1144019866924613684) (lf 14564139169) (lf 14564139169)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912811049) (lf 1071933684510752780) (lf 6912811049) (lf 6912811049)) (lf 3506559)) (node (node (lf 2886000675) (lf 7896071254737473241142) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 137998642167828) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 909815091028377632) (lf 2007253) (lf 2007253)) (lf 85769020981276))) (node (node (node (lf 2483101701) (lf 1026930672914726952) (lf 2483101701) (lf 2483101701)) (node (lf 16174817457) (lf 1080990361923141690) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1130514568553513002) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 1071967769371213898) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 9150503889449974857772) (lf 14161191059) (lf 14161191059)) (node (lf 4362592289) (lf 8855464086054305038408) (lf 4362592289) (lf 4362592289)) (node (lf 15101296856) (lf 5460866824533992112136) (lf 15101296856) (lf 15101296856)) (lf 3211609)) (node (node (lf 10470252690) (lf 1008922871206674484) (lf 10470252690) (lf 10470252690)) (node (lf 126458200129735) (lf 1130491476527284232) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129856929895) (lf 5903651740395191353366) (lf 62129856929895) (lf 62129856929895)) (lf 105557411708939)) (node (node (lf 125355869642914) (lf 9150548930943806783542) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 1103500666028621846) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 972878685722574886) (lf 17114783975) (lf 17114783975)) (lf 9150539909450900865052))) (node (node (node (lf 188423) (lf 119853881704488) (lf 188423) (lf 188423)) (node (lf 93696104730988573316399126) (lf 8855337980866691924032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 1103500667773452336) (lf 16711885015) (lf 16711885015)) (lf 3178801)) (node (node (lf 954848892909928580) (lf 1116987273641803820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 8412679184486756958292) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 5903624713299868942348) (lf 125909316706469) (lf 125909316706469)) (lf 3490145)) (node (node (lf 86322065875085) (lf 1144034160575987764) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286981) (lf 1103463281961631756) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 8781442895090918227990) (lf 1974385) (lf 1974385)) (lf 85765396955164)) (node (node (lf 26940786663433) (lf 1008911876090232890) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461164236816) (lf 137999044821018) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007261) (lf 855785096081817648) (lf 2007261) (lf 2007261)) (lf 963864884028997672))) (node (node (node (lf 80999653353768227677749252) (lf 94561892728876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711688377) (lf 8855473088855513284672) (lf 16711688377) (lf 16711688377)) (node (lf 1126020867820241098) (lf 1130512370872401982) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3547567)) (node (node (lf 12416376981) (lf 126450682773556) (lf 12416376981) (lf 12416376981)) (node (lf 112713432342723) (lf 9150611998930776129622) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295)) (lf 3473779)) (node (node (lf 6375596059) (lf 136347495776308) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 137998105296908) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 1071939182068891670) (lf 2007267) (lf 2007267)) (lf 963856087936040988)) (node (node (lf 26941055131685) (lf 1117002666804314170) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 1103478676735262756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 1071953475720167472) (lf 3285391) (lf 3285391)) (lf 125351036878888)))) (node (node (node (node (lf 548899) (lf 900825483422728232) (lf 548899) (lf 548899)) (node (lf 1958055) (lf 1117012562409111610) (lf 1958055) (lf 1958055)) (node (lf 119311441649815) (lf 134701315129382) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 7969903271426765963326) (lf 3326223) (lf 3326223))) (node (node (lf 5435957257) (lf 1080958476085575724) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 9150548940839411433544) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 1130522267282505802) (lf 69825364418639) (lf 69825364418639)) (lf 3260753)) (node (node (lf 972878685320429716) (lf 981894675969933364) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 56630687899719) (lf 9150666049822886068324) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121000009) (lf 675621313334919188) (lf 8121000009) (lf 8121000009)) (lf 94560953106439)) (node (node (lf 15235063971) (lf 864791191127326774) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920055308) (lf 1103472078725873686) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147479) (lf 972865486751203360) (lf 8121147479) (lf 8121147479)) (lf 7379562406379015110684))) (node (node (node (lf 4630683653) (lf 954875276826345512) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 136347495776314) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130534359763107882) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 1071975465952673872) (lf 3211553) (lf 3211553))) (node (node (lf 12013756563) (lf 9150548925446248644652) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389089) (lf 9150620998433449492552) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709823844512) (lf 828753600028393480) (lf 123709823844512) (lf 123709823844512)) (lf 3359067)) (node (node (lf 14631002258) (lf 1117009263874179124) (lf 14631002258) (lf 14631002258)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 7010483406417541988374) (lf 69826572574799) (lf 69826572574799)) (lf 119852807700491)) (node (node (lf 30239321546787) (lf 8855446061760190873654) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 8781505954281794551846) (lf 16577781943) (lf 16577781943)) (lf 8855419025868775440412))) (node (node (node (lf 9740061023700435124228) (lf 1035951066443415592) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101717107859607) (lf 8486457142587358347328) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 1130534360165761072) (lf 14564368585) (lf 14564368585)) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 900819985864507444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 134155788124324) (lf 6493920523659648335884) (lf 134155788124324) (lf 134155788124324)) (lf 3391851)) (node (node (lf 121506572181645) (lf 1080987063388209204) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852041) (lf 1130491476795719692) (lf 48933703852041) (lf 48933703852041)) (node (lf 7583965233) (lf 972878684648833046) (lf 7583965233) (lf 7583965233)) (lf 1035913683047612444)) (node (node (lf 3288670245) (lf 1080969471201902650) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 1130496975696117792) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 1071957878195994672) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 94565113888808))) (node (node (node (lf 112711552966797) (lf 1026915279751774252) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959775259) (lf 1116998268758081600) (lf 3959775259) (lf 3959775259)) (node (lf 14832853197) (lf 138001460740158) (lf 14832853197) (lf 14832853197)) (lf 3260741)) (node (node (lf 14563942551) (lf 139646432919604) (lf 14563942551) (lf 14563942551)) (node (lf 125908377182403) (lf 9372062999808240975958) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 7305703363693911605260) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408249)) (node (node (lf 1318945) (lf 1144050653250650164) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 1130491477332590612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 909811792493494298) (lf 2023651) (lf 2023651)) (lf 85769020932124)) (node (node (lf 26941055082509) (lf 1117004865827602490) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1130507971080994852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 1071961177267748926) (lf 3547567) (lf 3547567)) (lf 136347495333928)))) (node (node (node (node (lf 1597573) (lf 1035933474257109032) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 123152416636986) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 137999850127398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162391) (lf 8781623061066245931070) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 7822320301741961707564) (lf 1204243) (lf 1204243)) (node (lf 11732696719620923932702) (lf 8486484168583169130568) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105785658223678075989245982) (lf 16845094992) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)) (node (node (lf 1269787) (lf 109958276907060) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 9372063008604333998182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098281) (lf 765693305882492948) (lf 8121098281) (lf 8121098281)) (lf 3892740107)) (node (node (lf 1351717) (lf 8412616117599299239990) (lf 1351717) (lf 1351717)) (node (lf 120960038027460) (lf 1103478675795738646) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 101166076264484) (lf 8523800631) (lf 8523800631)) (lf 8043681221830785957916))) (node (node (node (lf 13221568645) (lf 1026937269984591912) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 1144050653250650170) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481672) (lf 1103489672657010736) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162407)) (node (node (lf 46732801187861) (lf 9150593961442522431532) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115624272032) (lf 1144024264971468872) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181459491) (lf 101164197216264) (lf 7181459491) (lf 7181459491)) (lf 3490139)) (node (node (lf 15944730714125) (lf 117654858416180) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416071) (lf 138001058430984) (lf 5436416071) (lf 5436416071)) (node (lf 69826438291535) (lf 828753600967917590) (lf 69826438291535) (lf 69826438291535)) (lf 105560230330375)) (node (node (lf 10847144912192706764806) (lf 1144014369366818870) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750395977) (lf 1130500273828397082) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905708437720) (lf 855777393057972266) (lf 136905708437720) (lf 136905708437720)) (lf 8855473069064303984668))) (node (node (node (lf 13490004101) (lf 1117018059967332392) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 8265105220901695832128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 138002266783818) (lf 16711885001) (lf 16711885001)) (lf 3424567)) (node (node (lf 84023517546408279781031942) (lf 105557411708980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 8855473099850629562452) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 7305577262904345001996) (lf 7449927719) (lf 7449927719)) (lf 3260783)) (node (node (lf 990878240020267148) (lf 125351439925300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 110514274869385) (lf 1130494775330652172) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186096) (lf 7969849206241004863510) (lf 16175186096) (lf 16175186096)) (lf 774704901707366428)) (node (node (lf 58827831877675) (lf 954873077803057210) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 1130514567882424352) (lf 14295916691) (lf 14295916691)) (node (lf 1148555360443678910) (lf 891809488611885104) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 3892740136))) (node (node (node (lf 918828892453707908) (lf 1144008871808237612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 483381) (lf 9372062987713613070400) (lf 483381) (lf 483381)) (node (lf 15101304989) (lf 138001863278660) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 10805747849) (lf 963875879145439284) (lf 10805747849) (lf 10805747849)) (node (lf 117111478853765) (lf 8855473103149164445786) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121016421) (lf 8781442889593360089100) (lf 8121016421) (lf 8121016421)) (lf 3539321)) (node (node (lf 10625756967207516225552) (lf 963870381587251254) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410282221763) (lf 1130496974890811412) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 7305703374689027883040) (lf 2056403) (lf 2056403)) (lf 864776894657544220)) (node (node (lf 96768634470564) (lf 1080980466318344250) (lf 96768634470564) (lf 96768634470564)) (node (lf 9003002017000365523092) (lf 1103500666968145956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 108863999836230) (lf 3260681) (lf 3260681)) (lf 109955995090984))))) (node (node (node (node (node (lf 548869) (lf 123151745237032) (lf 548869) (lf 548869)) (node (lf 1450151) (lf 1080981565829988410) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 134702523793446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 12348801104) (lf 3244301) (lf 3244301))) (node (node (lf 9961593097067841011718) (lf 918828887084318764) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 532509) (lf 8412670170690432434248) (lf 532509) (lf 532509)) (node (lf 69825498701915) (lf 134703462613062) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 14564139157) (lf 105560230330420) (lf 14564139157) (lf 14564139157)) (node (lf 8412670172896167502018) (lf 8486529217773582450784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584145449) (lf 855760900383555596) (lf 7584145449) (lf 7584145449)) (lf 3383707)) (node (node (lf 1335331) (lf 1116992771199549494) (lf 1335331) (lf 1335331)) (node (lf 14631395522) (lf 1103489670777962516) (lf 14631395522) (lf 14631395522)) (node (lf 9224480056518695862450) (lf 7305766425083811184672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981870486714007580))) (node (node (node (lf 1089541) (lf 918844280247222312) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333628944) (lf 1080989262411497530) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 48934106603593) (lf 1130507971483648042) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 1071965570347958342) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 9150485875051465343020) (lf 10134659219) (lf 10134659219)) (node (lf 139650863194294) (lf 9371954905720602493000) (lf 139650863194294) (lf 139650863194294)) (node (lf 53332287299617) (lf 1103512765085892696) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)) (node (node (lf 85232590957989897477251082) (lf 112157300195380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117661167575234) (lf 1130484879457419272) (lf 117661167575234) (lf 117661167575234)) (node (lf 1630363545429098570) (lf 909808493958610964) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 119852807651339)) (node (node (lf 125905692565667) (lf 8265096208204882935862) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1130512368188047382) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 891813892429758502) (lf 16712130791) (lf 16712130791)) (lf 7896161312436369653788))) (node (node (node (lf 13221666949) (lf 1080981565829988392) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 8412616123096857378880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930391) (lf 1130514568956166192) (lf 136904298930391) (lf 136904298930391)) (lf 3195179)) (node (node (lf 14295474325) (lf 8855473077860397006892) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 9150666036628746534988) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 972852292208951304) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 88521223397525) (lf 119853881704500) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933703852101) (lf 1130522262853320712) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 7305703369191469744150) (lf 16175194343) (lf 16175194343)) (lf 1117015860944044043)) (node (node (lf 26940786663461) (lf 954868679756480570) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 1130514567479771162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089211) (lf 972870983906623530) (lf 2089211) (lf 2089211)) (lf 94561490010152))) (node (node (node (lf 614411) (lf 139646433312808) (lf 614411) (lf 614411)) (node (lf 9076653868811560468630) (lf 9150593972437638709312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 134706147819630) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277119)) (node (node (lf 117659959222418) (lf 119852807700532) (lf 117659959222418) (lf 117659959222418)) (node (lf 97926090784102505085681668) (lf 1008923971389489238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 6375612447) (lf 1117019159478976564) (lf 6375612447) (lf 6375612447)) (node (lf 110514207752328) (lf 1130514566540247052) (lf 110514207752328) (lf 110514207752328)) (node (lf 1666396739890462770) (lf 7969885235038023893014) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864776894657495068)) (node (node (lf 10994736881380117200906) (lf 1035937872303685690) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 1103473179177041956) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 1071953475720052784) (lf 3219847) (lf 3219847)) (lf 117653515960360)))) (node (node (node (node (lf 548875) (lf 131948912001064) (lf 548875) (lf 548875)) (node (lf 1564843) (lf 1035947767908483130) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 891817186132803646) (lf 3244303) (lf 3244303))) (node (node (lf 5435957261) (lf 1008900880973905964) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 8043744296414825070664) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130534361642156102) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 14564139145) (lf 918844280247222324) (lf 14564139145) (lf 14564139145)) (node (lf 8412670172895966150788) (lf 9372063005305799114848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098341) (lf 5903633724897170210836) (lf 8121098341) (lf 8121098341)) (lf 3539327)) (node (node (lf 11208532131) (lf 8043645207327418089526) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1130534358286712852) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7969903254934091546656) (lf 2023543) (lf 2023543)) (lf 1080949679992553500))) (node (node (node (lf 4630585349) (lf 1035937872303685672) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607917) (lf 1117019159478976570) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 138000118448170) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 972888576495386698) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 8265096202707324796972) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 9150611991234194735176) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709823844512) (lf 630578719991365640) (lf 123709823844512) (lf 123709823844512)) (lf 3227993)) (node (node (lf 119857237680274) (lf 1035944469373550644) (lf 119857237680274) (lf 119857237680274)) (node (lf 126458200121538) (lf 1103472077786349576) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826572574827) (lf 7010456384819777716246) (lf 69826572574827) (lf 69826572574827)) (lf 109955995090955)) (node (node (lf 125355399856260) (lf 9371909859828724056118) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1130522263792844822) (lf 5302214727) (lf 5302214727)) (node (lf 17114783959) (lf 101166210596902) (lf 17114783959) (lf 17114783959)) (lf 8265105201110486532124))) (node (node (node (lf 319495) (lf 1080983764853276712) (lf 319495) (lf 319495)) (node (lf 101717107957927) (lf 9150485886046581620800) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 1130522265537675312) (lf 123709622493385) (lf 123709622493385)) (lf 3211569)) (node (node (lf 1237015) (lf 1144008871808679980) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8855401042256591503444) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370116) (lf 6051198665889813790732) (lf 134155788370116) (lf 134155788370116)) (lf 3514795)) (node (node (lf 88521223348365) (lf 1026943867054456884) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211025) (lf 891813891356016662) (lf 7584211025) (lf 7584211025)) (lf 85765799608348)) (node (node (lf 3288670247) (lf 1026926274868150330) (lf 3288670247) (lf 3288670247)) (node (lf 1728595) (lf 1130534358689366042) (lf 1728595) (lf 1728595)) (node (lf 16779215068) (lf 891813893100847152) (lf 16779215068) (lf 16779215068)) (lf 981879282806915112))) (node (node (node (lf 81000833945388945089052676) (lf 864785690750517292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 9150620994035402981440) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126020867820241050) (lf 1130514569895690302) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178821)) (node (node (lf 14563860629) (lf 7114014772) (lf 14563860629) (lf 14563860629)) (node (lf 117111478853827) (lf 9371981935014948159574) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846534) (lf 6494019602851450667020) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506547)) (node (node (lf 4228112407) (lf 139646433312820) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 1130534357749841932) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 8781623039076013375510) (lf 2007251) (lf 2007251)) (lf 981870486713958428)) (node (node (lf 3288703019) (lf 1144024264971190330) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522516036) (lf 1130500274499485732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)) (lf 126450682724392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958079) (lf 1144034160575987770) (lf 1958079) (lf 1958079)) (node (lf 1108004270019068102) (lf 137999850012710) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178773) (lf 972881979022901310) (lf 3178773) (lf 3178773))) (node (node (lf 3288604689) (lf 1116987273641410604) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 9371909869724328706120) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 138002266046538) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293521)) (node (node (lf 972878684649324680) (lf 1008916274136809524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 56630687883331) (lf 1080990361923174502) (lf 56630687883331) (lf 56630687883331)) (node (lf 8120999977) (lf 8781325800401094754324) (lf 8120999977) (lf 8120999977)) (lf 94560953106443)) (node (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 1130493676490096662) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 8781623044573571514400) (lf 8121147447) (lf 8121147447)) (lf 8486367050803601473564))) (node (node (node (lf 9463472261) (lf 1026932871938015272) (lf 9463472261) (lf 9463472261)) (node (lf 3557187619) (lf 139646433312826) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 134702523875376) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 130849266450512) (lf 3244321) (lf 3244321))) (node (node (lf 14161240211) (lf 8486484153190006341676) (lf 14161240211) (lf 14161240211)) (node (lf 106115288670369) (lf 9371981927318366765128) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 828759097586614280) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 1286173) (lf 981902372551442484) (lf 1286173) (lf 1286173)) (node (lf 4899528773) (lf 1130496974085505032) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324327) (lf 7231844335302459260950) (lf 69826438324327) (lf 69826438324327)) (lf 126450682773515)) (node (node (lf 56628540153895) (lf 9371954895824997842998) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 891803991993270310) (lf 16577650871) (lf 16577650871)) (lf 9150593952646429409308))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802102669479) (lf 954868681233039424) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 138001461477438) (lf 16711885013) (lf 16711885013)) (lf 3326257)) (node (node (lf 10256777031044682629126) (lf 1035927976698888244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 720662262378037388) (lf 1117015860944044084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5436416009) (lf 1103472078054785036) (lf 5436416009) (lf 5436416009)) (node (lf 1974510) (lf 7231979443291280621590) (lf 1974510) (lf 1974510)) (lf 1080949679992406044)) (node (node (lf 2751766537) (lf 1116998268757737530) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 1103478676466827296) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563509310) (lf 855780691592855600) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1080958476085461032))) (node (node (node (lf 94568470126724) (lf 94565113954348) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576050203) (lf 1144019866924957760) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853149) (lf 1130534361105285182) (lf 14832853149) (lf 14832853149)) (lf 3342661)) (node (node (lf 12416376969) (lf 900825483422728244) (lf 12416376969) (lf 12416376969)) (node (lf 117111747322053) (lf 1008926170412744794) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 7453277316283856453644) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633)) (node (node (lf 53330676293661) (lf 864791188308705334) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 1103472078591655956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 972862187813601306) (lf 2023635) (lf 2023635)) (lf 1080949679992504348)) (node (node (lf 97318390292645) (lf 1008922871206674490) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 1103490771363348516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 891820490707484740) (lf 3178761) (lf 3178761)) (lf 864791188308672552)))) (node (node (node (node (lf 1335443) (lf 105560230330408) (lf 1335443) (lf 1335443)) (node (lf 62126769446953) (lf 1080987063388209210) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108004270018969750) (lf 1130534359494672422) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211543) (lf 972885277557784644) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 8265042159511796252716) (lf 1543675923) (lf 1543675923)) (node (lf 11732696719620923899934) (lf 9150566955237920948296) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1843297) (lf 134706147213392) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 50031738724379) (lf 1080973869248479284) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 1117024657037197418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7583899689) (lf 792714903646765076) (lf 7583899689) (lf 7583899689)) (lf 105557411659787)) (node (node (lf 29140078370853) (lf 9150485880549023481910) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713499443340) (lf 1130500273559961622) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679)) (lf 8265042150715703230492))) (node (node (node (lf 10000375941) (lf 1035944469373550632) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 7527172407557188288576) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 1130511270421233712) (lf 119311441764553) (lf 119311441764553)) (lf 3227943)) (node (node (lf 10182836931262867980292) (lf 8486529189186280128556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115624206496) (lf 9150666034429723279432) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504023779) (lf 882780299124572168) (lf 15504023779) (lf 15504023779)) (lf 3162463)) (node (node (lf 18143888187405) (lf 1080981565829988404) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666995278) (lf 7305676347593705472022) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1080969471201902599)) (node (node (lf 10847144912192639614982) (lf 9372026953419035902006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843418185) (lf 138001058578458) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708437688) (lf 7969849217236121141290) (lf 136905708437688) (lf 136905708437688)) (lf 9371981903129110954012))) (node (node (node (lf 13422895236) (lf 1080990361923141672) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9150593986187843240136) (lf 16443179088) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3522871)) (node (node (lf 12282159251) (lf 109955995090996) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (node (lf 6912794663) (lf 7453151215494289850380) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 990879889489035404) (lf 1080989262411497524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 119310502125705) (lf 1130496974353940492) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974448) (lf 855766398881218582) (lf 1974448) (lf 1974448)) (lf 7084324429206577840156)) (node (node (lf 58827831861283) (lf 963880277192015930) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698602707) (lf 137999447359520) (lf 14698602707) (lf 14698602707)) (node (lf 140204511772862) (lf 8781541988576371720240) (lf 140204511772862) (lf 140204511772862)) (lf 105557411659816))) (node (node (node (lf 253969) (lf 7379517379178834346028) (lf 253969) (lf 253969)) (node (lf 483373) (lf 8265060189303468556360) (lf 483373) (lf 483373)) (node (lf 14832804045) (lf 1103500669115629636) (lf 14832804045) (lf 14832804045)) (lf 3260743)) (node (node (lf 12416458901) (lf 981890277923356724) (lf 12416458901) (lf 12416458901)) (node (lf 125907571875973) (lf 9371981937213971415130) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040457) (lf 882806691430170636) (lf 6913040457) (lf 6913040457)) (lf 3187075)) (node (node (lf 12953329821) (lf 981884780365168694) (lf 12953329821) (lf 12953329821)) (node (lf 119860459299010) (lf 1103478675661520916) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056371) (lf 792721500716531744) (lf 2056371) (lf 2056371)) (lf 900805692213379100)) (node (node (lf 96768634470540) (lf 1117009263874179130) (lf 96768634470540) (lf 96768634470540)) (node (lf 9003002018649834291348) (lf 1130534359360454692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449)) (lf 112155286781992))))))
set_option maxRecDepth 524288 in
private def p24415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c317474b8b8e0774409853710151c562e387d50fb614dc3e941b18362082462a45ed91522f921ddc5ed0c4603520d8c3bb0362086410781fc8bb3013c2e380871176183c15485eb054e18fc12181b88777084c3e783bb026e3a6c5e78ead036207e461a8c690e2a2f9415a8e8d176604340b485d9116632a238acead036207ec62a8715169607e461a8c1f009e1f3c03281eb0b8e232474382a705521d2a43ac8750c791c561dd81371d361c545e747cf877604dc74d8bcf1d5a06c40fd8c550426307c0e68b4b0e2b31a4084810317ca04e45c743bb9d5a06c40fd8c551d2a2d2c3e783bb039a3a0c60f43bb9d5a0eec5f28eb3179e1f3c1218e951696012c0d881f9186a3ac42f1861d0c7a3a2c60f825b17661c5475ac16901a93ac63e78ead036207ec62a8e951696024c02583bb17ca15fc2b985f700aa3ac40158b8f01fe084c1314eb382923a6a3e7c3bb17ca171c3e782a69d63012c074805500562e3a74ac3bb17ca042463443bb9d5a06c40fd8c551192025c1098c1f009e0eec5a58e95048631a4129810f176632a438a80d50c3a178c319817b094632aa74ac213183e013c75681b103f6315404b88c903f230d403285c7054e0aa40bc86330bc6182c04388a319550eee75681b103f230d41098c1f03f6315403285c71d0e0a9c15483ba9d0f3ab40d881fb18aa07340fc8c35031a090c74a8e869d5f1bfc31e4ead83623aae1048ea69d531c043154ea7841e07fa33cc6ff0cf13a961d4805102da021c305860f0bc617ac347867d078e121418c4ea3810e18ac750c7010c1906c60d88c689d3f178c74ec63302f522b60bc8087115a18ca74dc5c902613a662e382a71d2f08241604e7f8bc617dc02a41b18362083c61a80650b96171c1098209183e31540f681f117fe2dbc0208077026e39fc15382a9056a2f941dd8b4b0356040c00f8e8502b10eee0e680971192013c0bc86330c6e18e42f185eb0bda182c2fd8653010e016c11383bb194139fe1078c350362082462a81ed17fe07c45b7804100ee084c60f818d0486094c73f8bb29d2b013c0dc863d0bc617dc04988c91d2a000c02a4e7f808206ac00f8e85179e05a40518e7f1d2a040c5a54e95809e073406a81b91d27188c36f86409cff2f3c0518169009e172c5c7815902122d2c01581cd0126233606a80551157187443ac6ff0bed186631a84cf8e0218620d8c1b1099e084c1048c1f18aa071c0d68bfe8f9f0ad463445d98bb21c5604e80a31199176602685c7054e090c10980dd183e18940c681b903bf17bc32141b183621f543e4820f186a077c2678875096e1c5438b85c90f9e171c3ed8e7f0afe15cc14788ab054e090c1098209183e098c62a81b90c7e17ac30785d9010e025c0498be51d0304245a545d991460dc42ec85270dab1c2438186d4915731a415487150e2e39fc1598c550e9722ac65041b18f9217243e785cb1d1e2f3c08f81b10e960564740820901da0b02748c643010e17bc3094e818b8e3a041534e8f8b9223120d8ce8d18d106b60d6801b03613a362e38253056a0a9a464c5c902c2058c4644e8b831a06e273fce7f19553a1e7408bb29cff17240b8816d11932ecc5e788c5815e04d245dc2211173021c32688ad8dfe182a455c5c90136088432685e30c16021c1d383a90f9922a604c8ca0914b00fc03b48a38b920ed41d887cd991e398464c44cf899e15ec2b982130412307c62a81cf0fb2156427887d70a061f4a3e5c4490835133e73f84cf0ae615ac13585be899f1f342bd856b099e22b445d87cb0aae22923e5c56b0af6133c2b98503114613bc1ad87ca914b172445288cb11720be41788e871155228e2e488a3118a22dc17c82f11d0e22a245dc51b0a42155c3eb48ad8af615ac2678573115a229c3ec850d11923a0c27848ad8b9222b23e6c5730ad632a43e688bb0b7a229c1a98ca09d13007401181aa919b3a145e748bb8b9215ec2b9856b099e16f4456c2f905e2233445d88ad1d0f0e141b78c988f9b3a043e64e858b9204d23e6ce83195215f42bd8573176613c420d87cd1167101465547cd9166142c3e64e8384a231a2740c25318d139fe2e382a704da31a273ec58d05ee11fc1fb45f58bea197a0ccc1970332161a73dc58908a616f22f9c6a30b7617cc37d489181c6098a2cfc5910bad0c562cf8315081d21d6448827d10e939e62c885ba9cef16742eb4e758e0e196a739c4a90d3a1c0c3644e718b1a0f5c2218481018e0fe2737c3d307e139b622686f68dd71bac2b3469f8df21a7a35ac7070d691bde2c485bc8d4f1c1c35346cb8dee1be43654e6b8b16133a3e5c51b0a3a1f2a734c4271ccf0f441f74e65803200841844e6385a60dfa730c2d3070d3316516850b101d330e6618cc7067a3312661c3530682330a72fc2230c7a1bfc32646638dfe198a72ec41b0b0e139c1974e5b8b8e173a72cc67f1caf1b7c3114195832606542c34e558aea160420d45c38b4e170a729c02101991afe37f86be8b8b16242e24e518b8e28da727c6ff0d1d107e2b9841b1409106620f8577083139365a084631691392e2be856f1c93120c2e74e4788f6173a722c36f08d1390e2ea86f31c831c1c3824ad58b0215dc27a821509dd2b3e5678ad508522ba2567c42d08662b3a71fc5970b7538f61ed83dd004938ee24283d508c938e61df83c31589) (q (ReplayFast.packedGroup 6 0x111c0da8c5705673a645df82091d0a3acc00f80191d4e06aa0dac4471e6609ec79287cb056a0acc1078213042e094c0d881b50faa3a3c742801f003202740d581eb0a6a2c5c5ec453584a6013c0d88c4f1d423bf40e68b371652058c29a4ea19d9a3b1c6118ec51676078c0488ea0989f094c027810f039e2e7c7668ec71846313c0f186490de2188406b840518a11f560d885cb176a2ef45dd8097039a2cac3ea803b0a6a040c0f581f102b201dc5a947cb9e6617242b9857d1e5a033c63a827d128e123c243893d0f96254a4aec5c9026a04c42e5801f003202a44ae81aa9e6b05fc0984ae78946101420d84af15cd25760fd815e84a7094c602444784f6111c387c27d120d197e38186b6888f09f4799895d12da167411c8f25088e091c0e781cb17e62fd41598bee888f17244a3859d0b96197c336870f0bae0a0424784870eea24f44a98183088e12ba4aecf2504fa15ac2bd851709a22572799c5c71e6309f44b74f2f8c26021a796cbc11d1e2e92795cba31d1e2efa794c7030d393c9e22484ae9e4b203413e87f0932b0aa44ca8f251ca1233e2a98a329137171c44988cf052a226a53bc99513a526f65dc8bc10afe15cc5c88267048a26144cac5c7132a0a4414c8a76932b171c4de829513293c9614b89849e47166c24585d69e433bfc6374f1f83d23c7600f8e849e37061c0f44f13815204d2382c5c90e0922962e4802900562d945c2870581520534099459f8e0e1c142cf408381062292726cbbb0a4a2f1a041c2130106073c60444939c9a2caa090c12109262f32780c3b507623c3a746c48f17612dd60e98be8918f02a474248a58f9209f43e340838432020c10b825290fb063c0d5413d827a21f45a7813916a521f609f813b16e504f65ba8bb5027a2d52041c217010514f62e3826d04d60a9a041c0830212086429e80830faa1724747864f036206cc107857b0ae6179c292887d0a5e14dc3ed8e6109f2156c46347db97ba058c5d447d5821203dc38a464f912609f443b40838106073c3ea40838a7a06c40d9804f041e17242bd85730b8e020c2f385250c9e1c54742801f003206ac78487da8e2b3bec5c881611725193e0d8820f0a7a020c2f385251d1e193c0b6816117c5193e0d985c90af615cc5958bc7039a398427c87148bcf2f540b0816317763a3c5cd40838a7a020c03f81b1041e3a3432788a5166e07342f3464f8366013c2e4857b0ae6171c292864f039a1f6e38a87db09ae13e42978e611cbd193e2e48b29168205a41c38b2b00423a1229ec1cf0c9d0eee1dd853c8e2f0354051809f16e514f602786110c82021c29e81be8c9f21f40d881b3009e17242bd85730e2a1f5438b84f90a5e14ec7308ef31e26193c04b81090a4a2f7229ac04f00ca3c04297853503c63a860438ea10c8d3c06032804f1d2a089429d864d03c62d6637f864490fb171c44c827d10f91d2e7808b5916bd17ae1db83b3075a3bfc64945e38b9230b47308c2a8bb3013c043860f0bd618fc30585e30c9a171c0c68ecf1d16176426b82430e960a9c43382a90a66089a78cc6f10c7d3c5e049808d16493c4e049864f0a4a2d02784c1c7039a2cc2780c1f503e22faa77cc6370bf71bc42fd48cb809e073477c42538362084c2e38f0d1e123c4c4658e8f04a63a345dc82a717a60aa40b080f701da2cd45bd804b027222b2465c2131e263c240d885c917323c040b1816917a62ee47428eb3041e00847538b5d0ab6305c600838703e2154c609852511953c4e0328f129e13025c7848bd29e03084c5cc8f01009a06c478685c7010e182c30785e30bd618cc310820f18023c5c5e982b5054e090c06a4f179e0201342e485c701aa035c12182a7055205f460e840b090a122c6088b031cc23c562928c129e27083c6004f11826e05e2787cc131cc23042786c3ad182d3c2e02680871d6e0372784c0931e0f042459a4f01813a028c7804f0588163072781c09b010d3c067428bb89dff17247308c889dfb025c0498b2c962f15ec2b9855909e22c5a327c20f012e024c5ea8109166d179e1078e8501522df474d8137009e171c15a8eb3054e2d7c121803100da180c30285e30bce18f432781bd044614b429988ce9df7058c0b48bb4962f154426e8b1696b307b45ac4ef98056015277bcc1309c6321277ac7010c093bce45c82229de317245dc8bc709c639845e24eef8a6614b45814eed808201da770cee11dc93bae38086469d633ac431f4ee9809e3b3a773c52f15fd397e6098b411d9e024c72f4ee5806e01da771c5c7146214bc5154ee18b9603c476fc0eb02b13a0e1d983b7190917c634180870be218522f7c63d0c86178c2f785f70d023a0a76ec5eb1db7183c0434ed9810e182c30785e30bd617dc33e8e839d06016276bc0870636183c76ac6f10cf93b4e027805118213b465f18e8d18c93b3e0c681ba9d9b0194765c20f18453b267598bd89d8f05840b18bbd1d1e2e7a762c5c907660edc761cc471cc2310a760ce6119193afe5e28e61178d3af602a800301a93a5674a80869d773adc0434ead9d5a021a75cc6f10c4129ce2e38a7b14e614dc5364eb78c423ac6378860e9d5b0eec3084e958c26089432ac5ef0ca93a1e0b4816d17613a0e003831a919314945d448b380c601945dd48a9808206aa452cbbb02d22e6a3e9c14f11491f3e37f861c8c5f) (ReplayFast.packedGroup 6 0x22a27aacbb318ee028c13b81289ea7001c02b4f518c221b7c3618c2717aa30cc61a85d1093212946174ea18ba23a8230ac615010d3d3e13b8525051a07927a6cbb108c62ea27a5ccab08c61f327a4cbb307662ea27a3c3a719411f362e487cc9e8b17246368c751cc2118c6374f438bc6118c61942b5916617242e38f43142e04a405182b49e872b9c13b8b9b18661744205849c9e830e241c14f3f87120f1a79ec04b01ad3cee0ce8e4d9c9a2f3a79cc52506f53cde25289229e6b17ec3494f338a4a079c0f28011051a048a1b9c27700260054094837303cd3cc60ec83451db3012c76c4f2b9cc2325a792c5d118653a0e7418c8f075e3262790c60b010d3c064598bbb031a3a4275fc5c907620ed475f4efb8762324a776c27714193b360e88e909d833b0464b4e5189c63942763c4e3182d0ab62e88277055a0a72762c52514213a4674881ba97e72ecc2e4857b0ae6079c515864709f21c04730860d17520ecc0434be997d2021a0fbcc2503ee2fca374c7030dd2159a5f7c5c90b8e2fbc1488297142d263e2e485c7131e299414c89ca9d7b012c0e4802d00a93ac62fd865097ff30d40fb8bfe9d57118c60e4ea18a4a325a5bdc02900562d743828b7a9d3317247804e8d855e089a728c3390635393e25283ca919b012c62786c50c8606e400880051199313e02585ff0c4a3af2451c3b9114530e675881bc97df17242e389b1052a25fa5f4c6110dbe199a5e5c3b1010d2d4e1d883ab076a3c8258bcc3b048a2e7a325c6c50c952b9e5738bce83ef06440fb4ae784ee30d2339c6f10ce529de0c881fe8d0719ac3414a578d8a18c2525c27d0efd289e02081f9140b06440d549fb8e0226f630680869247021c1e58e4f0c1523661058556918f308c13b8c3a83ef07dc0f4489b84fa289a449c04b011201b402b87d58bf6181a3c6c27703c11c3e491827d13dd1b2e1e983ee8c8b01940f0419d836a03fc0ce86cb00a61914134870e8e2b09ec525470f8e1e0a0c13d88ee8e1f1c3c4e946cb9d1e15fc2b98eb31d56099c330c20d040e07fa0cec19d01fe06d479280530cc21c5432282690d963c7c5f58e8f0afe15cc1338bf51136081c0f78bee8e2f3a14054815e8e2b03fc747819d0cc23c7c79281b50b9215fc2b981311d662fcc0bf86cb04ce2fd444d874b040e2fba365c20904a22fbc0e68be88cc303fc3308f1d035519862e480190269067607f81b500a60674330864504d21a7634e88ee833b3c940ce819f0c9f09fc477419d81fe0674759864f0d6f080c10282008d3b09ec4834661836a03fc029864504d209f414189d28c8b3a3c46381108a6b1c0c330413d9d7218da07fc13d16e603fc29a8b2a81ff3c9407f81d9177914d60818bbe81ff04f45b980ff020a03f40758bcb176a2e445e685cb0ae615f457340ff81fe2caa20fc6990cd6182207fc0ff027a2dcc0838bbe81ff2f2c1ac804b027a2dcc0da82431e4a075c0e88bbf176e2ee4022818f04aa06ac5c880ff03d607ec0fb8efb176a2d4c5dd88b3012200a402b85f70dfe187432280d50022078a09ec1b51e4a2efc134813d01e60424595841f137a07641038bbc883f0944104841e827b14d45de85cb017605645df81b504d21a7409e8467176e1adc10381b5177e09a47928bb9137a072407b8b2a8d6f14d4223469d8f3209ec3c645358b9602ec0ac85350eea196e13e878c8a6b2ed42e580bb036a2efc1348f250ad615f432d83f90a6a0abc5e08251039e2ee229ac535120d196e05d813d176a025c0da8bbf04d609a41218f2501f6043c5c887151656013438b802b03a6073430e8bb717721bfc0208251031e17dc3268bc10356015c15781eb044a146c53a4535817a295a233c1fb1dd9111e1048bbc883f2ee40e68bbc856b2ec42e88bb28497006401b815f026506d612582b5049606d42e382991e61092e1258bcd0b92284472881b5132a29dc2438a1d030a172c258424b8b9204c4747841f0b92284472885cb0496051c5d8848709622872125c41f1d1e2614728859d0b9615ac2be824b07f2111c3ea8a34888f17245088e5108823a34502424b9d1e107c0da899514ee0a3c79285cb13f6092c79588ef02fe09b415f815f146a111c2118433096a2872223cbaf021e2ca40e48b9703f60a24449424b93f623bc20f89851ca216740da899514ee08d41258f2b0cb609b43838a350de61b2c2dd441f930a39442ce85c9142206d44ca8a77051e15f406785350d3a09b451a84471d361f544fd83d30d9616ec37a87030d6e107c23347d59ca2172450885cb0ad615f41fc8e71084628142dd83d5091e1bd432f8466888f06d44ca8a77051e14d44c2869d088e0afc12282071771111e1368a350b9615ac2e4857d02fe06140868131143a0fe42238bca8d3b17245df8f35057914d60da899514ee172429a8a3504da3c4c5df4535836a2614728859d132a29dc34e86cb0a6a27ea365c4230b9610cc50e818509691a7605d85c9142216ec37a87030d3a14d473789fa8a6b031c477828b0f190ace36584aa836b06d415985351e591f2e0c084b48a6b033c2e48a111ca215f420f8c7485673c9410982090a6a0acc6048c39038e2fca29ac1b5130a3c941048217042615ec2b98253036e13c45154447886627ea20fc48f090e281420f8449143906d60da82b584fa23620dac27b0e1e))) (q (ReplayFast.packedGroup 6 0x3262728c04b1ca121962ad857b0ae6171c6088c4309f207342a988649d0f021c75b80d69ca3015c003831890d717241c3486590be219429b886a98f3081461748678c56191c4334c6b875a08543e64c0f86960f1a5ffc04b17fd087e0b58063043d2ffe26b8ecc94670a340f048cd80963d4a433c27702d6018c79947c58c161bfc2fb8c35041a307c75e8bfe8f7f0734156c2451199087e05182451e1504862e48c79043e04847308c8d10ce3d643df8c75055a3a1c0b08ed0855b32ac15683b700c6012c0c6820909c61f1474847bf9eb2018c0b58277195617247308c8d076e1efc6288f31193a171c2a9855b147614dc51947bf8b9239843df8cab191a0edc02580870c161bfc2fb860f0de219f41038cab191a0edc0258c1d09c63d4c18d486798f2087c65585c90242398464683b700c630cc1068c1d09c6303c1078c7502d6219a607c21f1866024c1028c5090cf083460e87bf0b92398464682051db21f160e68c508f7f17247308c8d067e3272090c21f1eb204822eccc1d195615ec2b98c8d09f20aae2718a2a824331e410f8cab192e0ecc1558c75041e30cc2928121055b084c60e412198f2087c655820f1866018c08e85c7041231440e688670bb2048440642ab98f2087c65583b300c6012c0b580870c1a1c04315864705560834619852504ee3d3c0f3801102450aae63c821f19560ecc031816b0096021c30687010c8e30741558c330a4a09dc0c681e68557087c60e8c7919560ecc031816b0096081462881cd0aa2021c30586ff0c9a0aac113421f98f20ab43df8c0f043e1f1404a821318e11f163df8c79055a303c10f8c77114605b4031804b010e182c30786130dfe1bc4362868f0cfa1b84728821318763d1463885418f8a154c63585409ca3081c6074c6b8096172419f8e510a5a31aa728c33f009617247284c6b87960f24242838906320b0c1c2421f82da018c13b82071ed2081c451804b010e31ac305860f0c22174437f86f10dbe1a3c33e8667053a3a942e3855b043e312a752c5c7146e172473088a30096156c51d852d0aa6310c19f8e519dba0c7416184851e7e0e12635c8a30096021c30886df0cce183c378867d0c161bfc34785c91cc2171c6478c5519421f142ad829d043f28ec10f8812981f1efc1568c791d4a303c049809518e208246254c0f98f20ab43df8ea518ee17241c382cd05863984451816d00c6012c043860f0de219f463582091ed6303c271825298d731e463b804b1e8a302c7288c6a9d4b17241c382cd058615cc730857b09f2228c0b680630096171c13b8ea5010e025477f8ca10ba23b1c5184ea58ae615ec27c816d0b8e184436f86671d4a17441508a31102606dc26d8c109d4b184436f86670c1e1bc433e85730af613e4451804b183e323c6418ea50672123c18c425384a630227b5cc7718da30447ae8c428f8b012c19f87c49d4b171c51882a1036e204a3e2c5c9091e121c18c83c705860e241c247bf8f7e1f141068213184d1f1663c87bf18ee0ab4451816d00c617243e2820f040a0e1c7a28c0b18760b342718093039a3dac6354c77836231da3e2cf43055a17241c1838707120b0c3e247bf855a17241c1838707120b0c3df820d1e861f167528c2e8f7f0ab42e4838700461f1410281e90f7e3da6049809518951efe63c85730b920ab4730857b09f20e1c1668383114605b4031804b010e182c37f85f71ed217442e585c7074a156c03a87bf023e28dc518852d14751efe2e387be9ed3012c60f8c8f18aa320c0e6802f067201623e2cc791ed230d23e0c02900e11efe3e287c10a5a1efa7b4c5d118f215cc2e482ad1cc215ec27c85c71e863004271827314613d96079825e9ec732642bd85730b8e3d92156cc7908c63264451816d00c6012c6498095010e184436f86671ec630b41568c6f042608246098c471ebb07342ec42ad88c6324c64c85c704ee174415682071eb90ab623182ad19313d9627c8ef714613d8e6498c990b8e083c1028c6f0ab6311c2e8855304e628ea7aec55b188e154c51d4c819926172c2e384b117ba129451142ad84ee05b42e882a108c6304c156824517ba3d340798c5c98f3172463c8f5d1cc20e1c64682cd190200bc19c8c9d00c6012c04a83a90416085410b8c51183a31d40e6816b1eb53d7663c8c9700c6012c2e38c9d012a0e9c1058215042e08446288c1d18ea30cc0e6818d02d63d8a0f7c54b0a9a07bc7794c3f874e012c1648c3e9dbb012c61fc33f0635303e02583b51dba303a5b1c09301122d8a607c04b0cfa18fc18d8339181e30fc0c681cd037531f604983b509be3cc263cc2150416118c0b68063009617242e38f5d1eca39841c1838707120b0c1668f6909ae152c2a68c79182e312c6448c7d039a024c1da802f06723d6e7ad808698f305b4031804b012a0eac752808718f2182c1a586ff1edb1a3c1e44f6982da018c7b48c171896322463e81cd01260ed47b5c3391db13da60b68063009602541d58ea51822310c0c68f67839a3a427b2c04b0b8e324c6238c13012a0eac0c681cd1ec7021c748860b09ae1bfc2a5864d0a9a07bc1114f5d8422118c7ae4f618006015a7aec5e308c617247ae8383070e0e241618ea51ebf08446174ea580c6025419f8ea49ebb08446164f5b8c1e17ec02c4f59812a32727abccab08162eca454c18f03f6) (q (ReplayFast.packedGroup 6 0x1f402c833106aa0d2c6548c8305960c9c2008415043e2eca03ec0630096021c30687010d0e18ac0908027000e000c002802906ea04944638b6f071204dc0f5807c86e70834573816b06e52b9e2e48c7718da309c2a98e6116010dce031804b010e183438086870c8e18ac30586ff0bee08341b948c780c6012c043860f0de218fc09081cd117606e41218bee86e707dc10e855b03b6048408e85c9187223343e68c3515ce0dcc4638a13077e0dd2466c5c90b8e154c2e88b04893315ec2b98c8f09f23caa1bcc1f7043a156c0ed81210b92171c61d8c4318aa39846238c510ba20de40b580630096021c30986c50dc2184436f86c30c1a1c04343860b0dfe17dc09085d10932150c1e183c1119a0dd21bccb030a5a2c1210ec217042a2e940ed8ee70242018c02585c90b8e08746368c0b1cc208440e68c6f184e021c0c6860d17fe1c042a5862b0d0e153477981eb03e207b45b28bf5008201ec03b8389026e0de40ee8126843b07dc2af80630096076c77380870c1a1c0434386470c56182c37f85f7024217242e3854b1dda09dc10e81291426004c00883bf17fe0dd47874eed9dce08441ab8efa9dcf07dc03185c7187605ac1088215184630140c68bff1d8b157c2a541db83ee04842e4857b0ae6171c18981db0ab63b1410981b109f23cac7528c0509c63b467738afa9d8b2e940ed8eed041a04840fb855b1da20cfc031804b0b92021c305860d0dfe1c0434786871d8a31dc613855318620f247a08c6e9d8b076c776820d00c6012c043860d0e02191c315860b0dfe17dc09081f70ab63b4419f8ec504ee0872762c5c90b8e3b12776c1f703b6156c189812100c6012c2bd857309f23bb4043816b18ee3cac61d4eed862615cc2bd84f90ab60cfc30586ff0bee3bb47928f2b8aa63a92792c04b1e4a307a776c3130ae615ec27c85c90b8e30ec6028c5518a217442718afe83b7085c10a8ba5067e018c0258eed010e182c30686ff0e0217dc31581db118e09dc6058f25839a016a463c12100c6012c7a941db80c6012c0fb80870c1a1c04315860b0dfe17dc0ed8121118e3d4a776ceed067e084477dc0630096021c30786f10c7e1834380862b0c161bfc32685f70242171c6008c27039a3cfc02c84d7000600142a581290372153414882269ddb07dc1088c22960331bc2928b00843b0484031804b0b9204a450980030022016410e81e09da317242e388c718aa284450b8ecd8a5e284a762cc350aa63c945824eb798a2102c5cf4ea58b92171c5828b010a6e2bf2750c277100907de10381f6994b0ed464e4c8d8b92171c13b85d1142d30e62e48c8d186632ac73082771d8a325a618c2c91e7130a620580d6974b05ac0b68c74862f0ea418b41f7841207da519c4a502f9127661c808683ef07dc24e8c70916f31dc60585c90af615cc2e3831309c613e457d8a0f15fe14bc1028afd184e08ac0ee88b6893b048424e85c90416228c65583b707663cac7a747c59cc23bec64e449d83ee305c0b58063009607dc1058087024217242e3849d1cc2328463c827714223a8450b449d824217242bd85730b8e13e47a787c509c6283c57f82770ba212723e2c60d0e02191c315816b0242018c3e28277031a28cc093437b8e021a1a15ac04b067e3a920fbc12100c6012c2e482b5062e07dc63a8c0b18da05b47308c6f041631dc043860b0c1a183c37f87010de217dc34386211e660b0c0098eed06620d541938c730802105406b8ba4862f17241d583a71d8107de15a81210b92171c1058f4f03ee307460f85d1142e09dc76841f78b923984031816b0096021c30687010d0e04842e3831706aa07dc1bd8277142e30c40b5806302421834380862b1d6e3d5407a8ca886f7184436f86c30c1a1c04343816b0242018c76687c483ef0cc4031816b0096021c30886df0d861834380862b02420b0c009801506520c9c09484d7080209dc748821f0f8a07241bd81f7194a03ec5d843178c1a1c04315860b0dfe17dc0b5812100c6012c18b8c2904ee3d4e7b0812898633ce476e4c298b92184436f86c30c1a1c04343816b0242018c2e387c5093a174424c8aa1094208142f18c3106ea0d6c1c58c289e9f17242e38c8d191e174450b8277040a30aa79fc04b010e182c37f85f700b200147484f339e723cc61028c269ddb012c00381d100b13b762e88c969d9b12742e88499077a0dd410285e2893b0814619437b8ba2127218bc60b0dfe17dc46642b58242018c02585c90af615cc2e3831307520cfc10584f9056a31d46058c7702da138c0438aff15f6182c307852f0dfe1bc4347867d0796122c75242b584160cfc1d4812100c6047402585c90afe15cc0b580870c1a183c30887010de21b7c315867d0d863a94200837b062e0e1c0108205056a3d9407343178c1e1bc433e860d0e021a1c2b983130af613e41d4812100c60c5c76e8ecd1dee138c79c8ed1840a3002766c60f0de219f41d481210ae60c4c2bd84f9062e3b74763c4df183d0c5e2e485c705920c5c64b8c990ba22bfa1bdc3a9067e082c30786f10cfa183438086870c161bfc34785f7024217242e38eb706f60e0c1c3838905860f247778edc86f70cfc1d483130242018c4668edd1dee138c1bd8c1d17a614b47274eb78b9612c409085c919562f943e284a51dd93a961898319063a0b0c164886b1dee) (ReplayFast.packedGroup 6 0x6740f7820d14263a3c4df884f1426172409a809d1d1e0c4c741807d033a012c15a8067010e183c3788621077617942928f5701ad17960258c2918650eee4268bb2856b012c6168ba9192e01942058e86855b311c611852518a907be03e831703d204840f78e8f137e172409a809d06263a0c02585e5010e183c3788621142e07a409081ef1d1e17942e48135013a15fc2b98267137e0c4c74182ad056a3c7c0f583ba8bcb15f42b98313084215ec27c806719322ea464b8ef708161d121ddc1cd062615cc2bd84f900960eec45d8ef309c63b8c148849c856b311c58b8b9f1d6e019c78542ad83de3a3c4df83131d06012c2f28687056a311c032818d1dee3d9a0f7c3130ae615ec27c807d179e2ee4271807d177a07342e38bcd0ba2218a0f4c21500fa0c5c09081ef137e084402581e9180a30045bd8c1d00ca3a64043860b03b239fa0f4c1210e9207bc74789bf0b9204d4108809d004207a40e68afb15fa2b9c1568ba895fb171c7624ae7831a019402584d717fe3b3c1d8864317621b141228c4e83d304846238c43162e2e7c0f480671e162b9c200832e8f7f1efc5d34afb855a2e6a573cc2303d206345ff41ef80fa2f1c5dc807d04222eec0c68067177a0734049804b0b8e0c5c5e68ebf17fe07ba3a4c2150e923a3c5738121137e08442f28c4715df304c3df8ba895cf01f418b49bf8122024c7648b628bcb0b241d780670b9204d404e8e8f0096021c305860d0c1e1bfc38086f10bee1794310863f131e26fc50bcb991e0a035a4dfc5c9026a02a404e8e8f0096063400b802b17022dc40e682451d15263e2e481350152308c5be88cb18011d2603e8bc7042a048403e8bbd00fa2ee4033831718fa2f32090c07d033a17241058121178231dc09a80210e921494464c38718dd1d267988121840e01f42e481210e923984440c387178a008409a47498242082c2bf85730e923a3c1338880918f012c5d98c35183e05bc12288650c461b7c32081d11d15220610285c9026a0274747807d033a012c2e38317056a1f342f181f718262ea40c685d1048a262406a81dd0c46220436f822b0c8226fc29681be8f9b172409a809d1d1e01f40ce804b00ce0ecc2928c011736091406a86230dbe1844043809101122f547598b5e856b01f418b85c9026a0274747804b186a32ac43280651146188c36f8611056a021a3a4c205142504862b9820b0af60c4c27c807d009617242e3831702420db41c3802105860b347428bc3179e2f347788339076e174418d87490cfa1bc43078379010d04862b9820b0af60c4c27c807d033a15fc2e3857d1d0604844c78e8f04ce1084102868700ca0eec2928ef7192e2ea42e888c68777172409a809d1d1e01f418b8bb31eae307c1228f0b056b024404487cc8243082c1898e8300fa0c5c0ce804b0b9215fc2b9809502423a3c09a8267013a081434383bb00ca021c30786f10cfa188415a886508162322090c09506263a0c03e8bcf17722f1c2718120942701f479d498f80fa2f22463c40b15dd1a1e2b9857b062613e461987c50d0d21960258bb31096307a427c16f17662ea4426c5251735212e12280d48f9b2f947598b6e877701f418b83130ae615ec27c804b0b8e32ac6198c1d17620194271818d048a0eec4dd47c5986a138c60046878b8e30d46008b9b0ba209144dd437980fa0244044809517be2dac7598bc886e719e42fb431782de05cc5d88e8f1799048602580670be230fa03ec07d0126025462582090241094e6058c770b9215ec2b984f918da138c57d421f81e6099a090c12100fa024c04a821f189631c46508c79191a327210fc07d012a024c1058c4a83d3311c1d88c5080fb07a403e85c9043e1f14644421f83d201f4652421d97de263a0fbc5c91d8107a60fb8121062e07a410e81b10426094c10f804b00a617242bd85730b8e2014428884d0a6e0774292852f1096397c73084f884a707a403e820f185d087610b81e980fa31c40f4821d00fa07dc09082770b8e172450b8a110ab63b3465041e983d2083403e8c2e843b08540f4c07d06e60c5c031804b043a021c305860d0dfe1c042fb862b06f207a4638812100fa172413b8a111dfe094c78a8c1e84a701f41b98063024209dc09480030096073402a41e980fa31c410e81f7024207a460f8253183907a603e837300c6012c10e831703ee04840e685c90b8e30bc2ad8ca103d2135c7778ea483d3021c30586ff0c9a12747488243030e2fbc0f481eb04410de603e821d03ee04841bc449983d207ac77943798ae615ec18984f90b92171c60b855b1942138c7688afc86e705ac638421d86e60c5c03e81210b92305c10e8c7086e701f47af431780fa07dc62542538ba215642e485c7160615ec2b98b050a5a13c457f407d862e01f210ec1cd1d41076e2e48ec280fb07dc09085c9043a156c03e82130362076c2a9884f043f073412941db83b607dc10e807d042606c44328c051d9617247308c47024214940e8884c80fb07dc10e855b03b604841bc8373174a08741bc81f70ab6076c0908063009601f463b8c0b15ce154c79581cd09ae3bcc74881eb1e3501f610e80630096021c30586ff0c9a0de40fb855b024217242e3807d0aa623345828a13052a089c0e68c1c80fb0874031804b010e182c37f85f70242076c0fb855b06f212643e68c1f039a)))) (q (q (ReplayFast.packedGroup 6 0x1f459a8b45166e2cec027809b074e09dc0c680870c1a1c04315864703c207ac0f881ed164a2cc402082530fa62c9c03b80a1026e048a129c27704a513e603e8447967e042462b41ef80fa17242e38b3516522d2c2498b49048a07ba1bcc463191a111a18bc45909690aae5b68be3193a04ec1c6878084a7172c258807d0b92124c5a48b45165a129450641f78b9226144bf836f12f507a60e58e90833b08140ce8ba5062e2f020cec07d033a082c07f81e904a60aac59f8c6f18ee149462b810906263d140fb42ab8afe15cc13385c704ee0aac6098ba91932091476e8988855709dc2bf857304ce1724155837914220eec2928245183d0de615584631e9a091460e42ab84ee17244bf898504e7118c2928caa84a707a410580ff04e631bc63b852504a6118c63a42738ae6082c2bd84f903d203fc2bf819d04ce09dc1398c131752326477b8245130509ce0f4820b01fe15fc2b9819d04ce22cc13b837904e615cc2bd84f90556307c292899518120adc4e942ab848a2e9c5d983bb05550de613b8e831da609cc1bc8c1f182e14e45e943799da606341228ba717262eac5d983bb09c602645f942738ae615ec27c89851306149460f84df191d07a610580ff0afe15cc0ce8267184e30045cd8c35048a07a418985c90b8e30cc7a181ef8ba226c20f4c57b0ae630ac27c87c504e6260a0cec19d041603fc0f780f1033a082c07f8379062607a46378f4518ee14940fbcc7517b6172c2e484b118e2129457b41e9862603fc45982770bb207a42a081f683d309dc2e483b30a4a1ce4508846310ce2f8c380860d03d2021a2ecc3131e96111e65585cb088d0de60f780f10ae615ec27c81ef0b960de46378c0b18da31dc45b84e30a4a28ac08f8edf0f750de613b837919323b747b1437984ee171c1bc8525146e17442ec43798ae615ec27c8c8f1956118c1bc44478962111c65040ff9c9a03fa2a0c5d1190114e604c89fb10cd111e2e48277191a28342528be486f3172413b8c8d1d8e283a0f7c07d0b922cfc5a08b4b04ee14942498a1083d3026464e41db992602645ee41bd98e202645ed419d80fa2cdc0788c2d041630d41d98c01009e2eec4598bd5033a30d41d98c3308c63d420cec087013230ba090cc5d08c6319203ec121042617240ce82b5024201f40de820f177506f60de807d177a2ee40e685c9033a39845e2836d03d2021403f8121009615040d88ef11d9e17bc19f8bc8833b048410785c903b604d400c801f1d1e06f4090807d033a15040d882ad03de3acc753808303561d2a0f7c1e900fa06742f385250fb507a60908379042607bc2e482b503de06f42e48e61024201f40258bb9178a2ef40e681e903620edc271820f1e0107be0908213024207bc2238209137d111e049812100fa111a0f7c121041e07bc0de812100fa067402580530b8e15040d882ad076e0ecc78685390a6214ec2f181cd1026077472f4541842e04820f7c121041e07bc0328067185907be03e819d037a04840ed820f042e0ab40d8804b010e182c37f85f7131e14947ae8c1283b704841078217142506f6104812180fa17240de8bc1026a0084464807d037a06740908c0b041a309c292821518ed0486033807d037a3cb45e085c9026a02a45c28e9b026e04844df88a51876232c2fc87010c0a076c0b18bdb18e23acc5b2838d00dd076e09081bd187601f45e085c9026a02a45c289bf119617dc37f860b00ce012c04383b118e906f6090807d037a076c1068215062e1724730807d1102172415a807d00962ef44598bcf01260edc043860b0c1e184c37f86f10d8a1a3c33e86e100fa2f3c1db8bbd01262f242ad8bcd0a8223320edc07d062e04842e481bd1cc20db403e81ef03b62f1460880931d1e1efa0f7c121037a17240f782b5826a00841c341ef83d20db403e804b179e2ef45dc8ef1076e024c0e6886b059a2f0c19c8f3f0bde00340dd41e98b92398403e804b042221ac01082cd1d0a2f0c5de8bc517722eec01783390126073402c85f70dfe18f426f8ece837b01f40ce81e9037a08345098e8f109e07a40de820d1426172409a80a9013a008409089bf1d1e07bc02582b5190a2ea45c48c2d0056019431f808718d6324a31fc04b0c16183c37f86f10bee188431f42b583d206f41068a130b9204d4054809d004204844df8e8f00fa067415681ef0096019c15a85e5010d0ad603e819d041a0eec025860b0c1e1bfc37885f70c420ad42928c2b16fa00ac31fc05701ae0cc424cc401064d0ad630586ff0bee012c5c7802b03b201520dec07d062e04840f481ef056a26fc74781bd15de076a0dec1e9024207bc15a8e8f0afe15cc1338499037a17961d98f46837b3c7c0f580670b9204d404e8e9b026e26fc747804b010e182c30786ff0de2180c2fb862110ca17940de8b7b00da2d7402a81f916e906f6033804b010e183c378863f0c161bfc326860303d601f40ce81cd044622ec2968bef1d2206f41b78005031209140388b9703f22d422f2c04b173e212c60244998b9204d404e8e8f0f9a231a15ac07d179e284c5de8bc7178a2ee403383b3062e0734049807d033a012c043860b0c1e1bfc37885f70c7e0ad45c88245093a06e4296818709310ad60e6809300fa0ad405388cb16e50ad603e804b1d7a01545db8027005e064401282cb178507be0f4812100fa) (q (ReplayFast.packedGroup 6 0x9c410e82ab03d2035a155cbe1080a2f8a138c2150bc908760358e9b026e049c0b7804d00ce087404b82af11590876035804d01fe083408e8b81042a0ab40da8243033a07a631186df0c220aaa093c06701fe0afc0358e8f17262e7c157812703d208547a44127841a1cf410a83ba810f019c747807d16763bf45948b2d009a05bc1578127164e027c5a483b1010e182c30786ff0de218cc310817d01aa035c12184850439049e03e8b3716761c1459281ff03e209c4441412181fe01ac747811d00fa04840938f2d167e31bc5ed8c3b02c6040c0338097170a027c0878c7318ea2d4c2028e86826704dc638809700ce07842538e9f0c15049e0358e8f024203fc03e81271682304c62387db17ba2ea40818245012e0abc5c4819d021e187464a86ff0c6605f42538c92824f01ac07f8e8f0afe15cc13382bf0266043c2b581268557019c15580871896025c5ef41e99d1e2e4c5cf8165012e0abc043860b0dfe18cc0be8baf09462ec2099c21d023a06d41b880671d1e048403e85c9166a2cec77e8b29165a09140b782af010e182c30786ff0de218cc310819d164e02a47888132833b027c06a40ff840e081403580ff1d1e15fc2b9826700fa111c2e48135013a3a6c759811d036a3a3c0ce817f03de082c09085cb074207a46168c991752324c5b3806502de03541d6808f1d75094e129821c83df07bc5d141bd80fa2cf20cec2b70212087403e85cb166a2d04594824506de0e840ce40ff80d603fc637806717b6047479681631d1e048463881bd074e021c30586ff0c66315c0b1807d167e040c0878b8518e6129c14fc14102f5092e14f821c83b730942928c6881ff08140358e8f0afe15cc133820b023a06d407f82bd093a155c0ed42318072092a0edce8f0462080438281da893b155c2e48f130b79092e2e585c9049507a610e83bb06de13e40ce40ff81fe04740da895d02063a3c0edc121093a304c3ed8c2d03b632645fc818d00ca17ac26e81e8893b048403383bb0bca05bc24e8525171e17b404f8540893b05bc6008bd5186a30bc5f58245013213740e5849c8b7b172c11881fb02be3a6a2a0c12100ce0eec2f280870c1e1bc431080d509f309146008525183d0a7e1b78ba303de0672129c36f033907be1228c08833b07bc4c541278b7a09ba090c04d009e2e6207fc11d036a01f45a0820b169614941028b3680d70484035820d042a03fa090c12118ae048414f82528243094c093819d021203c42bf857304c2048410e419d84a6049c0ce85d889270d7c2774127833a01ac1068215024d09d603e8492824f01f459d8b411696156c093425384a631bc0358bdb041a309c2e585c918e212c463a8463094a09d45064253833a0afc035820d04a6311c5ee8c2d055e09dc2f34379831e06ba139c0df0171094e035819d057e083427c825306f209dc6288be3055e09ca27cc21500d50ac6191841c83ef0cf476b419d840e01ae0ce806b177e01f40848b2a833b06740358bc117722ef45da8097178e019c0b2804f179a3afc043860b0dfe18cc1578bcd176a025c5198bc880d701ac27c81f6853f01f40848b3e83ef01ac0ce81f718dd087e01d805e83ef2f6c61d8c7508c60afc2e585c918e212c425282b114c507be2e381f7052a2692093c07d166e2d1413b8525119d01ae093806b00fa18aa035c06b024e067403e81ef0bc62d220f7c57f0ae6118c2a0821f043901ae093819d00fa0aec0358109168101ae0ce82bb024e184c03e806b1e0e18f431f82a9009e07bc084807d09262d242e885c90b8e21445138f0883df0ecc31f816b00c6042403e8b491e2e174404386110dbe199c14f824301e607ba31fc07d02122cea31ec07d1d0109ce2e489cb04e6274a093c19d057e184c0938c13188e2f7402782af012e325c5ee8c9902d6018c2e485c7114617440438a6513b2182c08f86ff02ef18cc0bc4127833a049c0ce86130af615cc27882bf0b96156c258817717ca2f8c5ef84631e5505de2ad82af02ee154453941778b9232840bb8caa824f0afc03e8127167518ae3158b408c2708440ce807d00d62d04309862b82123172309cc2d04ee311c15f8bdd055e179e2e489cb0b8e27642e58c97091e121c4e48f271399178e0848c648bb3042415d45398c22021a093c57f0ae631442318541043a01de07b826680d7067403b806b024e0424604412780d6300413b819d180a172415f8bd3055e3aac4e5406b833a01dc093806a83c30e9c7814127809e05ac093853904ee06342ec8c9d074e018c628809b010e1834380862b0c8e07840f58ee50fa604dc5c680a1024514e62ec8c32824f172c2e481ff0742049c13b85e30a72312c64e81f108c622322f1cb6d0bb3118c08485418afe15cc12f82bb043914e62e4838d110e27c40f8846318a1049e2e4857f0ae6171c5af8c33185e118c1c689f115860a64084825f134101ae0ce8077057e01ac027816b00c6094c13b818d0a721834380862b0c8e07840f58ee51dc204dc093812301463d3229cc2ab18962f7c64e809717950aae1d38087013602645ec42538b9612c42e48c2317aa30cc61782af02ef118c2528a6280d7067415f85cb0742056c0ff85cb0b9212c412982770556118c3c389f1141a272c446806b02ee2d52129c5cb0962308c5af8bd5186630bc1c682af094a294203bc16b00c6) (ReplayFast.packedGroup 6 0x16ac2d485a50b4e2334237492f884a122c79184ab11af183438648cd84fa0a0413d80bb120a25a449d877311ae05fc0638299125e0f443c589510d3f109479183f10d3e1c2a3c5c45b12fd11be2d388ed05160a0c3c589d104da23342d385a91406169451880bb0b1e05fc06382bd13f20a3c1e883f10d36390423785d6919b169c21188cd11da286c14582830f1627444c2c17f12ff11f425a497b91da0a2c141878b13a225760bf826d119f3a5c15e446f8b52280c2d28a310aee123c2458a0f143611c42378701096123364678a2f086610b44fc8a031ce22332467c4230b52280c21289f9119e031c46648cf8aee0fe424088cd91da0a2c3c548cb87be11ba2eac52f0ba923262b985ce918f39ac16d83ee91770f641fb48b784da0dc2188c2d306510c1e183801d062122ce0218397059a0c22456c47307b20fe2455c3d11e520fba452c3d907f9228e07188938b6e1082446c5b704c1221e17d83fe859f16042688e6b00920b3c184488187ae0fe243ac5b701c60982433c5b701c6110c20d486585f639aa431c4c30049214637a85ba909f11d4426c58b0b9d212e26184c10049204e06383f88e6f08bc2af47298e5209f439b47db8bd61aea3e9c22f0ab511a61e984688d03013c3408ed503be3b6c00681ba8f9b019c1d9861c8db305e436c806c8f8b010c03c47c19dea19ea3dfc0950112024c67c47bb85920d143c6c31b06e601620cec031009a022c3c6819d0f9e180a3c6c13f00d91e06157829a8e97162c0d74749805e024c0ec835100b11d161b980568e7b00dc03c4739815e04b2383c45909651c1603686d902f51c0e0b7824501a91c060548147025901c60478033072201c2274c021015602b419784e589ca13a42c346ff88fe16342e746f98902173a16ac2d705aa161a378c47b07391bbe43a81ba8ddb0b4418446eb851202fa373c3ab0c3916be2d784908dcb00a41a5839100ae1b8e3ea806e824709dc0b58122887f10fc1eb8e7c8dc3129c1e346df858a0c6236dc17b00de1b6677a86348da706ec00a831a8da3186c30346cf86aa129c02d8ef902f51b1e30d8ef50d8d1b361c8806e8d8f02fc144806c8d8b129c0bd46c381ae3a4c0df46bd85960c22359c5890b9d04f6251840502f604f406b46b188160372357c61d1d391aa630e8f6c8d470fb4060469985960cba346c40109ae0cba345c2cb06511a1e162831a8cef01b433b86068d0b17ec02d467d85960c320a9c1530b9d0b4616882cf0b0d135602a88ab09a919de2fd805484cb1834254425d84ba15e4132412782e6049a338c04f1d2119b60238e528bdf01442f7466b80ca1e32334c095181d199e1d58e4e8cbb019c618465980c2224a0cec1630339191e0b18f3c8c8701843e040598096016202ac04b00a9015e025805680b7012c02d412380c6048a0dcc04f037101c6030807083c701940f1412580c60492094c06302510c6e028831a80db0184036437780ce0dda18cc05106310c7e028831e863b014418e41bf809e06fa0ddc04f0375037602680dc81af013406b40d9809a036206dc04d01b5035602680d486eb019c1ba406f80c201ba31fc3c10725079e03281e683cb01940f2463d8df21baa31cc6f90d5118ae37c865c8c531c0c34540178de2005a311c6f10da1188637886ae8c371bc430d461d8dfe3c822b5c6ff0ad5184e37f86da8c231bfc342460f8cda1962306c6cf0d99182e36786bc8c0b1b3c35145ed8dca1b622f5c6e50d1916f638385bc8bd31c1c36945e78cd61b8a2f2c66b0d8d178e33586b28bc319ac34c45df8cd619da2eec6c50dc1176e36f86c28bb31b7c35845c38dbe18e22e0c7010ce1159e37785668b7f1bb42b345bd8dce159a00bc5e9002d15ae2f080168a8309dc0b5829a89f3013c74544d58146013475a44d38b12170a268c58b09a112762e385dc8927171c2ed44918b8e177a1fcc58d07f111be2e4846e88db1724236448d8b161352223c58b09a50ffe2c683fe87f716341fd43f78b1a0fda1fec58d07f90eee2c485be86e316242e040ff86da03fa16cc5a70ded0ade169832680fb01f45a442ad80fa2d1a155c07d168909c603e8b4084a701f459d424b80fa2cda118c07d1669087603e8b2c83df01f459441e980fa2c9a0f0c07d1649076e03e8b2a836b130416c413383d606aa093c1271e160374248862502420a82093c48f091a2fa415041218d8a19a208eca570c8503fe104806a810f1bfc314406b810e3174035808718ad01ae0358e8f010e04742bf857304c206d407f820d042a076a07fc06b023a15fc2b98e8f010e09840da80ff0576048475985cb03de0e841294121810e315c03580ff010e06f4090811d0afe15cc7478261036a0aec1258e8504623a3c2bd8573003e02a40e28115042a124c02f412180d608c40438e8f0b96172409a80a9022a017c1b0839c810f03fc035807d010e04245a08b3f00ce3a6c0a381371d663a3c03e8b3b16523c5c5928b27009a05bc018812100da1814380860d03c22d12090c07d03d607c478f8b36810f01f40438b3f021e31cc035811d1e5a2f6c07f8c3b18de058c02681331d35021e07f82bf00d63a3c03e85cb0ae615f40438b41188e2f745d482af021e325464b84af083610142518a5c810f03fc090820d057e01ac0438103021e01ac07f812702de01342e48135013a))) (q (ReplayFast.packedGroup 6 0x1e342f74b17831a06fa581c04501992bf62888afc956f2ac455b852d15792ac6299852f15612c0658085030a3a20ba580c8330a0e2ad2509ca1319851e8648c8a87017a1e82509c34514252bfe57e8aaf0a3a20b257ec51f0a362172413c2e305c2209a33bc0290ced2bee4b0827d14512bde163838b06e919de04486769247026c2aa892295df138c0dd44218ade15a42104ae7829201e2561c149025d1b6e01886da94e7058c04b86a68db3022c36c4a6587120c22531c1710816035a52ec8ad0611295e142822294a30fac1844a3b850e088251bc13f011601ba519c5b704cd1b6e09f86da8da300c404586d09457125c2f28626943716542dd40558bee015250bc18d0ce103fe07f827094270d5c1ac8e24942319fc76a8e571db6002c06b4a0f897e134227bc5810aea1072279c4f70aea13ca506c47f11010ce619c8dfa8da304fc3684a078b22174a4fdc075074927e616483748ef705a43bd49f188e6173a368c06f0da203024f7c9c719751e3600a80050f1927662d283ba93a700bc02b82e90b8217e218ac3d10629271e19f834b1bed1f063e0806e938b3ac411149bf8b820b9a4d8c5a50ded26964d28db709b636e24d2c4df09ba38aa2ebc5d7132b0994386498b88ee173a4c4c1cd0392366a4bdc4bf09e925de2fe867f067e39423c0c1650f0117be2f781ba833716042c2819a92d311dc0af492f858a0cd418c490d831206ea1bfc2cd06fd23f62d8849c88c7118c09448fb82de037247cc28311e11aee2f686ba91eb15142d6849291cb16dc2c3445388a639f2469c47d0961158e2d882a30921138624384e10aca158c29386d50ba5138624384e111a5238e25f8e6a91c316dc20b48d3890e1192468c07503fd233e17882ff0049233622b837091971bbc02c48c98b4e0eea44cc1850581159e2b3860507dd222e30285669113120c1d04835889e0fda3ddc5b305611e4e1b78464888311042d486f68dfb12dc0ee836f0a5117d61d787ba849309242fa86fc8c8700a402b87d50c851e2e2d483708f1316a422683708f0b010c03d42df907a20d416f88288f070194797477b81461a9a3b6c381070e11d4465476b80ce0ec430e476382e63b6a3aec4a10935167e2cf86f28e8b1d1418c470988c60dd2036c7d500d91a8e01a86a28d4f0134743469b8092009232fc5b50b0d18360c581ed03c5182e1db84db063515862a9822689c3182c38686bb0bda14bc29385610ba512ae241807502bd0aee15d840f881e1fd42898960881f147428787ec857725c43f9851712bd08be270828104fa08bc15d89a112ba1dc215dc27d050209ec2b485730ece11bc480422f8b4a16ac20784e104f60a0413e86a70b52169c2b485730aee08bc47e876711a6122c14c8f230e121c34794865f0c1a173c240848308ee23ec47c869b11fd08be13f827d050209b411788cf0eb508be136827b050209f4353895d0ee61db43b1848b05323c8c386860d045e0b0415d8175125e12ac3b584230856083c1fd83f90ed211fc444422f845e1ddc283874c8d4f24344ae877a89c31694270878305161d74353895d0f251e0e2d284e1134223d435388e88ebb1384145895d13421e22353c4e104da1a9c14582890f06233c3ae47838d4e0a2c270826d0b5225743c2822905820aec0ba828f125e1e0a353c4e104da169c207897b0b5215dc472869f0d4e1d94146886d11161e2c15d488b8eca0a34436848b051e3c8c386860d0f160b040ba84ab125e108c21588e3041e237c1fd8e7d111307fc17e80788f1708bc47885070fb91a9e245817f057a0a3c79187090e1a3ca432f860d0d4d1a7e2b488c889c316ac2d485a50ad215cc44484e1050e0a0c3b288e511a20a5c34f88e909163c8c384870d1e52197c30685cf0d4f1204241847711c6238434d88e68d3f1384141828713121d92270c5a51112237434f84e113991a7e145877d0b5227242d3897b0b1e15a42b9848b0d4e174c384870d1e52197c306869f0b9d1a9e29b89d28d3f12042418477138e27144e5869b87a210941f78e3b071612a2270c4e111b916f6466848b0d3639042e944e1851626243be446f88fa173a207c5a513161e2c44480bb0b5616a42b48573081e239446888dd052e0a1c3b280c70b9e238c23e869f11d1103e2d2898b0f16222423780bb0b5616a42c785690ae60a2c141877d12ee27240638235138e173c1e8847708fa272c4e68485119a109434d8e410d4e16f42e984e1081d22264ec828311e91e2e4c5846f017616a42d2826d132a05fc06382c10f16171422e89a5045e222444589b112d223d41448898936323a4144888e9117222c14488e49113238c1448888934b26c44d2850513c627744b489de936328ec28289ee934b281c4fe8969143d2656136898b017616a42d2899505161e143c989a10f1225a43c1c9a50f05268613689a0932b09b44c580bb0b52169447a88e5132a238c4b489a111d1265613689a49317262c1368995134b115c2e24995931609b413e8281017616ac2d485a5132a1dec3b687630ed60a6434f87711343116c2e2499592ba262a467c17f119d263e28387ea931709f4140827b017616ac2d485a511a61d9c48688fd0532031c47d869f1202262622d897f88fa1f2a4b4c69f084a122c466828f1e520af43648175095523361e8842507e11a7e1e8869e88df) (q (ReplayFast.packedGroup 6 0x191c00980030e89309e23e865a984b011c1844491854a1242611c4871ced307e0728262983b2fbc5f94c1781be098a2bcc5770af202e25fcc4c105ea39aa5f4c5830aea09825d9c5b51c7a2fa259bc4c3034e134248ac27d122927de4fb894c87c316dc1f049f784fa27da436c27b10d9020e129808303c129162d98b3691cb17245f788e489e713cc5e582b691cb0f7c47248e1948a2382125c03d00bd020e107808303e2092a366c0330d99064e2c1819317651c5e38b815a942b0b3401249f7942a278c21a89f6942b10cc5fc488f8512223a116c22d0abd252e4a5827d1429304e06b800b0c39304604f80d6981f083c15f486b90d601aa605c25f01f6099a446c21311191dee205877a980b365470d82af1bd12f662e4898a8b230f9c1c08bd8849316441248e78980316d45f4cbef0b0d1c2e3858be897ff28842458a0897c300ac02b498997c232cc4c48d9897f310dc4ee4bf5925a09f44fb4bf38b6e2cda44ec89f086622725f7c23d17dd22f645388bd086222c2447c27d111d2f9606f811297c32f945f04bef847e00923fdc29705321fea5f5c21700d52ec62c88bb097d3275c14c899697cb074c0e38cb4979f16dc1f1823f0b0d2db65b6827b05061f725b6cbcf0fbd24864f6827d1241250e4a182831299299e5b68934912316dc448425d81c60972522c8a308bd25f614a829712f9250e4a18a4f14b610c45334943928610d42198a4497c737cc6e982af1b092f866d08989196d2dae5b5828304f623ca5b5cb6b12151c2e14b8295130d18ae315870a97bb02ac05685868b3b16442ce4bdb93aa14745e74bcd979a36840e88cb697b311dc2364bd584fa28e25e9c27d10212f3e13e87fa979b073c0ec8cb48faf145c3eb4bcb8b6613c25e4c16f12452f1e2c8859515e52f160fa867686570b2c195451192e214444904bc3896e149a571c5150a2e143c41849ad87a60f4457144458302111425a459d8b3616744d645498a92124a5e0c42d1599167e2c8859e977f107c1e3485589fa145c42a48518b2e214211ac2350b4618f25dec48709162b8a5ddc28314d92ee617b8b988d771aec2934bb792320a0c523439386de0e4a5dac2d5065d2ece735804903552ec672185ba87c30f842c34baf899e19ea4ecc26d13b12eae22e8b9a9677122c5a94ad7808605722b2c36f1c8a15942938acb8a561d9a54ac8cf1cd52a1616e8e68950708545c04a53897e111a519c323170117ae2f586a08fb71f6c1c9477d81c628ca00dc01b00460c2232fc58b097e197a039c48300e61df24a1c94314a525364a6892112ae10c449a494d929a2cec21b8910929b245c21a892c928710dc520442f885e2a545418942885f10bc5d5894c885f2b2c56b842f15092eae214843515212536552842715d5250e568842b151924de49b894d090a250a49bc48b090e24da5d4cba90a3614743f04ba98fe6148448f4ba78a3a142c4b24ba592d6146c48e4ba3818218640bd4b9f86de13825cdc26d0b892e6624080c708aa0ffa5c6c32709e9131e2da84c70b0d23f60d281a30fb122fe247848715d51d7e24088fc8eb716cc2c346d588aa0fe21fec049008a0ff22cccb8d0daa1662146c75f051a1d6a3afc28305161d7a2e9c289117d166629b85990ba5214611a86e910a12e5e2b4856d09dd2d562d38b5490c7122c2e94303891a1344181886291b323642af4b938b6e038c20d4b918646105a3b3c5a509251d7e144875e8eb71d6c1428766971f10a42198ae4971b12ec29b8526851b0a1c146886e8f2f0a0c3cb4b89961210945764b8585c6399a5c0c5b309dd2df616983808f5f10a43d74713851609f438947118e220a0438e4b7b9a1a155467e4b7581d210625b9c5210a122162598cb310516292a5b8c2810ed1270e2878515123d23de47b828304fa270a4eac27d13a92dbe21188b691db09ec476490191d209ec4804b6d84fa27fa5b5c27d13ad272e141827d139523fe473827b11fd2d9e1418a58964f038c593476f85021dba3b9c773050e2412420c50b10812d9617c88e296c70b6c7354b5f815e04ba5aec2db11c52d1625f8b4496ab09b41dd4b538b3214cc2e94b458b4e13ba3ccc79916892d46297853715652a0e216843715052cde1f1858684b7096c088489387c603944494ab988ba1bda2cfc59f0b75196e32d8b3695632ac455c4b4b860606a42234b498f8602f45704b478c7a1b5a3bec30307491d963be8764968b1dd41438906968309f45044b3f91e20a043bb4b358152033254ac4310866109454a465b8516196a3bec283051609f43be479985060a2c3cc47658eca2cd259ec433084a25023b2c28704f61d9259dc4310866248259bc8ef05021dd259ac7670502237247bc8f704f6237a598c7690502237a382c08b0e0904f60b3813c8d9f025436746db81161b6a4bbc09512ed158604d85608ec7013c3b14b2d812205ea2dec59b0b791d761d5875c89c314bc270446382da118a366c08f0d991b9604786e48ccf02643334b25812e3a3232ec3af0cb919660148658906b11e441a4197832e2c9257bc3a715ed28de0188a3693f7120c4fd4b2b84da2332594c03700bd1e26136878891fb031c1fe48d3878212a2396c28304fa1cb20c1c18311a50a8e15188fc964f112c20c4019803e00640d74b25849e071243ec18f03891e3601d887c8bdf) (ReplayFast.packedGroup 6 0x2c00686c28dbb0c9436e4c9d94ae339a24dc401199a112c67184a719ca0eac0b3849a99330eac79b4c138d261a3c75c8c12992f019476d4c9599c2324e1d58ce48d370b4434d4c8f82de17c2646c09500b1322604d8555079532161ae824a942f019450b4c838212335a640cce3021e335a62bc09702ce19c25fbc3a919c1295e1d68ce08ce313740e7867100ca295a338c671031a295e1078cd29197000400688ca8caf0e245be46138752014419e86130cae15840ec81cf195a335c66881090426333466c816514ae182c0078923094a339252bc6130cae15840ec8cad19ae042466681cf19a2084c66c816501360ea40288ed514633b6c032820d19a5195e32b81d9039e32b466b8cd10212084c66682af19b1195e30985530136295a309c4db067a154c04d83a90ca2193432b8ed50c26178418e85430796122c67249bb81ee03ec656834319c51d763ae816719c9264e048875d81e6333236ec3ad064e0ca4200841509ae339467185d102e6150c3ae85db0db9260e07b8cd691bb220c13f828511b9104e4c98a31052226ea14ac993052e0a544c14411882610442c3499193220a644e6488385060a2413e8882972b2e54693838f19c12e561c8838b19bd2c265fe8b9517ee2c245bb4c29858a182a60dc5470aad2e4e2c583789723040c1314b5d8752129c19d83ca803b00741944b4180ca30b240dc14f160d036e0b180da8fdb206c14187ec9613101c08946438112190a583c03f01991d4e021858b0b1a1d4a56fc38b15a21494348837b06ed2b6602380cc8ea70b343a94ad18716315a41ec7ef04fa202a3e0c5890b1a20f43e08425085a24d23e0c83d0b122b443e0483d8b16162441e87c108522c240d18856907b162c2c4858d084a10b441e4ad18852255a1e4c41f07912b363538a1114c3004c18c41cb94c207440e58cb294c336640eb8cb493030a5414b898094170a642eb49af941626bc1488a6095732924141891a954711f40c08316910f0f4421483f08d7711e4227888688cb0dbc35d8464945f2d7473349b98b4e39b24b3c5a71571258609d817a83ef014404781f690b33b5418d48558d0621621eac311074108d61ea836f046a1b5c293482b8b1620aa429c09f02e2035a41fc0950126312241ecadb0346210a415c1fb035920a615f826e8f97024402b47c18b161634569883b034624b21b9c37318951e8633c866e8ea70e5c1874751811e312c1c687c0888b0254614422d807a19f20dbc58b0b1a19f208dc5cd0959044e21185cd0b12044c08d81b7109210cc2568844836f06dc2c48b41128106de21185cd0b1610cc28b84ad15c9046e2c4858d159a2b42089c4231052046c0898435086606dc414858b0b1211143a880bd05761fb411684fd0fdd1d462c587530a1e13f43ab822d0ea911163f080bd0ea106de2e687cb0b1620ac42981b710a9044e08d858b0b12044c46c81a48227162421188290fea02f43ac80bb0b1606dc419843115fa215c4348181022506de2b4856f1721046e21181b70a2e1464289811b11b2162c2b485890ade2e440d2441792ce09f4517422d8ada15a4191854709dd046e2c488d9157d044e2e6858902be2ca408d811301c608b413741b7884620a42e6858b0b1206dc21a843112c22c2405e87cb0f7106de21188290b1615a42c4856f0f42258455780bd0f72105c2c4858b084617342b4856f0646069458984451612106c5c98559137206dc6038c1b01e6128c2508d7a8f43108c41484330a1620f421185cd0b1616242c687a1064612b458347a18b9a162c2c68aa30f961e8241ec56f0ad2108c20b48298b1615a42c4858d0ade20a441e8adb0a16148456c8416907b15a42c4858d0ade140428b851915be2e4454648298b1615a42c4858d0ade20f4421851509fa20a45c8883e95b3162c2c68a8706462b62566c58b0b1a2b3428b8838988700d462148b9813622e260ec5b504cd156610a82070ab11be62c686f89747307401241538b16054a4f8c58d0b9227c2503c487140d29c604f8163174521ae43582cd00d5219e1eb88668f270f543c9499394e2274414c899298fb101c6154b118112016242cc165013218523ecc47f07fd069642c8c7d10ba21a427d8860834321743fa81a50fb1067e0cf81a112c121665888c8110b6140c42c4c8189fa143c42f4b118a16145c28e8b1098fb31f458a8507162531f62808513163531e628c8b1498ef076402d4c75805a015a525c0a301ad1da6525876898e705946974c71880e10e2637c02900ad225613e889488a3114425a48b991721582636c5df0c111e9601d8e6b035d1e763d2879f090e1e72362c0990d892c1e5838ad908662c4a635c2d3065d005600780150ce11b8619d86e098d3038c08c4c5d898a2fbc4484c57874e0f22262c4c5064a13d231fc4770d6517ae212863f0bd6399a455c42911552ed60258f5a8047065c1978bb50046095c0e24c5582e210146084c51876a24ba627c3a9080e24ba625c3af05920c62623c4a302ce2cb2358c1710d61310e1628335187f0fb41734c3b8126016261cc5fd00ad204e24088128dab120406386d4986b369c619c40b1b5d22ae73c88ab0de930c617d88e292ef0ea44bb48bb88e622ea617c2d51cb9049e0268126985b01347564a11809a2842615c163182130a61a5802f00ad1d164bb833f1cae))))) (q (q (q (ReplayFast.packedGroup 6 0x33540e781d519a2333c01d818f004a0b2c16b87a481cb320c6668205040e334c1048cd100ca06344c18cd9009e33240b2824519c206fc6558f19187502ce0598cd101ca081c66a40e5816633446418ccd042633640b282af19c20eb42a882190a5633842ae871b0e3222e2059cc83199a33940b3811d19b202cc66a8cb30aa2039459240b399ca320c6668167077208140598cd2823b0ee46418ccd18ae082466a40e5809e0014328864d1e321f340dd890d19be061c66782d300760092059cd85142d01561d4833d09be32243498ed51e321b4a007c3a902c60cec2038055001e2b3202ac33b02c6101c508401f87520ccc3434015839a32cc3424005800a33745fb8ce5002a33441098cd9000a337404e80551992007c3588eb9002a33440b8804d1b0a28c200fc01519a2090c02a8cc902e2007c2e881c4802b005466a800519ba039467384e3000a337402a8cc9013a08141048cd319b2091405986b081cb00541058cd4802b01546648171000a3374205809d1966005467380e50d4d00566598055199205c40028cdd0816138c0e7801481cb01941088cd2802b1a0400a831e80430ed43bd400580aa3324686800519a2015466480e5048a336401084d7192a04746568209041e33546698cb3039a285a002c11d195a325401080e500aa332402684eb040e08346738cd519a6084c2a88cb303b233640b780050f060a4432a8226823b008426b80e500aa33246418ccd02c6047466c82450a86334208ec0551992320c6668163192a338465582170412084c6738cd50ce23342010cce119ca32ac010832906620cbc1f1840100aa3324026809d02e20eac08e8cad19060d7c6668ce3083612cc3538c130cce128c2d487290a061d1a08ec02106520cc4197840100aa332404e80d70d4e395c0008c3881cb33846728cab0042039419484d7064e0f8c2008055199202745a78b4d02e20eac78580630d86332c66880b509cd0396198811d1cae17f40908cad01ca33546598c768243047431385e10662320c1ae835f199a338466d8ce3094e2e541e680e519a9047602a8cc91a1a0154664809d01a9039602a8cc9013a082c1038209040a339c6688cd919a6137458b81df0c4a1c0a059ce93162d00160028cd5016603761038cd0816701546648245031a001466a816f00ca013404e8021016619243328edb03ce0a8429d80b18416339a002c0b1199602dc05a80650042007c5a78b4d01ba3344273832f06520474200833101ca0154664816f013a23ec30f86251cae3bac09085fd05360a843c08ccd190632b409381e703ca001410d8058824f14ec67c40dd80aa33240b78065009a0274010818d048a02cc32486651db6191414d82a1043613e46728641092a395c47d40b39d723c6406e868d162d02c604e8055199205bc058812900ca11840598cd1048a049c67240b380ca0154664816f009a02cc3c185dd042a339c08e84d71cc2337c2a885250a7d047602a8cc902de0274010801f065e100478580e584860712059c21519ce0ecc6bd40b180aa33240b78065009a18bc29c80b119a2085464e40b18c620484325862d1e320634122866b0372086c2a04055813a00840578ccb00c636e402a8ce70416085c108821519aa33646698cd1196609dc02780b1016633746728d9519be118c1d88ea281670154673820b19aa085466880b3009e02bc665821719b208446698277031a32cc6dc8063013a335c07b8cad137603cc02d8ccd0bee17f42ff82af16b2198c043861d0b861954113829d02fa079c09483af09c102ce0e68cb681630154673821519a20844669818d04163354659821719b202bc66580b301622d3c5a684d709ca33740e78db7023a06ea02ac0e500aa33541038cd1009e02bc6658db900c6295c4de898319ae264c65640e5815e332c02a8cd5041233641028cd304ee081c668818d1b7202740108eeb1d52079c09485251b35015605980b10042007c5a78b4d00aa334412a8cdd09ce0cbc07281c484ab01546688cb3130632b41db81d919ae02bc6658db900c6007c12a81c509ae26ec76c4055839e32cc6dc80af1996018c67283b900aa32b426e8c83199a013c6598f2f0caa285c669820f1bd2336202acdb9009e02bc66580631e5e077c6fb8cdd00aa2bba6fbcdb9009e02bc66580631db617ec01080e100b60cc41934de98aa22c926dcc0af199605b46724db782d602740108277142e04a41d78d9b88c20e1c66f4d958eda0cba6c2ccab19c135ee7308cde89cf139c27685869a5f037472c8c4a9933059c64c4d278b6a07042784d0d82e2339267cc21519cd30ee1d68eda925f073461d43cd8d06336c1e68cdd07521b7449743cd8662129c655855507992e566558cdf172a0e9c1e34a1194220c621e6c6570799330e2f083c69957025404c8caa8dbf0ccc36f4cb7930632b2652c357194932ce04b8093195733346418cac99530d5c04a8ca587562ed2650c6270d060c7202ac61d000a015236ec40319c918560b78c9685a309642c382d1016638f41f445e7874e0b1c1bb431b85920c6a2e8c4d70a8733841068cd300ca081c66a821519ce013404d83ad0aa618542f385428023339c2a983ad0136135c20083230dba3324026816f002233441068cd30f0617742a1c5430ba23392008c16f009a09143618edb1e163c6400881be8d87) (q (ReplayFast.packedGroup 6 0x8fc54a44f3855e355a273ca2504f629aa271cb3f04fa0a2c3c744e18b3a168c4e040c9818a0324012408b82c2022a0e2c5b30389086e017821a80ab073c02a400f8132003a263c09916b913162cd8862875f0ebc4fc44b98716179a188c35706210636135818c895f0ea436f449b83d62372041cea7010512560448c6e88eb00a458844638b66131222dc40318a1053e0a781de83c7051c0f143f78b8e15cc2bd854b09ea17247308bea847b08f426343d18a2a2dca1e6ca8f1542122c54c43a3945630421d0c2b70741022e045896086e30e5c4598e710e790c7e0b48a4a816307ec0584311805a075c64642df866e30a216bc9ef1bf90996132869c8537122c2eb426584ca0c7c4b64265874624f414d896f05be254c24582d712d609941b8429b85be254c1d1893d0622249c14d8485128e0f3432d429b85be254c16b896b07820f4418f896d0b4a0e8c49e84a90d923ca414d88b712621174542891c87a30c7c4b685a516dd0f362e3831f0c7e25b2188c31f12da16242e383111c921dd21d1c3a3063f0b5c18f42b38566286a1d9c5c70df10e8e3c4896c86fb169c5a2821512f50dc65d5891c84cb0b7c4a983c304da09943868b3b1192258a132c2df12a610ac13242fd81920bf41fd42d78e6e0b5a177c2ef07ed0cbe15b839c86230a0447742df85be0c4422d896c863f25ac28e87f086230b7c46c845917490b7e61384af05be061448342df984e12bc15482de85cb177429f42df83021e6216bc64f10ed0b5616a8b1b0a6e2c7a16ac52f0a662c62158cb1d164614b459042a588ea0df417983a2825b02d409642a18b66107214ec4bf0eb50a6e2d28b2a852f09f444b42418c1e0902019c03305ce31b403741b980a206e2149c27d101d09e65ea897084ef27ac13e891e84ab0ea43a2424982c605ea111c2a50b5d02160428223106d091e16a8326848b246448782e31221088e16f808505ba20b2042c82705bd020621c86ab0c4219e431b8319010a02040bd421b869e07b66238ef90f95079e36286190d4507961d88708827736346ba813b1a11078e054812e83bf00fc03c41c588960ac20dfc97d131906e661483b70be1063622e85ab06e1062e12781c1042621ac5f9869a82530c8c4bd4127890a2bca092caf9177a2c1206ec36f0fb61e4a069c57510c903462d980d1031a2802068c0d301a215dc36a89e311b2146c50f40d381a2049c06e85770532034c40984230b3e123c13e894481a703442bb80d301a215dc240846d01ba049c14c82390b1e39e45d886f30a5639d412381b30daa15d427940d38846204a068cbf501ba034c06881250aea2d8c4554125943209f44a740d38b6606e450040d18b66034437a8517108a163c2dd84291075034609380dd026e163c29a8f2902522fd40c58239053206fc21483d10492167c37480d301a2123c25b84b904fa221c45582e5017e185c5ac808703c6049413c41bf831606e62d9818d84fa24e20c5cbf5024e16cc500842907a2287425b885111d104a61448120824f16d42ba8127031626cc4328128831716d40c641278b6a16cc4d480dd0aea269c2148e790dea3ca409389a3031626cc0c6c5170ff1062e2da8b650253266c46c851b1369049e1e8842907de0b6c1718e6b1365048613f88e881bb16b44ac85ad04fa288a059c3ab02e61872058c04100f63924233401d872e0dfa00ac0971db5004604c86e6801b063c34d4005800a0374672400599c232540598cdd01620014668801d195a0734659812119a6004466d802f069603945da88cb0bee17fc033800d09ae3abc35f865519be0c4463581b9041e3364108824519ce335c664856101e60a5c24d40118242334c6708c9501663374058800519a2007465681cd1966012c16580151db6019c66f820f19b20844673812709ae00444658331056d049e0028cd109ba1ca200ac12119a633840598cdd01620054194820f064e336410880108243338464a80b319ba02c40028cd1003a32b40e68cb30096019450b8edb09ae17ec0728cdb05960ca400ac01d195a02c40028cd106620052072c02f06963232059cce101620014668801d195a0734659833f0752137c2f74005800a085467380b119c2154c10c801d195a15740ec83571061001610a8ce7016233842a983ad041a334c032821319b232cc00e8cad06620394667818f0242184c66e8ce5003a32b4025800502e6329430e80270d1e02ca090c01d195a076405840e580ca012c01681d303da062c02c85f70bfe2d6432a860d0c8a039411082930a62187206ec0dd19ad02c60588cd481bb1d740b88cc88163037409084dd01610486090820b19ce081c668820519a6361410480651dd2336478c8a570ec63392090c01d195a074406e411d85922162059c02505960b4c66d8cdf06922b4200ecc83199a0074673821719b205941088cd300ca082c66a821519a2073c0278cb319c21554592864d1926187200ec0050166135c26e84db19a233741068cd319c232ac1d6854f023a333c01d818f004a0b0c16582d3003a336c66f833115bd047605984d709b63374670854f075a32ac26e8cd1041a334c6418ccd003a0cc41af8ce3094e0f2c34b8655040e33540ea80e583da088a00ec01d00bd02ce6708c810166337419e854f19560edc6418ccd16ba1a4c76a86dd063902ce00280b301ca) (ReplayFast.packedGroup 6 0x2e4c0c780b5001e081c43e820d042608542ae8243031a069443585ef099a0bc417c82fb119e2f3c5f7809d002a042407e8261015e15e40d98ae700ca153c2aa8b7b1b7635346ed808f0bb901960d9809d010e01946aa809702de0594616808f19f5025e0d9817d1bb1021e0d98175013a15740b5814b093e04c42308087012e01fc1e586930d223b541bd80d91aa2353c16483af0c160e3467540d981b205bc2038dee812f03540d98d511a9e014403389230592019c6a68ce909b607da043c1b30c3e189c1bd85e119120f2c0478cf719de33f432e8cf4802b063c007887d031a0854103855d034a233c04e803b099a2e4c109886b179e083417d82f90bde090c05a836106ba0cc40bc8169010e047400a82191b22025c69440158a620b54099813b059216bc00a413b9c5a15446f041339bba1544713411d82d202745e782430662040c0618d530e7a1c1c06a861f1d52047416a8dfd080e34bc09d824c823b05ac702408790d62f3c2ae836106ba04cc04380c309c5021e1ae8361026602740c682430aba0cc401d81ab09c607ac0d98169026e056423e816b010e019408e805109b637ac70e8d9701360abc74a417981520892091c2af1ab9021e0b4826f02f218dc3198eb901aa356469f8d31010e048a0bcc09902f612940bc86c5180909be6be8d8b0aaa05aa126cd751c26048c6e140d1927e22ac4b940b7885210cc422400f831e17441ae80b506c2063c56a82150426081c10684d7066200ec5c984cd05f2233c2f784ef016e06cc00780d10a9e047408480fd0af22b9c0328dd302fb35540b28df280cb01940338dc482cb05bc026809b0d5234141c68e0281a306cc70e8d6f1b9638a47188deb02de0134032831b013617c2007c35d0bde06cc26684ef168a0bec17c84c90aba21ac1b082a109ae0b6c198800f01a2052c39e817d093e05941378de31bb6093467e426f8aaa09ba0b2c49f0e7a153c0b2826f99121a4c311852308521eac14089fc82cb127c13781651a6509be0848dcf080e350a0bec1b30aba09bc0b5414b818615e44bf816b0a62052c2e740d18b5a157415084d702fa25fc0b580d10aaa153c2508dec81a30344575417d8366157439e817d04df15542a78de31bb62dec126cddf1a9a019c164816f03ed05f60b5884715e21ec4143817d030a1c1a007c35d168a0bec2ae8361054205d400782198e0e05aa0d9c3a9075a0e9c7114165809a101c6c38d7d0a7e2f2208ec11d1b2e363c6c48d811b1634e41d680670636026c0288c8e823b05941d6811d1ad235746b380670636014442a411d875a02640268163023a38846e087830a4a0b9208ec163009a02640d98e151b7e047464b41b3809a06cc3068dc48367058c026809900ca325c64c8ed5063638ba0b2c0991c3a35bc6e58e291c6205940268065075217c418d41338a6215542a7800f1bd502de05a818f007602bc06181ab03be1982057c0af0af1003e2aa854f1a9a003c6ef40b586c20d740c7803b0366033c078821301ee02d405b820710fa0ae410a855d06f2133417d813317022f8c383816b0a6214541578dd10a9e3752099c2db099a0bec5c084ef0b1e16b4099817d13ae265c53c8a7514fa08e438585d50c5609320bec51d14be29644558a7a8267208c3fb8821102e207c40c882508521fec2978e1c816f06bc06f88ce816b134c0c6887c812f05d40b48e171ad635dc04f8139016a342c4548de5055e025c0bc86351d52048c1068dc6816b063c09982af040e3792057c331016a02bc68a835d1a4a0d846948407041a081c1098d1d1a3e085469180651a5605bc1db8acd012e34640848d20816b063c01d81af119e02d405b82f9099a05f43c680af06c20d745c9821915ce198210ccbdf022a161c1098257040e21f41be82bf04dd05f63c68175015e0d8401d817d04320a3c112cb93031e06bc08a84cd05f213e44678257016e161c2e4837f00d508660be8243015e086410981eb1ab6375c0ce81fb1a0d0866057821504320d841ae818f0b56233c1068213013a175a0bec0af06c20d74198820d040e084c43e8ad5042a135c150855d0bce08940be8d5b013e175a112cd6d1b9238d4713809f00ca101c53983b51c6d05f61578165012e07ac0ba8551044a194c32a85c302f205f409b8131115a0afc39f874114be29647978425076e38922f3cd491bca37746f38c7d080e179a2ebcd5b1bae382c70c8dbd1c2e058c04b83b700ca101c35340159aca35046a48d5b1ada0144305806502ca0edc76a8014815f063c01d80af0bad04ce09c803102661b62306c06710aa0c6a2f7c2cd05f20e022f3c3b7194117760b78b40815b02b432f81ae8baf233c0d745d1807606ba2d7c4071a5d16ae01d83788b532c0c56c844684d709ac2d588cc87370e6c3e2459f808206ba2c1c28104fa1de20b5cacf16162bc42128ae082d305ac0b4816302de35c20b5c58302c205ac69a458398e634b223ac05908ea00ac0024575880a0c7a2b0c09303b227143a4454392b2123c49c4541890e121454b4435886a10cc44f42d59c6a15446f2415782ae25a446242b185aa0ac229fc06500c233c229dc403080a356229cc50b102d09be13781148a6f2cdc54a4535996203dc69c45339cca2b62288c9c30a2114c62988d7f0aa2364a298c5550a9e360a28acdf11b9a154c6fa44f98b06))) (q (ReplayFast.packedGroup 6 0x98e081836a837b0d74011897a815b037c2da82630046045c0de80ac8607037c1318023055a2f7408b42e58f5e1ea2167c80b05021d5208ec48d05e60c0a05ccbef004a04741f18e9b017109ce14589168037012425f85b500362fe45c68bef03820c6c0128e3d01923a6c139401b809212fc2da858b00360c24167845f085e0b2c4bd8023055a197c3368015049e045a099c13305161e72006c4bf0b6a162c5e78411001a25ea0c5c0e30b6a21d40c5826685ab09ec14188ea8433086417282d50fda142c27342d589fa145c41e421985ca086439b80ff0a2e142c2e9895a84c30f4416a83d104c220b207fc0ff04fa0a243e440ff8fba09fc3e3408381fe020a18dc58d1765003e0078366861711b42e6858680ef01dc12f43078b6a302c1b482ad064216d413384e501be0fa2172cc1b04310b8e5e08ad285a320e4216883a857301ac12881bc856707f42cf81fe855f1d5c140880e843308642dc82bb0a2e143c149426f86462c9a126c23f182d089622c89848433086444d895e843314742dc880904fa0aea0bec92102fa1da4140822502fb23dc13782b3049a086421180c7102605f4147c57d0dfd08661578e790de6390415c821905320a3c61189f112290ae64bc89f1133639e43798e411332281c13f852b0fa621fa126c2b313ee09bc47b824d055e086414c8bb10a5609fc13e87d310e1086610c89e48567060c47b42af83ba1c3a150c3cd090e123c548426f85a209f4288891884c3142c554424d91aa09f44bc41dd83ba2cc2122c27d0ff908e611c8245071a0e2c67f42459bf20e4468042399a0638041c78dfa82fb120445683f907fe0f741ed813502f907762e386f903b905f60be830a84471e7c159879a83bb0774122420f92360a2c3d141dd83ba083c23b82a0841f08e4126822304de083c1304223844609161268238844723dc11181dd11ee08e40c1842f08be11dc1838e5b18fe09f412242a38b621522130c26104710a3e13e891684df09bc4ec80c484df031411c81dd0b12171c13d828113161e5211cc2b913ca08644f641dd84ae077411c820f049a077411c8225041f171c724856904562344108820f0939095e12b826184fe09f44384257910a0a2446f4239818a16240ee85c71c9208e4126c27d16e108e62e385891c9208963bf828b11bd080603a820083bb07744ec826f04c207745db8225051e0b8c38a422593c20b8c4f441dd849a0894157825711ea077411c8a9f09fa2a7211cc1dd04722a3427e8a8884730f4c16a8abb156a12dc172852b09b20a8c3e9899f114e08e45a386fc85cb12dc1b78bc30dae158c4cf82390b4218f216ac51709fa20ba0eeca9b150e2aac0ee8aa90a8a0b920eec36f07a62abc25d8593063614ac151899d047216fc2f6852903ba0b5218dc36f0a4e1b5c2b1863d04722672172c27f05ab1f4c4504257855e089412b88f504f6293c27e8a4884af095c157c22513ca27b427e88f513cd089612682d5122a031411282e505c60abc16a42e386de0b8c4d884230d961a842f68acb17850b9616a82df84fa0992112c22505ab27944f585130ff90b464f289eb0a1e27b215cc9d911ed0abe13e89108543171c359426f84de276a147c27b1485098613089dc84df09ec51f426184f6290212bc27b148d09364ed827d121d089613e89188433145c3fe4207858a0b9a0e3c1c7166507de23988a4836f0ea418c41b39b6a137c708406580ca357a0ccc075040501fe03f8056832f059c0bd418d80ca35720bec04715ad05e60bc817d1626146455a417d8a1a140455741799066217427f886082df05bc4ed83c113d505be1de83c313e505a6261818f09a1059601c805e8297042c25840b5816a13ac2ab413b8de21cf2099c9370a862512098c1311a06026c6794131811a023c6e840b5804602d45298131064e031422684d28263042408782130386081c16c8828818b03145718aff155a148442d40c5818a2afc63c8868818b2bf457f8513106502d61ae82cb06520d7401e8023059602d427681b7064e0f5c2218131018a04cc0cc80248267084c4354131816a2834507830a816b283c186408786ba017a011c03b001e017a00ac25901c602bc168400f802a033c007818f010e21f41098023021e02d2091c5b7083a13dc2be85850239008e011818f002a033c0078e550f49036628580d88047063c043887d0076084c00a80cf001e2e4c05a87a50af6008c1b1411d87c22e8a010c06300410196032840b080a3832032ce0f080e386a00ac00f031e0054032818f007621f406f81af10961e9200ac00f031e021c43e8213002a040c05a4015810e21f40c6818f042a084c1038559001e02d40848269021e1e942c083fb023a04c400a8d111a260abc687401580a6003c2ac8087031e081c43e818d007606bc10980b504d2043c3d2858107f60854084811d0262065c2bd825709922e4c00a85510266048c1f684f31a6d048e091853482672b744208ae0802b0cc46a58d4507da00d46178d47002a0b1433d85c105d504c60988a6f103a147453641318262142c53c852d14e904c6410852d103d04766b78d631a7635846a68d17055e0fb452a853914b50366516827d12c902d65f487a4815f17242c3809787ce0f940124087801e063c032c03b035e12fc3d240159a9a351c16f8d44801f0d841ae83310076) (q (ReplayFast.packedGroup 6 0x367a108c2a1079a15045534029805600a400241f7956e0842093c2d703ee0ce465e4125824e0492108cb51158108061de8ac6824b2ba4586848f0249049e5de8127024907de4e38333197107065588abc81970c1406581f6825704ac01241ab88be36b20cecb29040506665948cb482f30704495842d125903fe0cc82050401034613081788173165427040af813202ba05bc09104a902b626080ac8023059c00840af87521b8200ac8bd113a10d421b88ae801f0b94219842d0f4d003646c800d01a209f466285030a3a20f2006c8d9001a00540078219024630c425f853701722a8c0578b6511c60bc42c882db016e06740d5893304fa27f205bc0150432003c09184bf0a6e02e45518b6511c60bc42c882db1862147405b821104fa203440387ff100603fc40242118fce09943f587e30fd203fe1b785ea801f236407f851d001d06ae2f981aa83d307a44ea890883d309ec47c41e185aa273c13e890280f707ec03d40b983d2236405c828103c214743ee41e9851609f40f0851d0e9d078646c84e2838703f425a41c1886610a449c41ab935a0fba0cec5950b2e26aa0cdc77305161e5a091c323097e2a0c09140c988aa0fe422a82ef0191064e4768904831709f414189d082d30a542094151841a0aca099cb8f05c504a6441849b10da21ba091c5b3025103ce13e89e6801f003c43c827f11e1005646c8ba901e6005413e89ea81e7148428d829281db09cc3cf401b897e2fe47358b8d0382006a056c2f31cd500360068563015a03b4079827b0fba147447840f38fbe147448440ed85062f6a06fc041008a057a06cc4bf12f60b2c5c6405d87ae162c02e40d1974e036205cc74d0a3a1dda056c2a30019017611e88e300370bd418d40158a3a0912007c2891129003646c8219001a005400d800f0d760bec2278835091a034c2c2836b004603ac5c8401b843200544338c3117f20dfa00ac00d11b2005400d850b0a3a2594007828b0f7a08945dd401b8036086425f80150a3a236473582db00ba0344499405d8432283c00a851d11b2006c5e3800d00ba116405c8269015a037c1348b6681bf2364214828314bd02b610c84bf1cd6283c02482f10b6a06f428e858b055a30041e78b670b761bd479488c680bb005410c84bf1cd60b6c28e88d9003614845458a9311562b0200dc00d0432038c224826f097e16d42c58a0f1cd6012406f8b3702460c945f78025031602b4128821709e1005646c805d01b2005446c805d001e0034112801a816f1f9413e880080bb02dc10c88e305e201740248bef097e003405c85b5038613c422c84b301e6085c13340b9801a116410c88e305e201245f784bf01722cdc05685368173238c178804917de12fc05c81aa816f236405b826901d9037e25f8e6b009216d47448193035605a46938b8d042e1df205bc05d043212fc735804911b22ea42da8133166e037c18482cb12f6008c46c8ba9001a08642c58151016e061412d82bc82a32ea429980b7030211f42e78899022307ec38b40df809208641798bef004a037c21180ac81bf012410c82f317de16d401280df049a008c25f800d11b2162c18181510222061405b415188f604042584133897e39ac02485b51d12064c1bc40ed816e2ea205cc5b50382349c10b825e816f0a0c1c7851b1041005614180b8801b23640068015016d03663f785030fe502e64108503103902de46c800d00ee140c41e407785261fca00dc2af0a060b3a00ac51d01b1003e00785b9160220c42858ab2801f148428d850910bd003610c800d001e0bec00d845506d5003e46c8219001a003c0578015097e16d403b81bd09a102be567851d012f02dc168407784322364006801505fe0bc45f781c300ee162c2da897b097e13c41fb84e5001e2d9410b830704be307404b826901da03cc0d3828d0f0a055a03bc58b0b6a25ec25f84f107ee13940078211042e066c057830680bb283c10c401b897e111c2da805d004625ec2788321042e2fbc03b401591c60862007c4bf0b6a0c8c4bd81c1001e224c467400f801e111a006c219097e16d412b8b3709a239ac006801517f20c045c6831b004617241c282b8802b16e4006845f085e095c10c84bf09a206a47358b370b6a162c05c82f30596006c4bd8023055a1bb400a824f04b204640a8884c817316e4006845f085e086425f82571cd613440d488d917522cdc2da858b171a00941848bef004602bc1568c0117ba392c5f28175048e284c099828b0445003612b8219001a162c25f84d103522fe41eb8c0111ca39ac180838500d616d410b821309e1003612b8219097e13440d48e6b166e162c071800d0846048c192802517de062c05c80ac801b038c12b8219097e13440d48e6b166e16d42c5800d02460c940128bef03160c0c05cc251042e2f2a006c0e304ae086425f84d1035239ac59b81eb0b16090c2dc83af021e041c086800d0afa07bc0f4821d033a23840f0832503f607e41bd88d10171003625f84d1035239ac59b858b179e0034012824f08c50ebe0718257043212fc26881a90b6a31741d7857f11190ebe10c84bf04ae13440d48e6b166e162c5e7800d004a161416588a2871f205428e8a4c84b3093c12c8116863712fc182831a86ff12fc2da81c317190dee024886706110de60d5816911222e3212bc0ff0a42095a194c2fb1731) (ReplayFast.packedGroup 6 0x18042f08dab0cce36ba052c0071b4a00540638105196a00bc0808d79012203bc69e845f0802108c05d809300ae17dc2fc87cf0b82036c3238013014a031426489d305d60e241f886051b561bec71f81ee812700540038da5060e36aa00acdad018e051c4a180071b4a36b40b28cb5069e00540638147005e10bc0be8243022a08fc071889104ba09bc096881b1606082469e8d730262262426a40159b5a031c0a3894d018e001c0a381651b4a36b465a834f005e0a0c144828b002a1964676848d03f6368404980570bfe19545e68220828f36bc3c58146829f059465a41478b7236b40038da5028e35e425182a305b20cb46d3414781fa03a465a8d3d069e10141684007808e051c6d38007029e36b46d784030355053e0828cb5020235e40778d3d028e369c05bcdab186602da003c1471b4e10040038105196a04040778d7905e634f2076c1011af1001e2008239028e369c0638dad064232d41a1814f07120c8c72b8dab0752001c6bc80ed0d06180424a881b19d903b611c81471b4e011c0638c4b063236a41618a150432130c07682f6800f0ea41a180af0d263b542fd80070631053e0a38da70686031c61282cd1b520bc46258ced0cfe053c3e2814d0b8635e409b8d7302c21b146d54239828e369c06380a70152399469e8d73071208e4200831f0c4e395c2f083031b5a0c8c65a80fd1af202bc6d5432392ee36aa181c0a71a7a08e420081471b4e04040828d79196a0bce05b8daa8473029c69e81471b4e011c11c8dad020a32d41a28c3305a108e620381ab85a20d0c1794147808e031c6038c090cfa051c56c80ab0d1612fc5228bdd0b4e10bc0d54147818e011c1658309180e302472440ed8152051c2d440c79b560c0c6d6823906460ce406380ec867336ac1818337861a36b2191c34706aa369465a8321808e017a18dc31308310bee17d8315880636ba17dc9770bb20c5217bcd7301d20c7c69e423986620c0c6d68dab07d6031c17b843f0f16077c67682fb063617642fe8495196a0d7407e88bb1af2129c11c431b88020c5621c830d894236ba17dcdab018e10fc0ef8ced011e1e2c1eb83311b5a0fac6d3836306d20ea417d80fd01d635e469e81c5094e0694638854d0c420c5217bc0c706620c0c6d68dab07d60c346d3836306d20ea417b82fb0f8a03f40758ced1af234f404784a7080e31c457288450c42144c18ac69307950c3618185c5018e0c0c6d68dab061a0dac45d80fd1af2129c11c847f1cc20e7211cc73d1cc608e40068ac4861b031c1818dab05ee1f141ae8ced066232d424a85fd0bb236b41f5830b9b5e1284006843c86071154185838908860c0a185cdab07ea369418383eb0886041465a802f088a17e42e0820705ce369c16382b71b510c1e1a5810519690c0e1fa8da51b560fac1818da7020a0adc65a8da9069600bc17fc44507160b1c17f430387ea36946d583eb06660b14063810503be32d4676802f088a0e4417fc9bf0bf10bce02f8cb485e30d0c1b9849485df03f46bc42e5811e0f2403742e381ea34f215ec3ab1b5d00ce1c8803280e31f5403842b587222efc36642a5874e36a213acc071812173a0edc40701d634f20a1c1430dc9069e1c4838d16fa36a20c6c0e91a79001e00387ca8003012c349868f0bf60044000805682bb36ac19e8da682af03e469e412b82ae1ce207fc4270629030e5a4897081070af4035c57b1696009474d85c9015a134473582f900d6119c00e8b290abe094c155855504ea1ed4145894880d7017c2e48387010601aa039c1db0439009603a848300e62224012815d01fe069c095402593f60bcc061802482570ad4152812a80cb01940c642a388060a8a16bc48b132a1312151c33508b619fc2ec843a83430a8c43d419f83420b5c0cf88fd10f50b5e42e819f11850b5625f85a7171a08541938b4485a3244c13e89de84ab0cfc014c02900ad003e0078254859f2f4c3fa41bd837a238a15ec58b1c8d08461d3838b0cd107063e7867908160ed45308a6280cb14ec03240518096014465d411d8a9607041088e08804b2cdc01281a902390ae62438e731cdd08fe2db823e855f11e422842ad891612a446b8b5284c309843ac42a3916202f43b0423f847e307a150c58311e60a2c3c8427f852e21ec13f88f2852f0a2414b429387860a4a100c957167a24d20f7c1ef1616080455f411581c631a40b2811483272ca41d2418b8316064a14dc48b11a5048644781208173100405c40d381a639ea00dcc31003506e619b81b8852b172418542938b360a6a058c82b0161056e0ad8f1302bd0a46148850f0fad0a463e8851d11810a1e10b82be84e717241ec8c0084df05fc1348c6882430484439426782e20e8a130c5130f85097e08484b484b728844ff8425141101ee4218adb0a262b82020c04100f509664088a390a2628a212bcb8915b5025e04b88571092109442142558f6e1eb421287b284a3296c14387ac844b08944c08990849f109c3d6424d89ba136c6d94225944629a414889b6837f26bc0df829912fa27220f7ce390449076e0b0816303b63a3c0f7422384460d641a68353197d088e111834906a2331a112cabf15020f0455241f7844a32d20e0c1f70381091e12384dd09be37fa123cda709b636c2112cda7067e36aa111ce1f06ae330210cc047061907ce6cc8ced03e6)))) (q (q (ReplayFast.packedGroup 6 0x2ebc35140878806102c0ab8dac800f001c642800705960c9c6d58cb5012a000468d802b093e0cc41ad80570b8a18042f08053075a1a646d88547001a082c6d08bcd0aaa21a2029c3cb1912153c017cda1041636c2003c0071b4a127c6d5802f1b5e0eac029810b1969014e22280210c0236a42f086570cd100be0038da5093e36ac6bc802f196a00846d48459056d00be1af82b702ae36946d58da907160e9c0338099093e000468d804d02c61b6c676813b026e1aba010c4451e6a0842003c4b3030a06046d28dad0002346c1f685c5001a0942000c00101c602ac0038da5004234f40538dab014a00bc0758cb50202021a017c47901d212d2010cdab00a632d401780a91ae600846d380071b4a301c60480ed088a0eb42fb8db10f9e13a4200831e80a700040558104805f001c6d280ab1b5a00bc198834f029d00be06780e3000200bc0298cb500720abc06640538156014a017cdaf005e35cc0558dad0002127c20285750c4e395c2f185fd08720fac06a80e3092a021e5838cec805f1c0405584b3000100860038da5015636b4000849f066a00841f5802f1a7a31c43558041838236ba017c0010042001c05588bb07d636946d6833501c6127c0748b5f1af235cc0758cb5005e024402b85f90bfa17042e1820701160e24049402181c600846768087008234f2043c001015636b40038da5066a0c4c203808705a204641b240878156033c18d40219b5602ac6d680071b4a0cd40718001093e0ea4052808f01da0f1c65a869301d63b546278d3c800f02ac0718001000e0e6c2388ced010e369c6d58daf0966023c0f180e91ae6008469e40ef868236b2003cdab010e369c0558dad01c60ea419d80070d261a3c2fd812d1b5203bc6768495196a03ac07e8d3d1af2101c0b1800281df0e5c0ef4007810e369c08a8007015636b419d83a90002127c0778cb5012a0f1c1c48369184903be05581c30001001e0558dad06760ea407182cd1b5204b434980ef196a092c07e82ed1af21f1400380ae81df000424f809501de001c1e3412d815636b419d8ed5062a312a08ac3eb1b4e04540968cb5015636b419d82fa825b369c0558dad067600040ed82d1023303f43834115815600045ba84b2810f02ac0008087196a041607e84b2810f36ac0438ced034e04060558dad06aa125430085e10112000424f82bd078d021e0558dad01c636ac0438cb5012a0d5407786930bf631d402d8d9908ce2f32043c047010d03be0718dab03be02ac6d68001093e02541aa80da802b3024198835d196a025406d86930bf6005402d40ab81c600046038c090202045407781051b4a011c1fa82cb15b219f461280ab08f60e841ea84bf148904166d58105196a0af407641158002038c0ef847b04e904060008105196a127c6d380ef1b5607dc1d4809501da36941fa810107120f1c01f8692820303b46d2809501c6000424f87c5184a33b416684951b5218041c68cc281df116400040ed81c6000424f80a5088a3cd433440e38002301c604846e81b70e241cb82a5078d035e04484950bfa031e6d785c3032d02de6d58cb506aa07dc20a8dac8163125404486e2814705e41004041814e2c1a003c38d19d9000e33c87cf0632004c06b40019b5e02dc6d68dab000e0cc425083ab000204dc0018d3d01d632d404a80a31af2059c62386cf0c6e18ec2fd85e1092a31d41e38ced1b320e240208bcc81470634001c001026e36ac1d580b71b5a1284003833102e210140518cb5018e1f3c06d80d71af2000c0f640a3800204dc6d580a31b4a001c198835d1b4e02c417740019b560eac05b8dad0942001c0008d7901d234f406d80d5018f101419880c681b710140b887cf0d7e15d424b8d7308c2078a063c095075612842fb868f0d56016c1e5851d087500066d580b70146369400380011b5a34f4202817509420cc408c835d1b4e10640e088450d5610ec347851d0ccd00066d58099075602dc6d684a101463694003833101d632d40258001078e0e243e28ced00c2125400885f68003026400040a3816e36b46d58007066236bc25083ab01b635e40518d3d01d632d4222821b0c0204dc2f080a50cd1028e0b380990756128420280c7092e11840718d73014615d409e8627026e178405283c681c702a40978137029a0ad467640c78132176c2f286950c760f1c063824881b736ac6d783ab016e36b425080e91a7a101406d81711ae6078c230849701fa1b0465a85fb0889036e6d780b71b5a36ac0748d3d0aea395c2fe844501ab03f465a405380a6046205bcdab000e040408280ef1af232d469e80b71b4e0d6c6d28daf088a18042f085fd0b86026425283ab049219a4063c137014902de0808d7901de34f408280b7196900fe65a8c090bf600fa058c099094a07043198248814b0e241c8809383be33b201fc49500b633b400acbcd0162072a003c01501da005406380a501de34f40b18093089a041465a80071b4a00bc0258423017630246d58307088a0b442fb85f90f9e170406d803f03be2c1c59a8389013a35cc06a80630b46038c6d483990d65038e30882c709722bdc17482e70ad612dc1e98e6f0476222a06dcda51b56050c67640a5802a041465a8093000e369409b8dab014a1b9467640a5981205543594093802a001c6d28101020a35e465a80a50a9a024c017809100ae) (q (ReplayFast.packedGroup 6 0x36ba007c02b0f963be45964009826e036c3e24007871636aa001c00f1af236ac04c80011a3636bc0b384a5053e000c6d280070c6e18cc2fd8009088a32d40098da706be0ada009c0031b4a18dc2fd8445196a3b546d78087095d003e0038dab001e03d469e80031b4a32d422285ff0caa17ec04a804b002636845e68555044e0a142b04013857a08241028da30c2a367a007c10b000d002620080031b4a001c33c87cf095e369c0528dae8007001c0008d1b003a33b400180a91b4e36ac009808f027e35e40858cb503ee00a42fb80f5008234f2003c001005e33b400b80370066001c6d2839706ba024a003c007026e005c0048d731b5e05b40008d1b014236b435186170f9e315469e8dab03ce0242003c033005e33b400b80371b5e00246b98dad0002346c03c83970fb236ac6d2834709420fb40188439087a100420285b9000e34f400780f1027235e2018c0011a36028435686ab099e1f3c3518c55027200c2019c02f19da005c01b8daf1b5a000468d8da7080600cc03c8389072e36ac6d284af0f42310a019cdaf1b5a369c0008d1b001235cc050802f19da04dc045801d1b49005e6d780171b5500c60488d3c802311146d5400b81e232d2004cdaf1b5600bc6768dad006601440a48d79006200246d283970701002604c84a102ce05ec31b861b0c66000468d86a30012002c0084051806600bc6768dab002e36b425080011a361cf41cb83991b4a1f641f684ad0f5100ce6d5802f19da04dc00b873d073209d200bccb5012a005a018c4a30002346c16182cd05a636946d383ed066a100c040402f8002346c0a28012803f000468d813f0025005e65a8dad1b560d540008d1b0056015c30085e109420eac02940138026007c024802f196a005c6d08bcd0cee07ac0554017805e000468d8017013e34f40098031066207dc05b82cb064d00c60178cb50026007c02480011a36005c004809d1b56023c01880b1092a0e342fd8da9142a06446d78d9f075608246d18173192d00be6d5802f1b56004c00f8049002e000468d809f1a7a017c1ae8da706c236b407880c71af1007e0348d99003e07cc0fa82051b41007e6d580011a3600c4009801f007a005c04f8d3d00be03c41b08d791b5a129c0678704803f014465a80011a36005c04f8d3d014235cc6d580690cb20d546d680f50255005e0098dab0002346c01880171b5a007c166803300de32d405884950cb20e242fc84cf01820fac059805100920da418440b38002346c0188dab0026005c6d6801f006601bc65a8657016102ae0f88a051b3d01460348051040a07ca037c013190a01ba049c2cd14ba398a048c0f11af101be6d58017066e01bc017c54f0aaa00ba037cdab1b4e0ea400980171b5a007c019808f0002346c01883cb0d261b1c3484061861a0f1a019c33b0126369a00fc0171b5a004c6d5808f0002346c0188da9071a01bc303861b0182007c65a80330662092a019c0130002346c0188dab1b5a36a41c6801f196a023c03786090bc20e9c1e384250ea232146d3401f86aa02c200bcdab0002346c0188017196a007c6d4838d06ae02c200fc017196a004c6d5808f0002346c0188069000602a46d381f704aa024432c40178846004c16d8dab011e000468d803d06c2042c6bc80f91a7a007c6d380171b520b34019816300621b6c538838914a100ce0598daa802f0ea4026808f006201841c682c900de1b4430386030c363ae400b8611017e30ac11b83770812103425e8566803f004c0858d7901f234f40b18dab0002346c0668daf015212946d4838d0db5004e6d58da5069236ac6d286cd0c0618443728cb50722000468d803100d203546d6801307d6007c6d3835f019a001c15b82d11b520e7c57b8a7f090a36ba00fc6cd0c0e19cc76a839101560b1400f84fb05d1004e36686070c36023c01880330026030206ac6cd0c0e186c04783ed0d46004c01940c7811e129c26380c70d29033e0b38dae81570ea405540cd811e000468d803106be10546d78d3d014a027c30f8ef5099e1b3403780c11b4a0e241f5803d0d7902ce2528dae815f042c6bc40ab87220ccc17240a986b60ada052c0011a36100420a88531a79014665a8d991b4226245e2401d872e1f1413a84770039000e200806100060cc41ad83611b4e32d40288dab012a12541d485f70cf20c7412380ab1b5d000e16684010002346c0018093082a36bc69e81711822187c72b8ef50bfa125465a803d021635e42218a65146d000e6d580a5196a110c00140a5814a36bc05780a91af102be0008d1b027e129406b40a98802369c052808f0002346c0188057075217dc33c8319002602a417140ab842e02cc6d140a992ee029e72b8a631b5d000e4598ced014a0b346d383a90802000468d803d06120e240018dad083203c46bc8a37083e02ba001c0011a36042c07c8d791a7a28dc0b180030c05029616684011b4e000468d8331067607dc6d6803d06e2042c221830919da35e407c8389146e34f43038eb91855024e6d7809306620b3415b80a71cc611842358dab0802000468d83ab015234f413383c5094a02946bc8ced02921f12054c3310002105405b8881007a0c22053c331056e10041cb8dab19da023c1d580a51a7a092c05b40a580c2000468d809f02e21a9a049c331059a1db415b40918bf2133c375408b88b6) (ReplayFast.packedGroup 6 0x26459c8bed03ae01da04ac07f01322ce462483570012135c2a78c5309d631041b38369013a025403f80a117da075c18885f91dea027c5b0802d0bea1d4c622409f8bfa170c03f8107021a03ec5bf8bd7173a28dc09f83c10491027603f8c370133135c04c809d0aa2155464f84eb190e0d140048367013e02860248b92813f076403f883f0b1616245fd802d0bea32443a98b69040607d4148819e813b02640ec807681332d0c2aa807f0b1601dc0ea8b2f0127063c0a881ac812301fc0e881cf1671023e26f8416811b04cc12b408b8b1616242c680a3012e1f040d1813315d901fe006858900fe08ac13f40038b161624001407f8b12162c03f82ba811328f451c852f146901fe13e8258803f10042b781c50896007a030c00d033d010e2c585890349007e07580f700c1004e2c5858901a100260048013134223da004c01300122d5447b40098012236403f8043003e083c009826d0b122f6408e407f80261e24021c01f1571002600f80091572010c4dc80128087004c0ee85a50086238c3b3821501b1010e00f891b0086002600f807f001203cc48d4009802600240ee407f8f12004a00fc8d904ee141c00f405d801a1694044808b005201fc02e408b8b4a16b420b80890a0e1fd2044c0890b4a2f4c2d285ad0a0e105a044c0890b4a09e2044c5a500fe0a5a043c20b050d02065be836280cb019401a824d036501fe39b803e80f3073c04b4035806a24ea037c00d04fd003e17a800e80db0f6c0da4041808204a2008c0110371019e00886a880c301846304063939623fa030c113170501762d2827e80230034008872d0e3e09ec38e401180222684030401180ba004403080630e4e09f439a40639736115c22e826d0f12018c13e806c80c7018c35c86390e4a1c84033872280db018c35c86390e621ccc3978067890a03fc464872880c7018c03384691c761d0a02ec05d00c31cac13e873a80bb162402e8bd90e2101762c48bd90e25015e011800080a729dc1014051801a0a82025c3fd035d010e1418a48808300943b2403f801a2daa01bc59d01722bd201ac27d140500ce509832b044500c62158292805f1efc04d808d195d006e02e801a805706f45074029801a25c200dc5b5003500862c68272803f09143f040098042238c16a82f500110046003827d0039001e480800712aa1cdc090400784ca1fac003851d12ad001e00f894f002200a43f5802b0b4e238c00480070ded00a600f894f0fd600a4471802b8a0e2542014c01f129e1fac17c851f122d0046090801f129e00a400889248053007c4a780d3122e0efc01582db088200a2015c01f129e238c4c78950805327c44a289390726037434485430d6a17a41d985650ee2047c00e4021815a0b5200fc5130fd500760068a21002e0072008c47f0021007647482831399005e136822f07750056044806d08e9004e0068920802301ac426400f8982111a005c58b053900264718a0f06fa012435e400786b60df2001c2610f7100060048d7900220e240098da50016001c6d580031b520e3467687c518120b2c021800f196a0cc40008d1b0056025402b85f9099e04dc5738d73014203041f58153061d00460078cb5000e0cc40008d1b005636ac04a80570c0217840018da9074e00440308dac802700446d680070662000468d800f196a00ac0018da907da0bfc6d54011800e0cc40008d1b001e32d4015800b000636a4033835b1b56369404a844500420e2c16389d30bee180430885e115ee2b442898daf091232a2003c00f196a004c6d283511b5e00540098da5001e32d40058007014a395c2fe8010800f004c6d280031b52001c00a80010026346c6d28dad07da003c08b80e1000636a46d783b1058e32d401580091af20b9c33785df0c2218041ba81e5092a11846b98ac319d900566d580031b52004c6d282c7001e32d404a834b088a00841c589d30bee132430881dd15ee15046d7401380160b2c24c8dab0002346c0078cb50056002c0018da9074e02541ab805705a218042f080131a7a105419b80528027003c65a83570002346c015809500ae17dc3e78c1102e236ba007c00b190a003c6d68dab000636a40008d1b1b4a00d4163834707160fb417386750bb20c2a007c009015d002e0ae80091af236ac0078013012a002a009c0031b52004c6d38c4b0d0618040048d79001e000468d8be10015004e0048d79001e03d46d383151b59003e6d380091af234f40078013080e042c6d64013801e34f40018da91b4e004c62580091af2042c07740138002346c04f80a70cfd003e69e8da7000636a40008d1b196a00ac00981f7001e312a009cc351a79003e33f86831cae180403f8c108013007c6768009001e012c0cc400f9b5e36ac2528099000636a41d8816700ce000468d81410d5d00266d78dab094a02640018da90762000468d83310012369c0078da5006a0b1c1c58021078e32d4349835f0ce630fc6d6400f8012369c198801f19da36bc6d584a502ce000468d835d196a003c00a801680130cc400f8ced1b5e36ac252809902ce000c6d482c90026369400e8dad080606dc33f8ed50b861a4c00486c48027000c6d482c91b5e36ac252809907620e2c01083c7196a1a4c0098ed5036d0076198801f19da36bc6d584a50132059c1b0803f0c6e1a4c004817a802f04dc3e24013810e))) (q (ReplayFast.packedGroup 6 0xbd414c802100f101a6014807f0306001c1e083eb010618a479480a3024600244a682dd072a0fcc03480bb02fe25a2051c3eb0102028c517408387d6013400386c900fa048c04080a3053501f628f8008806300c41948008809f027400180550052013c0038051030600fa035c08300fa00a402a8007009e000c035884e80fb1cdc03e827b00f502861e0807e809f01245cf807f081e009402740338066002202cc05f00b208d4042409f80be09f403f409d807e026e39b806e809f013c140807a80a709f4029400d801a299a04cc00d15f502260068088812f00345ff4037801a00da04ac00d04f1024e00682ce8123003420b408f801a0962046c00d04b5022e00681ee810f003445f4085801a2822040c00d128101fe006892880fb0034485407b801a23ca03cc00d11b501d6006893480e700345914071801a2b22033c00d147901960068af480c70034587405f801a27d202dc00d14710166006898680af00344ff4055801a25d2029c00d1021013e0068778809b00343fa4049801a0b7c51a404587b2000a021c223001100ee2368002806b0b74004402b805608a40fe817f181d00ae2e5817f022205fc2e585c9026e0aa415f821302b601d41c1802b043a01cc129823100fa09c477e804f0ed605da015c17f0b96172415f815b03f2171c160853d01be15cc02f810302b23c7415980870e6e00ac0d8802f801a0ac2016cb9b051900060008c00804f000411e40238002065200fc2a700ca06fc1128169090a269200ac015051e114a00acbb900a100164f8800380c600144ae80028027049c00440118a0a0022002c00d1295000e001827d0edd000e3c3828b11cd000600a8001021217340088423096a000c03f855b000a162c2b685890b1a0694519816b012e144c0464011802a004407c8015002203dc63040118022000c00a856d0ad2008c00f842100260c9405a84f08047000c03f855b002a162c2c4835f172e0692008c011000601fc2ad8569092600542e6856d0ae215bc6538c4d175a106c2568ca31936322c1dc804d02e2154c04d8125052a0adc198835d00ce0e24040401180060c4c2108b970022329c5d68ca30816136c01a40118626108400a801f06c2043c001807f18ce2e846318c5f18b230dc0b8809b0021007e00a85cd0b1216340a5845e80070054000802d0b1606b4081810f00fe03dc0848023000a00342b685690b1216342b7855f004e069403d82bb0f7613d41ae803b005e12ac00180bd16f2007c03c8b7e807701fc2c5802d002a06b401d874b00a617341ce873d005a005400081090b16040c2e68159003215bc2368134805f005401680230ad215b45be84f4805b000400a810f001a01fc2c58589008600b45fe802f033e08340fe402d805a044c20080430176000400a85cd04be022c07b8b08808700b4002800d002a0d740218045042a0122022c07f0abe16242c683ed008a2b8404c8bec8093044c200807f0abe001400685890b1a303461e8c7b039e155404b8aa3018501162c585890b1a0fb42658ada808701fc2af858b0b1231340218bfc805b0004016801e8087326c63f855509962c52017cc190ada15a42c48c8b09ea023a00fc015021e007a016c423000a0034000801500fe17342c585690b1215bc07b810316ee2dfc0ea885d09962e1c1ae825f083a022a002c01500fe00b40ce8004805b087c00a4005802a2ca400a8001020603dc087802d001200342e685890b1a057c017800500862f445ab8bfd027e093c0894043801a162c2c4819e800b01fc5bb8b7f03ea0012017c009002a162c2b485890b1a15bc46188b103420b845c58b87084e00f433e841d116900b600081090029007e0818b8a8003005403f8c37000200b400f835f0abe317c2aa807f186e00542c5856d0ad216240d2807709ea07540118bf0803f01fc61b80150b121634630801f012e022c0e7805717e1007e00a807f0b16162400f855f034900b6004802d18b60cf462f402d801200b462c834918bd00b600a858b0b1a08b2000c0150b16163462f800100120d2419e8c59045a316a000c07f186e317c016849f002a162c2c4855502360d7c1b08c5b18b20154000802317e2132c0068b14802b0054016c07f0abd009e2e68316802b024c03f858b0b12010c26b8015004e01dc0168b391842300c41f80491dd100b62c4802700ee005402184d7012601fc2c5802d035a0acc0c3802f107e011460a81bb00933abc2fb8afd00b501162aa8076805f009c04e8076804f024c01781d9004d00be03f80930122300a00ac07f0b1602540d68191144e07ac3a58049002a312459c8b61008a30f200ac015012a06443a580490b1606b40f58a27012600bc0e68c1516b63034022c3910696190a017c0150126009e0488b32802b025451381910e96012402280270b1606b40f5807f00ee01c4017809d0b9a0e942c5858d0aaa2da463d80850662016400a85ff0caa28ea038c07f18922ce45b08c3d00e2039204ac04309ae024c03f8095005a312459c8bed180606243778310805b024c04a8077005a02762aa8b42805b024c04a8077005a155460a402d80861624049809500ee026401684d70b16243475785f715fa24ba04cc55517f5025604a8099165e07345f3409983a6071a04ac07f16722fb40e48c028127162c2c481a500fe162c049809500fe) (q (ReplayFast.packedGroup 5 0x40c019400585fa001c1fd80390009001e01e808700021bdc2d38032800b011c0214001807e002c03480830016021c0068081001a015400680050016021c0048065000200dc04d827d000e01e4014807514150036002800b010e026c02d801d010a019c03d800c800b002c00a80090002026c0028087009201bc0108c31013212dc13e808900b100260058009008a1b54028400980de002c04d8087004209f4004801d010a019c0b7800d811201da004c00b009e1bfa000c09b0016021c0048001013209a400680730036009400983cf008a0194007809e804b002c24080508037002c043804f00ca3192009c005004e026c004800d01160324005400d80160014134801b009e011401380030002012c0068d9c801f012425b807f08c9003603080928003002404d8005001612fc618808b001a1234007830500260aac000801b84d2006a000c0450001006e005808700ca381a009c00b000a30c4125400d80160014618821f0012026c00580051862022c155801a8013002c043847f002a0024180832f032609a400940098136002c00a80c4800b0014005800d17f201bc39b805d0016021c0418009005e152c635801500560092002c00500de017439b854a800b003402e806f0e6e020c004800b002a024401780050e6e0124005808700ca38dc015804d06da166403180708057002c0438065009200840358e3304fa0dbc02f400980120242012c0450075003602e806f004200c404c851300a5002e037800b00ba0082005c05100ba09f4006800b017600fc0378183006200740338057011a021404b817f0956017c04a88d3055a1b240488f291cce2e1416d88e301310036018854d04fa023c018807d00a5002e02980310a9a00fc0c1827d001a0074033800b010a02242de400b80de00c42a6827d00ce003404e808f007e060c00e802b0062009402f80950016141c048400b824601b401a82b907e6002c352823304810276018806100fb141c03e8090812b00741e0805e80ab09f402a405d807e0174248408184fa020203ec12300f901a61d98050801701a40054029800e01ec01440879ce211040284073800e0284014406380e60f0403140838306014203fc27d011100ee001803a80c302640d1802100c101de03a82d68023066c004c011001201da032c08700c6121403240098a1a002203dc3c3001101d6215800880db10c4004406b88c20e12001c473000501a61ef8002809f1724001404d85ea01b2018c09d01290086010809d005100862a682bb00d60154027809d00a200fc01480210122141c02640218052060c003807b097e01a403a83d91ce2032c040875f0062) (ReplayFast.packedGroup 3 0x11b2003c00880090a0e00540038003000a0002001c0090022144c0094001800606a447180010596002c18440078022002428980090026283c28380148007001c001869f001900160028040802b00140c54013800a0782008c00503d1003e002812880030df4000400d8dee0002005c967000100260028b6c800f115c0004005802e0002001c8d900021bdc2bb8481005a00040028007000611e4043826b0012002c00085cb173600640d78023031e06442d285a7073607fc10580e70d32007a005c00707361ada004c00105b2034c0008b9b0021001e00083fb010e171437b85a704c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24415 : (runProg 6 (evenMask 217) (s24415,get4 s24415 0) p24415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h87 h90 h93 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5105 u84 84) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5552 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨Z3359,(R (R Z7754 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z306 7),Z5221,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5661,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2393 126),(R Z6620 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3649⟩,⟨⟨(R u76 Z585 76),(R Z5345 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1755,(R Z5832 u117 117),Z1755,Z1755⟩,⟨(R u52 Z2670 52),(R Z6995 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3868⟩,⟨⟨(R u76 Z797 76),(R Z5424 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6128,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2961 121),Z7440,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5124 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u23 23),(R Z5570 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z2241 u111 111),Z6450,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3425,Z7819,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z5252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1579 u23 23),Z5686,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2459,(R Z6688 u104 104),Z2459,Z2459⟩,Z3712⟩,⟨⟨Z615,(R Z5361 u90 90),Z615,Z615⟩,⟨Z1794,(R Z5871 u117 117),Z1794,Z1794⟩,⟨(R u52 Z2686 52),(R (R Z7132 u28 28) u104 104),(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4267 u90 90)⟩,⟨⟨Z877,Z5456,Z877,Z877⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6194 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3033 57),(R Z7578 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4996⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5154 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5588,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2271,Z6506,Z2271,Z2271⟩,Z3503⟩,⟨⟨(R Z462 u12 12),Z5300,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5706,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6859,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3753⟩,⟨⟨(R u30 Z664 30),(R Z5388 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u52 Z1826 52),Z6008,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2849 u23 23),(R Z7233 u104 104),(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z4459⟩,⟨⟨Z958,Z5508,Z958,Z958⟩,⟨Z2044,Z6260,Z2044,Z2044⟩,⟨(R Z3120 u128 128),Z7669,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z5053 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5185 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1390,Z5624,Z1390,Z1390⟩,⟨Z2295,(R Z6554 u28 28),Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u76 Z523 76),(R (R Z5329 u90 90) u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1726,Z5786,Z1726,Z1726⟩,⟨Z2625,(R Z6896 u104 104),Z2625,Z2625⟩,Z3824⟩,⟨⟨(R u7 Z707 7),(R Z5406 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1859,Z6058,Z1859,Z1859⟩,⟨(R u57 Z2939 57),Z7264,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4935⟩,⟨⟨(R Z1044 u23 23),(R Z5524 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2123 121),Z6336,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7718 u104 104),Z3317,Z3317⟩,(R (R Z5076 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5109 u84 84) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5557 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2204,(R Z6412 u28 28),Z2204,Z2204⟩,⟨Z3380,(R (R Z7767 u28 28) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z5225 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5667,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2405,(R Z6636 u104 104),Z2405,Z2405⟩,Z3671⟩,⟨⟨(R u76 Z589 76),(R Z5349 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1760,Z5841,Z1760,Z1760⟩,⟨(R u52 Z2674 52),(R Z7022 u104 104),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5430 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7457,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5128 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1210 87),(R Z5575 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2245,Z6464,Z2245,Z2245⟩,⟨Z3441,Z7829,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),Z5263,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),Z6700,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z625,(R Z5371 u90 90),Z625,Z625⟩,⟨(R (R Z1814 u67 67) u103 103),Z5964,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7163 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4295 u90 90)⟩,⟨⟨Z909,Z5474,Z909,Z909⟩,⟨(R u7 Z1984 7),Z6212,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z7591 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z5014⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5163 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1364 u28 28),Z5593,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2275 76),(R Z6514 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3521⟩,⟨⟨(R u76 Z481 76),Z5305,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1672 1),Z5752,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3759⟩,⟨⟨Z680,(R Z5394 u90 90),Z680,Z680⟩,⟨(R u52 Z1830 52),(R Z6020 u111 111),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u87 Z2860 87),(R Z7243 u104 104),(R u87 Z2860 87),(R u87 Z2860 87)⟩,Z4707⟩,⟨⟨Z973,(R Z5512 u93 93),Z973,Z973⟩,⟨Z2053,(R Z6276 u104 104),Z2053,Z2053⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7681 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5190 u84 84),Z247,Z247⟩,⟨(R u76 Z1426 76),Z5637,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6568 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u76 Z573 76),(R (R Z5333 u90 90) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1735,Z5799,Z1735,Z1735⟩,⟨Z2656,Z6906,Z2656,Z2656⟩,Z3835⟩,⟨⟨(R u7 Z716 7),(R Z5411 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6082 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2949 121),Z7279,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4940 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5528 u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2131,Z6352,Z2131,Z2131⟩,⟨Z3321,(R Z7727 u111 111),Z3321,Z3321⟩,(R (R Z5080 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5113 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5562 u93 93) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨Z3386,Z7781,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R Z5229 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1554,Z5673,Z1554,Z1554⟩,⟨Z2415,(R Z6654 u104 104),Z2415,Z2415⟩,Z3690⟩,⟨⟨(R u76 Z593 76),(R Z5353 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1764,Z5854,Z1764,Z1764⟩,⟨(R u52 Z2678 52),Z7042,(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5436,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R Z7479 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5135 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5580 u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2253,Z6480,Z2253,Z2253⟩,⟨Z3447,Z7839,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),Z5275,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1620 30),(R Z5698 u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6789,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3729⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5378 u90 90) u117 117),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1818,Z5976,Z1818,Z1818⟩,⟨Z2828,Z7181,Z2828,Z2828⟩,(R Z4383 u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5487,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6224 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),(R Z7596 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z5026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5171 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,Z5601,Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R Z6524 u111 111),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3547⟩,⟨⟨Z509,(R (R Z5313 u90 90) u93 93),Z509,Z509⟩,⟨(R u65 Z1695 65),Z5759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6888,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3795⟩,⟨⟨Z691,(R Z5398 u90 90),Z691,Z691⟩,⟨(R u52 Z1834 52),Z6036,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2885 52),(R Z7251 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4909 u84 84)⟩,⟨⟨(R u52 Z980 52),(R Z5516 u93 93),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R (R Z7692 u28 28) u104 104),Z3231,Z3231⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5196 u90 90),Z270,Z270⟩,⟨(R u30 Z1449 30),Z5646,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2377 126),(R Z6584 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3633⟩,⟨⟨(R u76 Z577 76),(R (R Z5337 u90 90) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1741,Z5814,Z1741,Z1741⟩,⟨(R Z2661 u116 116),Z6975,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5415 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z7298,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4945 u90 90)⟩,⟨⟨Z1079,(R Z5534 u93 93),Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6362 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,(R (R Z7736 u28 28) u104 104),Z3328,Z3328⟩,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5118 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R Z5566 u93 93),Z1182,Z1182⟩,⟨(R Z2237 u111 111),Z6434,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3413,(R Z7790 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z343 7),(R Z5234 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1566,Z5680,Z1566,Z1566⟩,⟨Z2425,Z6672,Z2425,Z2425⟩,Z3696⟩,⟨⟨(R u76 Z597 76),(R Z5357 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1787,(R Z5864 u117 117),Z1787,Z1787⟩,⟨(R u52 Z2682 52),(R Z7077 u104 104),(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4177 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5446,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,Z6184,Z1959,Z1959⟩,⟨(R u57 Z3029 57),(R Z7491 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5148 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),(R Z5584 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),(R Z6496 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3472⟩,⟨⟨Z436,Z5289,Z436,Z436⟩,⟨(R Z1653 u94 94),(R Z5702 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2516 57),(R Z6840 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3737⟩,⟨⟨Z653,(R Z5383 u90 90),Z653,Z653⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨Z2837,Z7198,Z2837,Z2837⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R Z938 u23 23),Z5497,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7631 u111 111),Z3071,Z3071⟩,Z5045⟩⟩,⟨⟨⟨Z164,(R Z5178 u84 84),Z164,Z164⟩,⟨Z1381,Z5614,Z1381,Z1381⟩,⟨(R u76 Z2286 76),(R Z6538 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3570⟩,⟨⟨(R Z517 u12 12),(R (R Z5323 u90 90) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1706,Z5774,Z1706,Z1706⟩,⟨(R u52 Z2618 52),Z6892,(R u52 Z2618 52),(R u52 Z2618 52)⟩,Z3806⟩,⟨⟨(R Z701 u94 94),(R Z5402 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u52 Z1838 52),Z6048,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7258,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4919 u84 84)⟩,⟨⟨(R u52 Z989 52),(R Z5520 u93 93),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u121 Z2115 121),Z6308,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7701,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5205 u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1473 u61 61),Z5650,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2386 126),Z6604,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R u76 Z581 76),(R Z5341 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1750,Z5820,Z1750,Z1750⟩,⟨Z2665,(R Z6987 u104 104),Z2665,Z2665⟩,Z3861⟩,⟨⟨(R Z779 u12 12),(R Z5419 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1895,Z6118,Z1895,Z1895⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4950 u90 90)⟩,⟨⟨Z1108,(R Z5546 u93 93),Z1108,Z1108⟩,⟨Z2185,Z6380,Z2185,Z2185⟩,⟨Z3352,(R Z7742 u28 28),Z3352,Z3352⟩,(R Z5095 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5106 u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5554 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z6406,Z2194,Z2194⟩,⟨Z3372,(R Z7755 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z308 7),(R Z5222 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5663,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2394 126),Z6628,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3651⟩,⟨⟨(R u76 Z586 76),(R Z5346 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1757,(R Z5834 u117 117),Z1757,Z1757⟩,⟨(R u52 Z2671 52),(R (R Z6996 u28 28) u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3875⟩,⟨⟨Z800,(R Z5426 u93 93),Z800,Z800⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6130 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2962 121),Z7443,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5125 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u23 23),(R Z5571 u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨Z3427,Z7822,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),Z5253,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,Z5687,Z1586,Z1586⟩,⟨Z2461,(R Z6690 u111 111),Z2461,Z2461⟩,Z3713⟩,⟨⟨Z620,(R Z5362 u90 90),Z620,Z620⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨(R u52 Z2687 52),(R Z7140 u104 104),(R u52 Z2687 52),(R u52 Z2687 52)⟩,(R Z4275 u90 90)⟩,⟨⟨Z879,Z5457,Z879,Z879⟩,⟨(R Z1975 u118 118),(R Z6196 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3034 57),(R Z7588 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4997⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5155 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z5590,Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z6508,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3505⟩,⟨⟨(R u76 Z467 76),Z5301,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1659,Z5731,Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6864 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u30 Z666 30),(R Z5389 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1827,(R Z6010 u104 104),Z1827,Z1827⟩,⟨(R Z2850 u23 23),(R Z7238 u28 28),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4555⟩,⟨⟨(R u87 Z961 87),(R Z5509 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2047,Z6264,Z2047,Z2047⟩,⟨(R Z3121 u116 116),(R Z7673 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z5054⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5186 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1391,Z5625,Z1391,Z1391⟩,⟨Z2310,(R (R Z6558 u28 28) u111 111),Z2310,Z2310⟩,Z3606⟩,⟨⟨(R u76 Z529 76),(R (R Z5330 u90 90) u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1729,Z5793,Z1729,Z1729⟩,⟨Z2632,Z6897,Z2632,Z2632⟩,Z3825⟩,⟨⟨(R u7 Z710 7),(R (R Z5408 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6060,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),Z7271,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4937 u90 90)⟩,⟨⟨(R Z1046 u23 23),(R Z5525 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2125 121),(R Z6340 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z7722,Z3318,Z3318⟩,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5110 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5558 u93 93),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3382,(R Z7777 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),(R Z5226 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5669,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2407,Z6638,Z2407,Z2407⟩,Z3672⟩,⟨⟨(R u76 Z590 76),(R Z5350 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1761,Z5850,Z1761,Z1761⟩,⟨(R u52 Z2675 52),(R Z7027 u104 104),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3883⟩,⟨⟨(R u1 Z817 1),Z5432,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z6154,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7470,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5131 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1212 87),(R (R Z5577 u93 93) u117 117),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2247,Z6468,Z2247,Z2247⟩,⟨Z3443,(R Z7831 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),Z5265,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1608 30),(R Z5694 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6708 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3725⟩,⟨⟨Z632,(R Z5373 u90 90),Z632,Z632⟩,⟨(R Z1815 u67 67),Z5968,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2825,(R Z7166 u104 104),Z2825,Z2825⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5478,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6216 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R (R Z7592 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5167 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5594 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2277 76),(R Z6516 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3524⟩,⟨⟨Z484,(R Z5307 u117 117),Z484,Z484⟩,⟨(R u65 Z1689 65),Z5754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2576 52),Z6885,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3760⟩,⟨⟨Z682,(R Z5395 u90 90),Z682,Z682⟩,⟨Z1831,Z6028,Z1831,Z1831⟩,⟨(R (R Z2872 u103 103) u117 117),Z7244,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u52 Z974 52),(R Z5513 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2055,Z6280,Z2055,Z2055⟩,⟨(R u126 Z3198 126),Z7684,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5191 u84 84),Z267,Z267⟩,⟨(R u76 Z1430 76),Z5638,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,Z6572,Z2330,Z2330⟩,Z3613⟩,⟨⟨(R u76 Z574 76),(R (R Z5334 u90 90) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1736,Z5800,Z1736,Z1736⟩,⟨Z2658,Z6916,Z2658,Z2658⟩,Z3837⟩,⟨⟨(R u7 Z719 7),(R (R Z5412 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6084 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R Z7283 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4942 u90 90)⟩,⟨⟨Z1076,(R Z5529 u93 93),Z1076,Z1076⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨Z3322,Z7729,Z3322,Z3322⟩,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5114 u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5563 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2223,Z6428,Z2223,Z2223⟩,⟨Z3388,(R Z7782 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5231 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1556,Z5677,Z1556,Z1556⟩,⟨Z2417,(R Z6656 u104 104),Z2417,Z2417⟩,Z3691⟩,⟨⟨(R u76 Z594 76),(R Z5354 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u52 Z2679 52),Z7044,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5438,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6176,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7482 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5136 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R (R Z5581 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2254,(R Z6484 u111 111),Z2254,Z2254⟩,⟨Z3469,(R Z7841 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),Z5280,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,Z5699,Z1637,Z1637⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6796 u28 28),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3732⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5379 u90 90),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1819,Z5978,Z1819,Z1819⟩,⟨Z2830,Z7191,Z2830,Z2830⟩,(R Z4387 u93 93)⟩,⟨⟨Z917,Z5488,Z917,Z917⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z7598,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z5027⟩⟩,⟨⟨⟨Z141,(R Z5172 u84 84),Z141,Z141⟩,⟨Z1373,Z5610,Z1373,Z1373⟩,⟨Z2282,Z6530,Z2282,Z2282⟩,Z3548⟩,⟨⟨Z512,(R Z5314 u90 90),Z512,Z512⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u118 118),Z6889,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3801⟩,⟨⟨Z693,(R (R Z5399 u90 90) u117 117),Z693,Z693⟩,⟨(R u52 Z1835 52),Z6040,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2888,(R (R Z7252 u28 28) u104 104),Z2888,Z2888⟩,(R Z4915 u84 84)⟩,⟨⟨Z982,(R (R Z5517 u93 93) u117 117),Z982,Z982⟩,⟨(R u57 Z2089 57),Z6300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7693 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5201 u90 90),Z291,Z291⟩,⟨(R u30 Z1450 30),(R Z5647 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2380 126),Z6588,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R u76 Z578 76),(R (R Z5338 u90 90) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1744,Z5815,Z1744,Z1744⟩,⟨(R Z2662 u116 116),(R Z6982 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3858⟩,⟨⟨(R u7 Z725 7),(R Z5416 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,Z6108,Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R Z7322 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4947 u90 90)⟩,⟨⟨Z1082,(R Z5539 u93 93),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6364 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3337,(R Z7737 u28 28),Z3337,Z3337⟩,(R (R Z5085 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5121 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R Z5567 u93 93),Z1193,Z1193⟩,⟨(R Z2238 u111 111),(R Z6438 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3415,(R Z7791 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z344 7),(R Z5243 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u23 23),Z5681,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2426,(R Z6674 u104 104),Z2426,Z2426⟩,Z3707⟩,⟨⟨(R u76 Z598 76),(R Z5358 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨(R u52 Z2683 52),(R Z7097 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z4179 u84 84)⟩,⟨⟨Z859,Z5447,Z859,Z859⟩,⟨Z1968,Z6188,Z1968,Z1968⟩,⟨(R u57 Z3030 57),(R Z7512 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4993⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5150 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1250 57),(R Z5585 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2267 u12 12),Z6500,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3475⟩,⟨⟨Z440,Z5290,Z440,Z440⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5703 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6841 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨Z654,(R Z5385 u90 90),Z654,Z654⟩,⟨Z1823,Z5988,Z1823,Z1823⟩,⟨Z2839,Z7201,Z2839,Z2839⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z940 u23 23),Z5502,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2036,Z6248,Z2036,Z2036⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7642,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5180 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z6542 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3572⟩,⟨⟨(R Z518 u12 12),(R Z5325 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u52 Z2619 52),Z6893,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3818⟩,⟨⟨(R Z702 u94 94),(R Z5403 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1846,Z6050,Z1846,Z1846⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7260 u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4921 u90 90)⟩,⟨⟨Z1023,(R Z5521 u93 93),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6316,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7704,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5206 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5651,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2388 126),(R Z6610 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3644⟩,⟨⟨(R u76 Z582 76),(R Z5342 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1752,(R Z5828 u117 117),Z1752,Z1752⟩,⟨(R u52 Z2667 52),Z6988,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3863⟩,⟨⟨(R Z780 u12 12),(R Z5420 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1897,Z6120,Z1897,Z1897⟩,⟨(R u121 Z2958 121),(R Z7418 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4951 u90 90)⟩,⟨⟨Z1114,(R (R Z5547 u93 93) u117 117),Z1114,Z1114⟩,⟨Z2186,(R Z6382 u104 104),Z2186,Z2186⟩,⟨Z3353,(R (R Z7743 u28 28) u104 104),Z3353,Z3353⟩,(R (R Z5102 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5107 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5555 u93 93) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2196,Z6408,Z2196,Z2196⟩,⟨Z3373,(R (R Z7759 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),(R Z5223 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5665,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2402,Z6632,Z2402,Z2402⟩,Z3661⟩,⟨⟨(R u76 Z587 76),(R Z5347 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1758,Z5836,Z1758,Z1758⟩,⟨(R u52 Z2672 52),(R Z6997 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3880⟩,⟨⟨(R u76 Z803 76),(R (R Z5427 u93 93) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6136,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2963 121),(R Z7449 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5126 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1206 u23 23),(R Z5572 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2243,(R Z6456 u28 28),Z2243,Z2243⟩,⟨Z3428,(R Z7823 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z402 1),Z5255,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u87 Z1588 87),Z5691,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2463,(R Z6692 u111 111),Z2463,Z2463⟩,Z3715⟩,⟨⟨Z621,(R Z5366 u90 90),Z621,Z621⟩,⟨Z1805,Z5956,Z1805,Z1805⟩,⟨Z2735,(R Z7153 u104 104),Z2735,Z2735⟩,(R Z4279 u90 90)⟩,⟨⟨Z882,Z5463,Z882,Z882⟩,⟨(R (R Z1976 u104 104) u118 118),Z6200,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3045 121),(R Z7589 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z5001⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5158 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z5591,Z1358,Z1358⟩,⟨Z2273,Z6510,Z2273,Z2273⟩,Z3517⟩,⟨⟨(R u76 Z470 76),(R Z5303 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1663 1),Z5736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u30 Z669 30),(R Z5390 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u52 Z1828 52),(R Z6012 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2856,Z7240,Z2856,Z2856⟩,Z4603⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5510 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2048,Z6268,Z2048,Z2048⟩,⟨(R (R Z3123 u116 116) u128 128),Z7674,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z5055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5187 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1392,Z5631,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6560 u28 28) u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z535,(R (R Z5331 u90 90) u93 93),Z535,Z535⟩,⟨Z1732,Z5796,Z1732,Z1732⟩,⟨Z2651,(R Z6898 u111 111),Z2651,Z2651⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5409 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1866 u104 104),Z6068,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2945 57),(R Z7273 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R Z1047 u23 23),(R Z5526 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2126 121),Z6348,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7723 u104 104),Z3319,Z3319⟩,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5559 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z3384,Z7778,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),(R Z5227 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5670,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2412,(R Z6644 u111 111),Z2412,Z2412⟩,Z3675⟩,⟨⟨(R u76 Z591 76),(R Z5351 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1762,Z5851,Z1762,Z1762⟩,⟨(R u52 Z2676 52),(R Z7030 u104 104),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3885⟩,⟨⟨(R u1 Z823 1),Z5434,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z6160 u111 111),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7474 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5132 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1217 87),(R Z5578 u93 93),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2248,Z6472,Z2248,Z2248⟩,⟨Z3445,(R Z7836 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),Z5266,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1609 30),Z5695,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6713,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3726⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5375 u90 90),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5972,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2826,Z7173,Z2826,Z2826⟩,(R Z4371 u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5479,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6218,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),(R Z7593 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5168 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1367,Z5595,Z1367,Z1367⟩,⟨(R u76 Z2278 76),Z6518,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3545⟩,⟨⟨(R Z491 u90 90),(R Z5308 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1692 65),Z5755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6886,Z2596,Z2596⟩,Z3762⟩,⟨⟨Z683,(R Z5396 u90 90),Z683,Z683⟩,⟨(R u52 Z1832 52),Z6030,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2878,Z7247,Z2878,Z2878⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z976,(R Z5514 u93 93),Z976,Z976⟩,⟨Z2056,(R Z6284 u111 111),Z2056,Z2056⟩,⟨(R u126 Z3205 126),(R Z7688 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5194 u90 90) u93 93),Z268,Z268⟩,⟨(R u76 Z1439 76),Z5644,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u111 111),Z6576,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3620⟩,⟨⟨(R u76 Z575 76),(R (R Z5335 u90 90) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1739,Z5805,Z1739,Z1739⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩,Z3839⟩,⟨⟨(R u7 Z720 7),(R (R Z5413 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z6092 u111 111),Z1871,Z1871⟩,⟨(R u121 Z2951 121),(R Z7286 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4943 u90 90)⟩,⟨⟨Z1077,(R Z5530 u93 93),Z1077,Z1077⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨Z3324,(R Z7731 u111 111),Z3324,Z3324⟩,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5115 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5564 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2224,(R Z6430 u104 104),Z2224,Z2224⟩,⟨Z3390,Z7783,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z341 7),(R Z5232 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,Z5678,Z1557,Z1557⟩,⟨Z2418,Z6660,Z2418,Z2418⟩,Z3692⟩,⟨⟨(R u76 Z595 76),(R Z5355 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1773,Z5860,Z1773,Z1773⟩,⟨(R u52 Z2680 52),(R Z7048 u104 104),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5439 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6178,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z7483 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4979⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5138 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6492,Z2256,Z2256⟩,⟨Z3470,(R Z7845 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z430 65),Z5283,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1638,Z5700,Z1638,Z1638⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6808 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3733⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5380 u90 90),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨Z2833,Z7193,Z2833,Z2833⟩,(R Z4391 u93 93)⟩,⟨⟨Z919,Z5491,Z919,Z919⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7604,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z5033⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5173 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1375,Z5612,Z1375,Z1375⟩,⟨(R u76 Z2283 76),Z6532,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3550⟩,⟨⟨(R Z514 u12 12),(R Z5315 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6890,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3803⟩,⟨⟨Z696,(R Z5400 u90 90),Z696,Z696⟩,⟨Z1836,Z6044,Z1836,Z1836⟩,⟨(R u52 Z2897 52),(R Z7253 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4916 u84 84)⟩,⟨⟨(R u52 Z983 52),(R Z5518 u93 93),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u57 Z2095 57),Z6304,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7696 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5202 u90 90),Z293,Z293⟩,⟨(R u30 Z1455 30),(R Z5648 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2382 126),(R Z6592 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3637⟩,⟨⟨(R u76 Z579 76),(R (R Z5339 u90 90) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1746,Z5816,Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6985,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3859⟩,⟨⟨Z758,(R Z5417 u90 90),Z758,Z758⟩,⟨Z1893,Z6112,Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7383 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1088,(R Z5540 u93 93),Z1088,Z1088⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨Z3339,(R Z7740 u28 28),Z3339,Z3339⟩,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5122 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R (R Z5568 u93 93) u117 117),Z1195,Z1195⟩,⟨Z2239,(R Z6440 u111 111),Z2239,Z2239⟩,⟨Z3422,Z7793,Z3422,Z3422⟩⟩,⟨⟨Z387,Z5248,Z387,Z387⟩,⟨(R Z1577 u23 23),Z5682,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2427,(R (R Z6680 u104 104) u111 111),Z2427,Z2427⟩,Z3708⟩,⟨⟨Z599,(R (R Z5359 u90 90) u117 117),Z599,Z599⟩,⟨Z1790,Z5868,Z1790,Z1790⟩,⟨(R u52 Z2684 52),(R Z7113 u104 104),(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z864,Z5448,Z864,Z864⟩,⟨(R (R Z1971 u104 104) u118 118),Z6190,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4994⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5151 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R Z5586 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u12 12),Z6502,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3498⟩,⟨⟨Z459,Z5296,Z459,Z459⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5704 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2525 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3739⟩,⟨⟨Z657,(R (R Z5386 u90 90) u117 117),Z657,Z657⟩,⟨(R u52 Z1824 52),(R Z5992 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2842,(R Z7217 u28 28),Z2842,Z2842⟩,(R Z4453 u117 117)⟩,⟨⟨(R Z942 u23 23),(R Z5505 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2041,Z6252,Z2041,Z2041⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7655 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z5048⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5181 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1388,Z5618,Z1388,Z1388⟩,⟨(R u76 Z2288 76),(R Z6548 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3575⟩,⟨⟨Z519,(R (R Z5327 u90 90) u93 93),Z519,Z519⟩,⟨Z1723,Z5780,Z1723,Z1723⟩,⟨(R u52 Z2620 52),Z6894,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3822⟩,⟨⟨(R Z703 u94 94),(R (R Z5404 u90 90) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1848,Z6052,Z1848,Z1848⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7261,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4923 u93 93)⟩,⟨⟨Z1032,(R Z5522 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z6328,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3259 u128 128),(R Z7713 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5207 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5652,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2390 126),(R Z6612 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨(R u76 Z583 76),(R Z5343 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1753,Z5829,Z1753,Z1753⟩,⟨(R u52 Z2668 52),Z6991,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3864⟩,⟨⟨(R Z783 u12 12),(R Z5422 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1902,Z6124,Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z7437,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4966 u93 93)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z5548 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z3355,(R (R Z7749 u28 28) u104 104),Z3355,Z3355⟩,(R (R Z5103 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5108 u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5556 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2198,(R Z6410 u28 28),Z2198,Z2198⟩,⟨Z3375,(R (R (R Z7760 u28 28) u104 104) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5224 u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5666,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2404,(R Z6634 u104 104),Z2404,Z2404⟩,Z3663⟩,⟨⟨(R u76 Z588 76),(R (R Z5348 u90 90) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨(R u52 Z2673 52),(R Z7004 u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3881⟩,⟨⟨Z811,(R Z5429 u93 93),Z811,Z811⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6138,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2964 121),Z7454,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5127 u84 84),Z35,Z35⟩,⟨(R Z1207 u23 23),(R Z5574 u93 93),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2244,Z6460,Z2244,Z2244⟩,⟨Z3430,(R Z7826 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),Z5256,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u79 79) u93 93),Z5692,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2472,Z6698,Z2472,Z2472⟩,Z3716⟩,⟨⟨Z623,(R (R Z5369 u90 90) u117 117),Z623,Z623⟩,⟨(R (R Z1813 u67 67) u103 103),Z5960,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7158 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4283 u90 90)⟩,⟨⟨Z897,Z5466,Z897,Z897⟩,⟨(R u7 Z1981 7),Z6208,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7590 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z5012⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1363 u28 28),Z5592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2274,Z6512,Z2274,Z2274⟩,Z3519⟩,⟨⟨(R u76 Z479 76),Z5304,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1666 1),Z5750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z6874 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨Z679,(R (R Z5393 u90 90) u117 117),Z679,Z679⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨(R u87 Z2858 87),Z7241,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4667⟩,⟨⟨Z971,(R Z5511 u93 93),Z971,Z971⟩,⟨Z2052,Z6272,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7678 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5189 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1393,Z5636,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6566 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3610⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5332 u90 90) u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1734,(R Z5798 u117 117),Z1734,Z1734⟩,⟨Z2655,Z6900,Z2655,Z2655⟩,Z3833⟩,⟨⟨(R u7 Z714 7),(R Z5410 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6080,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7274,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4939 u90 90)⟩,⟨⟨(R Z1049 u23 23),(R Z5527 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R Z7726 u104 104),Z3320,Z3320⟩,(R (R Z5079 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5112 u84 84) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5561 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z3385,(R Z7779 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z338 7),(R Z5228 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨Z2413,Z6652,Z2413,Z2413⟩,Z3689⟩,⟨⟨(R u76 Z592 76),(R Z5352 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨(R u52 Z2677 52),Z7038,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3886⟩,⟨⟨(R u65 Z840 65),Z5435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨Z3018,Z7475,Z3018,Z3018⟩,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5133 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1223,(R Z5579 u93 93),Z1223,Z1223⟩,⟨Z2250,(R Z6476 u104 104),Z2250,Z2250⟩,⟨Z3446,(R Z7837 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),Z5270,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,Z5696,Z1614,Z1614⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6726 u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3727⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5377 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5974,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2827,Z7179,Z2827,Z2827⟩,(R Z4375 u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5480,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6220,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3056 121),(R (R Z7594 u28 28) u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z5022⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5169 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨Z2279,Z6520,Z2279,Z2279⟩,Z3546⟩,⟨⟨Z493,(R Z5309 u117 117),Z493,Z493⟩,⟨(R u65 Z1694 65),Z5758,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6887,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3763⟩,⟨⟨Z689,(R Z5397 u90 90),Z689,Z689⟩,⟨Z1833,Z6032,Z1833,Z1833⟩,⟨(R u52 Z2884 52),(R Z7250 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u52 Z977 52),(R Z5515 u93 93),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z7690 u28 28),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5195 u90 90),Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),Z5645,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u111 111),Z6580,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3632⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1740,Z5810,Z1740,Z1740⟩,⟨(R Z2660 u116 116),Z6971,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3840⟩,⟨⟨(R u7 Z722 7),(R (R Z5414 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u121 Z2952 121),Z7289,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4944 u90 90)⟩,⟨⟨(R u30 Z1078 30),(R Z5531 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6360,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,(R Z7734 u28 28),Z3326,Z3326⟩,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5117 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5565 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2236 u111 111),(R Z6432 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3412,(R Z7787 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z342 7),(R Z5233 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,Z5679,Z1560,Z1560⟩,⟨Z2423,(R Z6664 u111 111),Z2423,Z2423⟩,Z3694⟩,⟨⟨(R u76 Z596 76),(R Z5356 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1779,(R Z5863 u117 117),Z1779,Z1779⟩,⟨(R u52 Z2681 52),Z7052,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z6180,Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z7485,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4986⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5142 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1244 57),(R (R Z5583 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,(R Z6494 u28 28),Z2259,Z2259⟩,⟨Z3471,(R (R Z7847 u104 104) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z431 65),Z5287,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1649,Z5701,Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6829 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨Z652,(R Z5382 u90 90),Z652,Z652⟩,⟨(R u52 Z1821 52),Z5984,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2836,Z7194,Z2836,Z2836⟩,(R Z4403 u93 93)⟩,⟨⟨Z926,Z5493,Z926,Z926⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),(R Z7615 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z5040⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5176 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1376,(R Z5613 u117 117),Z1376,Z1376⟩,⟨(R u76 Z2284 76),(R Z6536 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3551⟩,⟨⟨(R Z515 u12 12),(R Z5322 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R Z699 u94 94),(R Z5401 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u52 Z1837 52),Z6046,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7257,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,(R Z4918 u84 84)⟩,⟨⟨(R u52 Z986 52),(R Z5519 u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u121 Z2112 121),Z6306,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7700 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5204 u90 90) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1461,(R Z5649 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2384 126),Z6600,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3641⟩,⟨⟨(R u76 Z580 76),(R Z5340 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1749,(R Z5819 u117 117),Z1749,Z1749⟩,⟨(R Z2664 u116 116),Z6986,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3860⟩,⟨⟨Z774,(R Z5418 u93 93),Z774,Z774⟩,⟨Z1894,Z6114,Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z7388 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4949 u90 90)⟩,⟨⟨Z1103,(R Z5544 u93 93),Z1103,Z1103⟩,⟨Z2183,Z6374,Z2183,Z2183⟩,⟨Z3351,(R Z7741 u28 28),Z3351,Z3351⟩,(R Z5089 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5123 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R Z5569 u93 93),Z1200,Z1200⟩,⟨(R Z2240 u111 111),Z6448,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3424,(R Z7808 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),Z5251,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1578 u23 23),Z5685,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2454,(R Z6686 u104 104),Z2454,Z2454⟩,Z3710⟩,⟨⟨Z609,(R Z5360 u90 90),Z609,Z609⟩,⟨Z1791,(R Z5869 u117 117),Z1791,Z1791⟩,⟨(R u52 Z2685 52),(R Z7123 u104 104),(R u52 Z2685 52),(R u52 Z2685 52)⟩,(R Z4263 u90 90)⟩,⟨⟨Z875,Z5452,Z875,Z875⟩,⟨(R (R Z1973 u104 104) u118 118),Z6192,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4995⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5152 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),Z5587,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z6504,Z2270,Z2270⟩,Z3501⟩,⟨⟨(R Z461 u12 12),Z5298,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5705,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6858 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3750⟩,⟨⟨Z663,(R Z5387 u90 90),Z663,Z663⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨(R Z2848 u23 23),Z7231,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4457⟩,⟨⟨(R Z943 u23 23),Z5507,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2042,(R Z6256 u28 28),Z2042,Z2042⟩,⟨(R (R Z3119 u116 116) u128 128),Z7656,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z5050⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5184 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1389,Z5622,Z1389,Z1389⟩,⟨Z2289,(R (R Z6550 u28 28) u104 104),Z2289,Z2289⟩,Z3579⟩,⟨⟨(R u76 Z522 76),(R (R Z5328 u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,⟨(R u52 Z2623 52),Z6895,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3823⟩,⟨⟨(R Z704 u94 94),(R Z5405 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1853,Z6056,Z1853,Z1853⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7262 u111 111),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,Z4924⟩,⟨⟨Z1041,(R Z5523 u93 93),Z1041,Z1041⟩,⟨(R u121 Z2121 121),(R Z6332 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7717,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5210,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5656,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2391 126),Z6614,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3647⟩,⟨⟨(R u76 Z584 76),(R Z5344 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1754,Z5831,Z1754,Z1754⟩,⟨(R u52 Z2669 52),(R Z6993 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3866⟩,⟨⟨(R u76 Z796 76),(R Z5423 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6126,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2960 121),(R Z7439 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4967 u93 93)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z5549 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2188,Z6400,Z2188,Z2188⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩,(R (R Z5104 u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24415 ok24415)
