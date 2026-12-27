import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s16920 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144016568390189114) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 114362363281476) (lf 2885984291) (lf 2885984291)) (lf 6375989323) (lf 1053944576715079738)) (node (node (lf 80999653353768227677749252) (lf 15033303136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3288719403) (lf 140202833862815) (lf 9371783742546483036184)) (node (node (lf 29139004497941) (lf 8191327221019652587528) (lf 29139004497941) (lf 29139004497941)) (lf 105015642841239) (lf 7584202800) (lf 10469965852)) (node (node (lf 18143888236557) (lf 8191210135125922136086) (lf 18143888236557) (lf 18143888236557)) (lf 1597507) (lf 3195163) (lf 1008905279423381556))) (node (node (node (lf 1597579) (lf 105561170247744) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 7674737351848366751806) (lf 12148056197) (lf 12148056197)) (lf 12396644407632502292496) (lf 1138788)) (node (node (lf 385055) (lf 119854821310554) (lf 385055) (lf 385055)) (lf 16040583343) (lf 15101272225) (lf 1143997876692221976)) (node (node (lf 810733705035423876) (lf 7305631306099873546252) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015911276699) (lf 135255098540210) (lf 864785694508711980)) (node (node (lf 2214846491) (lf 7969786161343779700768) (lf 2214846491) (lf 2214846491)) (lf 55531042086981) (lf 3350935) (lf 864791192066850870))) (node (node (node (lf 11074117765) (lf 1144026463994691660) (lf 11074117765) (lf 11074117765)) (lf 11879620745) (lf 46734747664404) (lf 139647305891960)) (node (node (lf 7600842271574581133446) (lf 139646433427556) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953460881) (lf 61029808136231) (lf 83570937593880)) (node (node (lf 48929945346057) (lf 8781505939988143390732) (lf 48929945346057) (lf 48929945346057)) (lf 106115691405487) (lf 69826908110910) (lf 9371954890327439704108)) (node (node (lf 12819095703) (lf 104464611000356) (lf 12819095703) (lf 12819095703)) (lf 1777873) (lf 3285391) (lf 12214796342))) (node (node (node (lf 1188963496369373188) (lf 128649974825044) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 26941055131685) (lf 14967070923) (lf 98966247473176)) (node (node (lf 1543675923) (lf 7969732104954111623176) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 69826572574827) (lf 819740902141902876)) (node (node (lf 32437539397651) (lf 130851816718356) (lf 32437539397651) (lf 32437539397651)) (lf 9371810785588751548574) (lf 3227913) (lf 918833288083767348)) (node (node (lf 88521223381137) (lf 108863060230186) (lf 88521223381137) (lf 88521223381137)) (lf 8634004080183119200394) (lf 85770967646236) (lf 864793389882146874)))) (node (node (node (node (lf 548899) (lf 1144019866924777536) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 118760544075846) (lf 12013854883) (lf 12013854883)) (lf 14027448523) (lf 105562176946240)) (node (node (lf 95118293082253) (lf 15704342628) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 1144037465621479582) (lf 864774699392434200)) (node (node (lf 46732801122309) (lf 5903633720499123699724) (lf 46732801122309) (lf 46732801122309)) (lf 855784546461073558) (lf 974931) (lf 85769960865820)) (node (node (lf 17594132414476) (lf 7010501423015074758682) (lf 17594132414476) (lf 17594132414476)) (lf 13624713411) (lf 3195173) (lf 98964100399156))) (node (node (node (lf 7158066364012550996100) (lf 112157031825484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 8781587032269226901566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027432081) (lf 1138808)) (node (node (lf 1302673) (lf 1144034160576233562) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 6913040483) (lf 10201382936)) (node (node (lf 100615582834835) (lf 7010501415318493364236) (lf 100615582834835) (lf 100615582834835)) (lf 104466155454618) (lf 8121147447) (lf 1008900880974118956)) (node (node (lf 2080595991) (lf 114359947362336) (lf 2080595991) (lf 2080595991)) (lf 112163408068740) (lf 3227975) (lf 12214501430))) (node (node (node (lf 73735) (lf 14630469716) (lf 73735) (lf 73735)) (lf 96768164659336) (lf 53332287332377) (lf 702645112269930520)) (node (node (lf 2214731785) (lf 128650914431082) (lf 2214731785) (lf 2214731785)) (lf 3959857203) (lf 60480320979018) (lf 1143997876692516888)) (node (node (lf 88520954929301) (lf 87970862596116) (lf 88520954929301) (lf 88520954929301)) (lf 106115691372703) (lf 140203773386943) (lf 94566053969964)) (node (node (lf 35736342732825) (lf 7969849213937586257956) (lf 35736342732825) (lf 35736342732825)) (lf 1663051) (lf 702645113813434392) (lf 100063075139638))) (node (node (node (lf 1187977) (lf 8053981268) (lf 1187977) (lf 1187977)) (lf 26391299309604) (lf 999919527894007962) (lf 9371756720948718764056)) (node (node (lf 10403094675) (lf 7969759126551875895304) (lf 10403094675) (lf 10403094675)) (lf 29140413874196) (lf 69826438324327) (lf 9371783744745506291740)) (node (node (lf 102815008792731) (lf 87970996813846) (lf 102815008792731) (lf 102815008792731)) (lf 35738356162593) (lf 3178765) (lf 1053941275965423668)) (node (node (lf 123708011454621) (lf 8781505956480817807402) (lf 123708011454621) (lf 123708011454621)) (lf 1679437) (lf 94567329103916) (lf 102262098264122)))) (node (node (node (node (lf 1204357) (lf 981890279936835648) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 118761215164496) (lf 55528357404707) (lf 55528357404707)) (lf 14966972619) (lf 688139)) (node (node (lf 112711552835717) (lf 917606) (lf 112711552835717) (lf 112711552835717)) (lf 11879702699) (lf 1843297) (lf 918817894920978456)) (node (node (lf 99516339658901) (lf 7969669056758351577100) (lf 99516339658901) (lf 99516339658901)) (lf 1107989974220062870) (lf 679987) (lf 98967589650476)) (node (node (lf 88521223397517) (lf 118757591285786) (lf 88521223397517) (lf 88521223397517)) (lf 14161600707) (lf 3309863) (lf 837769591886659638))) (node (node (node (lf 4630585349) (lf 13691191372) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 8191327257303536304202) (lf 12282355879) (lf 12282355879)) (lf 6107603027) (lf 123154631426144)) (node (node (lf 1433739) (lf 123153356210272) (lf 1433739) (lf 1433739)) (lf 11215908654132681342992) (lf 15772442819) (lf 139648178307096)) (node (node (lf 819742003801809030) (lf 7969786150348663422988) (lf 819742003801809030) (lf 819742003801809030)) (lf 35738356244535) (lf 17114783927) (lf 1144008871808499756)) (node (node (lf 6375596055) (lf 7674737335355692335136) (lf 6375596055) (lf 6375596055)) (lf 113263053914246) (lf 3162443) (lf 1053942375477051446))) (node (node (node (lf 1122439) (lf 15704342612) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 15101272217) (lf 6862963498122637312024)) (node (node (lf 5436088337) (lf 81372987424776) (lf 5436088337) (lf 5436088337)) (lf 12282405043) (lf 129207851638955) (lf 810733700471226396)) (node (node (lf 119307817394325) (lf 93468420816916) (lf 119307817394325) (lf 119307817394325)) (lf 105015911309487) (lf 140203706269886) (lf 8264961099116549947444)) (node (node (lf 87045020344130017658339344) (lf 111061815083046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 120410282221763) (lf 10201653272) (lf 1144014369366786102))) (node (node (node (lf 352267) (lf 14630551642) (lf 352267) (lf 352267)) (lf 97318390292621) (lf 1843405) (lf 100065759117336)) (node (node (lf 12013723795) (lf 108860778528776) (lf 12013723795) (lf 12013723795)) (lf 12148162708) (lf 140203773485231) (lf 918820093944234012)) (node (node (lf 120409073901723) (lf 91269531746326) (lf 120409073901723) (lf 120409073901723)) (lf 35738289045536) (lf 3244303) (lf 119858847760436)) (node (node (lf 123708011454609) (lf 130853695766576) (lf 123708011454609) (lf 123708011454609)) (lf 44535388872717) (lf 12080021515) (lf 12483231802)))) (node (node (node (node (lf 1335431) (lf 1144019866924908608) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 130856380121176) (lf 11611185315) (lf 11611185315)) (lf 16040845519) (lf 14630469643)) (node (node (lf 7527046286980976582794) (lf 983152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12819226795) (lf 53332622901328) (lf 83569729503256)) (node (node (lf 702645114753925252) (lf 84671790792716) (lf 702645114753925252) (lf 702645114753925252)) (lf 34088820293674) (lf 2023603) (lf 819749698234925100)) (node (node (lf 88521223348365) (lf 7969732118148251156512) (lf 88521223348365) (lf 88521223348365)) (lf 8338874188302428700867) (lf 3211569) (lf 837769594302578742))) (node (node (node (lf 9463472261) (lf 112157031956556) (lf 9463472261) (lf 9463472261)) (lf 1368229) (lf 48933972369477) (lf 9060679782)) (node (node (lf 1695879) (lf 7517028452) (lf 1695879) (lf 1695879)) (lf 12953460911) (lf 6778798148) (lf 1008889886260592664)) (node (node (lf 13745439023113) (lf 118756651761676) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705591) (lf 8121139288) (lf 11543707692)) (node (node (lf 14966595743) (lf 91270471270436) (lf 14966595743) (lf 14966595743)) (lf 1630345) (lf 3178841) (lf 119858981978166))) (node (node (node (lf 1122313) (lf 119854821228628) (lf 1122313) (lf 1122313)) (lf 8633913991695816810634) (lf 51683154083914) (lf 8633850929201975492632)) (node (node (lf 11879456909) (lf 7010456377123196321800) (lf 11879456909) (lf 11879456909)) (lf 12550856883) (lf 129207784521898) (lf 9371756723147742019612)) (node (node (lf 972865490711134344) (lf 108861583835156) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551833775) (lf 3252619) (lf 864790092555223092)) (node (node (lf 106113677910173) (lf 7969849215037097885734) (lf 106113677910173) (lf 106113677910173)) (lf 129206509461699) (lf 1143997877296545816) (lf 1144014369366868022))) (node (node (node (lf 1400971) (lf 14630715482) (lf 1400971) (lf 1400971)) (lf 96768634470540) (lf 1826911) (lf 9371765728147973521432)) (node (node (lf 7748434236364146507923) (lf 130851011411976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 1144045712696787118) (lf 85769960718364)) (node (node (lf 8043618171440365453450) (lf 111060741341206) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12953567408) (lf 3227927) (lf 12080578612)) (node (node (lf 8265006124671624773776) (lf 111063425695806) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1695823) (lf 100064618659894) (lf 102262635282490))))) (node (node (node (node (node (lf 286725) (lf 918839885153534016) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 118760409858116) (lf 2886000675) (lf 2886000675)) (lf 7449731147) (lf 102263642062906)) (node (node (lf 81000833945388945089052676) (lf 15033368672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3288719399) (lf 140202699612367) (lf 864774696976515096)) (node (node (lf 46731190542357) (lf 8781623031379431981064) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 62129789599792) (lf 1008892085149630492)) (node (node (lf 15944730714125) (lf 87971265249306) (lf 15944730714125) (lf 15944730714125)) (lf 4765294659) (lf 3244315) (lf 8634085131775761973300))) (node (node (node (lf 1335443) (lf 1144019866925072448) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 7969885257028256448574) (lf 810742502000967812) (lf 810742502000967812)) (lf 12396716465226540220432) (lf 1138790)) (node (node (lf 81605370723245044590002182) (lf 119854821326938) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1450033) (lf 15101206689) (lf 119856968712216)) (node (node (lf 84022336846697872777953286) (lf 7674566187574735667212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911211163) (lf 2023543) (lf 112161729380396)) (node (node (lf 2214846487) (lf 104464342564896) (lf 2214846487) (lf 2214846487)) (lf 55531042021381) (lf 3195205) (lf 112162400469046))) (node (node (node (lf 11074183301) (lf 1053954471044661324) (lf 11074183301) (lf 11074183301)) (lf 1450149) (lf 48384216432660) (lf 85772107743256)) (node (node (lf 1140957193) (lf 128650914381926) (lf 1140957193) (lf 1140957193)) (lf 864788446912544912) (lf 531485236082262054) (lf 83570937610264)) (node (node (lf 18143619751945) (lf 8191327223218675843084) (lf 18143619751945) (lf 18143619751945)) (lf 106115691405471) (lf 69826907979838) (lf 94566053871660)) (node (node (lf 14966579351) (lf 114360215797796) (lf 14966579351) (lf 14966579351)) (lf 1712265) (lf 3252619) (lf 981884782378696758))) (node (node (node (lf 1188963496839159814) (lf 8053899348) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 26941055131661) (lf 14967070875) (lf 810731502655930392)) (node (node (lf 5570207763) (lf 91268592222216) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 69826572574823) (lf 9371765730346996776988)) (node (node (lf 50031738724379) (lf 8191210134026410508308) (lf 50031738724379) (lf 50031738724379)) (lf 9371810785588483047582) (lf 3260681) (lf 12080283700)) (node (node (lf 106113677893785) (lf 118758665027626) (lf 106113677893785) (lf 106113677893785)) (lf 8634058124478226456714) (lf 85771236081692) (lf 864793391090106426)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158187999296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 114362765934666) (lf 12013887651) (lf 12013887651)) (lf 14966989007) (lf 112158239719431)) (node (node (lf 112710479126669) (lf 917604) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 9371954918371161129118) (lf 9371810764144247308312)) (node (node (lf 99516071190675) (lf 6124994649384040972300) (lf 99516071190675) (lf 99516071190675)) (lf 1107989974220161190) (lf 974899) (lf 1053928082765594652)) (node (node (lf 15944663597068) (lf 8191120065332397817882) (lf 15944663597068) (lf 15944663597068)) (lf 14161584323) (lf 3162407) (lf 1053941276905127988))) (node (node (node (lf 872488965) (lf 112158239785036) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8191327250706466537534) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101206673) (lf 17046757502)) (node (node (lf 1433745) (lf 123152148234336) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 7181475939) (lf 128653061865496)) (node (node (lf 6715326495144419672198) (lf 7969732107153134878732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466155389082) (lf 8523800679) (lf 1053936877918912556)) (node (node (lf 4228112411) (lf 118757993938976) (lf 4228112411) (lf 4228112411)) (lf 1468216364241534982) (lf 3260743) (lf 981884780365381686))) (node (node (node (lf 188423) (lf 15033172052) (lf 188423) (lf 188423)) (lf 1400875) (lf 66526426865689) (lf 702645112806801432)) (node (node (lf 3288473609) (lf 1144042956669255786) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 60480320978986) (lf 774704905868115996)) (node (node (lf 119307280507029) (lf 7969714097152671875092) (lf 119307280507029) (lf 119307280507029)) (lf 140200686117047) (lf 140204243271902) (lf 1144008871808794668)) (node (node (lf 53328528777241) (lf 8781505953182282924068) (lf 53328528777241) (lf 53328528777241)) (lf 58829979623499) (lf 810731504870522904) (lf 100063612010550))) (node (node (node (lf 1253513) (lf 139646433362004) (lf 1253513) (lf 1253513)) (lf 24741830492172) (lf 1843419) (lf 6863008534118911098904)) (node (node (lf 12013707411) (lf 7969786148149640167432) (lf 12013707411) (lf 12013707411)) (lf 3557064724) (lf 69826438291535) (lf 864776897073512476)) (node (node (lf 102814874558611) (lf 7674566193072293806102) (lf 102814874558611) (lf 102814874558611)) (lf 35738289045536) (lf 3195149) (lf 98963563380788)) (node (node (lf 106113677861009) (lf 8191327239711350259754) (lf 106113677861009) (lf 106113677861009)) (lf 44535388921925) (lf 98961684070407) (lf 102262635135034)))) (node (node (node (node (lf 1335429) (lf 1008911876358930496) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 122059750096976) (lf 55528894341157) (lf 55528894341157)) (lf 16040714443) (lf 1138772)) (node (node (lf 6346382602072256233604) (lf 983142) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819243183) (lf 53332690018385) (lf 10201235480)) (node (node (lf 99516071190661) (lf 8781325796003048243212) (lf 99516071190661) (lf 99516071190661)) (lf 9076653868811560468630) (lf 64877763379250) (lf 810742498980167724)) (node (node (lf 10805813403) (lf 8191210137324945391642) (lf 10805813403) (lf 10805813403)) (lf 15235342531) (lf 3326247) (lf 8264979114614571089974))) (node (node (node (lf 2483134469) (lf 981896877006602316) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 8781650096957661364312) (lf 819750800901554310) (lf 819750800901554310)) (lf 14698569923) (lf 9060679780)) (node (node (lf 1695883) (lf 1053965466160939104) (lf 1695883) (lf 1695883)) (lf 11216124835161333678096) (lf 15772442787) (lf 8634058094784834912280)) (node (node (lf 819742003734659206) (lf 107761535320076) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356244527) (lf 17047675062) (lf 119858310889516)) (node (node (lf 10805829787) (lf 7674755349754201849888) (lf 10805829787) (lf 10805829787)) (lf 1630405) (lf 3195211) (lf 100063075008566))) (node (node (node (lf 1237127) (lf 917588) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 15034163352) (lf 94568200896536)) (node (node (lf 5436219409) (lf 6493929528659879837704) (lf 5436219409) (lf 5436219409)) (lf 12550840499) (lf 130857656139978) (lf 810733701679185948)) (node (node (lf 720660063086346376) (lf 96766955749396) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911309471) (lf 1148553160883421374) (lf 819754096281436212)) (node (node (lf 87046201075363972919820312) (lf 114360350015526) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 129206375243971) (lf 83571944243224) (lf 1053942376416755766))) (node (node (node (lf 614411) (lf 14630568026) (lf 614411) (lf 614411)) (lf 97318390243469) (lf 1843357) (lf 819738701910687768)) (node (node (lf 14161207443) (lf 111059801817096) (lf 14161207443) (lf 14161207443)) (lf 99517749035156) (lf 139654017663182) (lf 10469670940)) (node (node (lf 120409073868947) (lf 7969786155846221561878) (lf 120409073868947) (lf 120409073868947)) (lf 4362469408) (lf 3260687) (lf 123157382692916)) (node (node (lf 7084274890716363292816) (lf 8191210149419573297200) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 43985633099844) (lf 98965107179572) (lf 1008908579166224442)))) (node (node (node (node (lf 1597575) (lf 105561170165824) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 130856782774366) (lf 12148056227) (lf 12148056227)) (lf 1712209) (lf 15033491552)) (node (node (lf 7527046286980775231620) (lf 17046683760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16040452267) (lf 53332622901280) (lf 1053925882802634776)) (node (node (lf 810733705035423890) (lf 6125039685380314759180) (lf 810733705035423890) (lf 810733705035423890)) (lf 34088820293658) (lf 1859795) (lf 9371765739143089799212)) (node (node (lf 10805813397) (lf 91270202834976) (lf 10805813397) (lf 10805813397)) (lf 1613893) (lf 3244337) (lf 864791189650931766))) (node (node (node (lf 10000343173) (lf 112158239916108) (lf 10000343173) (lf 10000343173)) (lf 11879637129) (lf 48933972254741) (lf 9329115238)) (node (node (lf 1433759) (lf 8053899364) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 6778798116) (lf 8634085116382599184408)) (node (node (lf 48929945346069) (lf 122055186694156) (lf 48929945346069) (lf 48929945346069)) (lf 96111964126363120197550110) (lf 991320) (lf 8265123224305089069100)) (node (node (lf 10671579287) (lf 93469494558756) (lf 10671579287) (lf 10671579287)) (lf 1712325) (lf 3277145) (lf 123157516910646))) (node (node (node (lf 9739988966106397196292) (lf 123152148201556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8633913990596238000266) (lf 51683154083866) (lf 774702706307989528)) (node (node (lf 11879587985) (lf 87970057289736) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 1071985919098699946) (lf 6863008536317934354460)) (node (node (lf 972865490711117960) (lf 111060607123476) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833759) (lf 3318163) (lf 112162266251316)) (node (node (lf 106113677910169) (lf 8191210143922015158310) (lf 106113677910169) (lf 106113677910169)) (lf 129207314800843) (lf 810733703893778460) (lf 1144014369366933558))) (node (node (node (lf 1663115) (lf 15033204832) (lf 1663115) (lf 1663115)) (lf 95119165653132) (lf 69825498701915) (lf 7084387477402337886232)) (node (node (lf 1220629) (lf 7969849198544423469064) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 139654017433774) (lf 1144000075715477532)) (node (node (lf 8043618172539877081226) (lf 114359276273686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12953567392) (lf 3277079) (lf 139650057355316)) (node (node (lf 8265006124671624741008) (lf 118760007204926) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 5436465227) (lf 100064618807350) (lf 1144016568390041658))))) (node (node (node (node (node (lf 548869) (lf 12885590080) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 122058944790596) (lf 11476967587) (lf 11476967587)) (lf 7449731143) (lf 102263910498362)) (node (node (lf 81000834017446539126980612) (lf 139653010145376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 7449485359) (lf 1144037465621479630) (lf 105563317338136)) (node (node (lf 46732801155093) (lf 8781650052977196253192) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 7583957040) (lf 1008892086491807772)) (node (node (lf 18143888187405) (lf 7674566195271317061658) (lf 18143888187405) (lf 18143888187405)) (lf 5033746499) (lf 3244321) (lf 1008905280094470196))) (node (node (node (lf 1597587) (lf 13690896460) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8191246185913173721150) (lf 1368103) (lf 1368103)) (lf 14027448525) (lf 983047)) (node (node (lf 1187979) (lf 1053962167626055770) (lf 1187979) (lf 1187979)) (lf 35737416622125) (lf 1013431976446263456) (lf 123155503644696)) (node (node (lf 10256524826167014998022) (lf 7969714092754625363980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 102816351084699) (lf 8523817079) (lf 918828890037256236)) (node (node (lf 4228128799) (lf 108862389141536) (lf 4228128799) (lf 4228128799)) (lf 11953868503918561476612) (lf 3162439) (lf 918834386387435574))) (node (node (node (lf 13221666949) (lf 112158240014412) (lf 13221666949) (lf 13221666949)) (lf 1351817) (lf 1777753) (lf 702645111464624152)) (node (node (lf 3288473613) (lf 8053981286) (lf 3288473613) (lf 3288473613)) (lf 1466419) (lf 1925227) (lf 1053925883742339096)) (node (node (lf 48929945329673) (lf 82473304375316) (lf 48929945329673) (lf 48929945329673)) (lf 140200686117051) (lf 69826371108926) (lf 94566053888044)) (node (node (lf 14966841503) (lf 118758262374436) (lf 14966841503) (lf 14966841503)) (lf 1777801) (lf 3187075) (lf 1008906380142968886))) (node (node (node (lf 1122437) (lf 128650377510996) (lf 1122437) (lf 1122437)) (lf 24741897609229) (lf 122610245066907) (lf 810731503327019032)) (node (node (lf 1812127763) (lf 7969741112153366380552) (lf 1812127763) (lf 1812127763)) (lf 3557179428) (lf 62129856897103) (lf 7084387479601361141788)) (node (node (lf 50031738740763) (lf 8781505944386189901844) (lf 50031738740763) (lf 50031738740763)) (lf 9371806279240076607646) (lf 3293449) (lf 1008905279020630068)) (node (node (lf 123705863938201) (lf 130853293113386) (lf 123705863938201) (lf 123705863938201)) (lf 8634058123378647646346) (lf 1008900883859898412) (lf 918836586618650682)))) (node (node (node (node (lf 1106053) (lf 12885721152) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 122059347443786) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 112159515148364)) (node (node (lf 112711552868493) (lf 983140) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 1144037465621381278) (lf 918817893713018904)) (node (node (lf 99516339626131) (lf 82472767504396) (lf 99516339626131) (lf 99516339626131)) (lf 1107989974220161174) (lf 811091) (lf 85769960947740)) (node (node (lf 17594132365324) (lf 108861986488346) (lf 17594132365324) (lf 17594132365324)) (lf 15235326147) (lf 3211559) (lf 98964100481076))) (node (node (node (lf 1409359877) (lf 123158993305676) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8781623061066245931070) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008921229322190992) (lf 17046790270)) (node (node (lf 1695889) (lf 123153356193888) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 6778806339) (lf 10201464856)) (node (node (lf 711652314142883974) (lf 7453250294686092181516) (lf 711652314142883974) (lf 711652314142883974)) (lf 102816283967642) (lf 8523800631) (lf 94565516869676)) (node (node (lf 6375596059) (lf 130852622024736) (lf 6375596059) (lf 6375596059)) (lf 12027736546106338197510) (lf 3293511) (lf 1008906378532257846))) (node (node (node (lf 319495) (lf 819284) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 66526963769369) (lf 9371648634557661675544)) (node (node (lf 5435957257) (lf 139646433427568) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 58830449360938) (lf 9371720694350722990108)) (node (node (lf 88520954929289) (lf 90169885884436) (lf 88520954929289) (lf 88520954929289)) (lf 140200686117039) (lf 140204243271870) (lf 819754093865517108)) (node (node (lf 53330676293661) (lf 8781650068370359042084) (lf 53330676293661) (lf 53330676293661)) (lf 99740291179273090748661770) (lf 819738704125280280) (lf 1144014369366769718))) (node (node (node (lf 106507) (lf 139646433427540) (lf 106507) (lf 106507)) (lf 26391299260428) (lf 1794253) (lf 7084369463003828371480)) (node (node (lf 14161191059) (lf 104462731952136) (lf 14161191059) (lf 14161191059)) (lf 99517816152213) (lf 69826438291503) (lf 864776898415689756)) (node (node (lf 120409073885339) (lf 90170020102166) (lf 120409073885339) (lf 120409073885339)) (lf 4362584112) (lf 3162383) (lf 98964100251700)) (node (node (lf 123705863905425) (lf 8781650071668893925418) (lf 123705863905425) (lf 123705863905425)) (lf 44535388921869) (lf 98965106884660) (lf 1144016568389894202)))) (node (node (node (node (lf 1597573) (lf 1008911877701107776) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 130855843250256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14966972615) (lf 9060515924)) (node (node (lf 7526974222789667537028) (lf 17046683750) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16040468655) (lf 53332690018337) (lf 981868287690965016)) (node (node (lf 99516339626117) (lf 5903651734897633214476) (lf 99516339626117) (lf 99516339626117)) (lf 1531963) (lf 2023651) (lf 100067101294636)) (node (node (lf 86322065875085) (lf 8781650062872800903194) (lf 86322065875085) (lf 86322065875085)) (lf 14161633475) (lf 3162411) (lf 837769592960401462))) (node (node (node (lf 4630618117) (lf 8634085144969901506636) (lf 4630618117) (lf 4630618117)) (lf 11879637157) (lf 14698569875) (lf 9329115236)) (node (node (lf 1302663) (lf 123153356292192) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 128658095751330) (lf 981868289704280088)) (node (node (lf 1253401) (lf 111060070252556) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 8121139288) (lf 123156845821996)) (node (node (lf 10805829783) (lf 8781559994178788212768) (lf 10805829783) (lf 10805829783)) (lf 1712327) (lf 3244369) (lf 100063611879478))) (node (node (node (lf 1368199) (lf 983124) (lf 1368199) (lf 1368199)) (lf 6862972516324592599178) (lf 1794139) (lf 8043555118842196099096)) (node (node (lf 9731940489) (lf 82472499068936) (lf 9731940489) (lf 9731940489)) (lf 12148170915) (lf 130857656139946) (lf 810733702350274588)) (node (node (lf 972865490711134356) (lf 104463537258516) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866551) (lf 3187075) (lf 9371765743541136310324)) (node (node (lf 87046201075363972785569808) (lf 118758396592166) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 129207314784459) (lf 83571944325144) (lf 9371999931821271629878))) (node (node (node (lf 1155211) (lf 128657491050586) (lf 1155211) (lf 1155211)) (lf 792728653582860428) (lf 1679517) (lf 819738702581776408)) (node (node (lf 12013756563) (lf 114358336749576) (lf 12013756563) (lf 12013756563)) (lf 99517749035156) (lf 139654017663150) (lf 85768752758812)) (node (node (lf 6862900449933387776138) (lf 104463671476246) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115691323553) (lf 3293455) (lf 12080431156)) (node (node (lf 8264866511433774596240) (lf 8191327243009885143088) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 42336164282380) (lf 12214919222) (lf 102262635266106)))) (node (node (node (node (lf 1204363) (lf 1144019866924924992) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 7969876249829001691198) (lf 12148121765) (lf 12148121765)) (lf 62128917192781) (lf 15033524320)) (node (node (lf 253969) (lf 17046683768) (lf 253969) (lf 253969)) (lf 12819226791) (lf 53332622835744) (lf 83570400591896)) (node (node (lf 810731505810817156) (lf 6272613637970259607564) (lf 810731505810817156) (lf 810731505810817156)) (lf 32438948806682) (lf 1859763) (lf 837764095402262572)) (node (node (lf 10537312397) (lf 7674593220167616217120) (lf 10537312397) (lf 10537312397)) (lf 55530505150531) (lf 3309873) (lf 864791190724673590))) (node (node (node (lf 11074084997) (lf 1053954470105104460) (lf 11074084997) (lf 11074084997)) (lf 1450151) (lf 48384216547396) (lf 128652189565034)) (node (node (lf 1695903) (lf 128650914381924) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 55531914428452) (lf 1008889887468552216)) (node (node (lf 18143619768329) (lf 130851279847436) (lf 18143619768329) (lf 18143619768329)) (lf 96114251527134608588390430) (lf 69826438225983) (lf 8634085127377715462188)) (node (node (lf 12819095707) (lf 7969759141945038684196) (lf 12819095707) (lf 12819095707)) (lf 1777861) (lf 3162463) (lf 12214632502))) (node (node (node (lf 9739988966106397196292) (lf 123153356161108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8633913991695749628042) (lf 51683154018330) (lf 774702706844860440)) (node (node (lf 14027071633) (lf 90169080578056) (lf 14027071633) (lf 14027071633)) (lf 12282388627) (lf 1957999) (lf 7084369465202851627036)) (node (node (lf 1269787) (lf 114359142055956) (lf 1269787) (lf 1269787)) (lf 7084410014100092207262) (lf 3178761) (lf 8265060178308352278580)) (node (node (lf 123705863954585) (lf 8781505954281794551846) (lf 123705863954585) (lf 123705863954585)) (lf 129207314768067) (lf 85770967351324) (lf 864793388674187322))) (node (node (node (lf 1155085) (lf 15033221216) (lf 1155085) (lf 1155085)) (lf 96768634421388) (lf 12913153249393756454942) (lf 102264782405656)) (node (node (lf 29139004465171) (lf 8191210127429340741640) (lf 29139004465171) (lf 29139004465171)) (lf 531458844581576742) (lf 62129856716849) (lf 123155772080156)) (node (node (lf 1286173) (lf 118757322850326) (lf 1286173) (lf 1286173)) (lf 106115624206496) (lf 3293463) (lf 8265123228703135580212)) (node (node (lf 8265006124671490523280) (lf 130854635290686) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5436465223) (lf 12483354682) (lf 1053944575440011322))))) (node (node (node (node (node (lf 286739) (lf 105561170018368) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 111063962566726) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 105562176798784)) (node (node (lf 95117487743109) (lf 835684) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 1008928926708908190) (lf 864774698050256920)) (node (node (lf 46732801187861) (lf 81373255860236) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322647) (lf 974947) (lf 85769960849436)) (node (node (lf 17594132414484) (lf 90170288537626) (lf 17594132414484) (lf 17594132414484)) (lf 13356277955) (lf 3277089) (lf 1008905280631341108))) (node (node (node (lf 1597603) (lf 1008918473160163404) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8191291221909447508030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15101206735) (lf 1106040)) (node (node (lf 1187975) (lf 119854821408858) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 1859683) (lf 10201366552)) (node (node (lf 10256632915856606773254) (lf 8781370831999322030092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104466155454634) (lf 8121147495) (lf 11543412780)) (node (node (lf 6375612447) (lf 111061412429856) (lf 6375612447) (lf 6375612447)) (lf 13758931139) (lf 3211591) (lf 918834387595395126))) (node (node (node (lf 13221798021) (lf 1144026463994839116) (lf 13221798021) (lf 13221798021)) (lf 1450121) (lf 66526963769429) (lf 702645111598841880)) (node (node (lf 5435957261) (lf 139646433427558) (lf 5435957261) (lf 5435957261)) (lf 3691421747) (lf 61030076604459) (lf 83570937692184)) (node (node (lf 48930482233353) (lf 84672327663636) (lf 48930482233353) (lf 48930482233353)) (lf 106115691372719) (lf 140204310388927) (lf 1053936878858616876)) (node (node (lf 1318945) (lf 7674701308757696561188) (lf 1318945) (lf 1318945)) (lf 972891882010476680) (lf 3219847) (lf 100062404050998))) (node (node (node (lf 10268844169) (lf 128650914381908) (lf 10268844169) (lf 10268844169)) (lf 26941055082509) (lf 122610245001371) (lf 810731503863889944)) (node (node (lf 10134659219) (lf 93467615510536) (lf 10134659219) (lf 10134659219)) (lf 3557179412) (lf 62129856897071) (lf 837755300651417628)) (node (node (lf 85231410240267290920763402) (lf 84672461881366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1581121) (lf 3326217) (lf 98962892292148)) (node (node (lf 106113677893777) (lf 8191210146121038413866) (lf 106113677893777) (lf 106113677893777)) (lf 8634058124478159274122) (lf 94567060668460) (lf 12482936890)))) (node (node (node (node (lf 1138821) (lf 12885884992) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 130855440597066) (lf 1351717) (lf 1351717)) (lf 13893198023) (lf 1106004)) (node (node (lf 95118293049477) (lf 17046683748) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 1144036915530023070) (lf 8633995044390051610648)) (node (node (lf 86321931657349) (lf 7305586270103599759372) (lf 86321931657349) (lf 86321931657349)) (lf 1107986125593821334) (lf 811059) (lf 1144000075715772444)) (node (node (lf 88521223397525) (lf 111061009776666) (lf 88521223397525) (lf 88521223397525)) (lf 13624729795) (lf 3227943) (lf 1144013269855305780))) (node (node (node (lf 2483101701) (lf 13691043916) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 8781650082664010203198) (lf 12282290339) (lf 12282290339)) (lf 1728595) (lf 119856096542810)) (node (node (lf 1302667) (lf 1053965465221382240) (lf 1302667) (lf 1302667)) (lf 62126769446929) (lf 7181492323) (lf 10201530392)) (node (node (lf 819738705199775878) (lf 7969759128750899150860) (lf 819738705199775878) (lf 819738705199775878)) (lf 1564735) (lf 7986798647) (lf 94566053740588)) (node (node (lf 4228112407) (lf 8191210140623480274976) (lf 4228112407) (lf 4228112407)) (lf 13893165251) (lf 3342663) (lf 100062403919926))) (node (node (node (lf 581639) (lf 835668) (lf 581639) (lf 581639)) (lf 90068884478223274941366282) (lf 1549291054346960920) (lf 6715389545532692463640)) (node (node (lf 3288604689) (lf 7969624018563054534664) (lf 3288604689) (lf 3288604689)) (lf 3959873587) (lf 131407411765419) (lf 7527082315773431414812)) (node (node (lf 88520954912905) (lf 91269397528596) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117023) (lf 140204243140798) (lf 100067638165556)) (node (node (lf 53330676293657) (lf 108862791794726) (lf 53330676293657) (lf 53330676293657)) (lf 113813212455107) (lf 83571944095768) (lf 100063612026934))) (node (node (node (lf 221195) (lf 123159932829786) (lf 221195) (lf 221195)) (lf 97318390292645) (lf 1794205) (lf 819738700702728216)) (node (node (lf 10403111059) (lf 107761266884616) (lf 10403111059) (lf 10403111059)) (lf 12148162724) (lf 140203773485263) (lf 9371810766343270563868)) (node (node (lf 102815008776339) (lf 7969732112650693017622) (lf 102815008776339) (lf 102815008776339)) (lf 4362584096) (lf 3211535) (lf 1144013269855010868)) (node (node (lf 123708011454617) (lf 118759067680816) (lf 123708011454617) (lf 123708011454617)) (lf 42336231399437) (lf 12080701492) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 105561170149440) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 122060286967896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040714439) (lf 9329115220)) (node (node (lf 7527046280383705464964) (lf 15704457322) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11745452199) (lf 53332689952801) (lf 1008889885857841176)) (node (node (lf 6641530511650192507012) (lf 6272586616372495335436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638576050203) (lf 2023635) (lf 8264961094718503436332)) (node (node (lf 10537361557) (lf 90170691190816) (lf 10537361557) (lf 10537361557)) (lf 15235375299) (lf 3178801) (lf 837769593094619190))) (node (node (node (lf 4630814725) (lf 1008918474770874444) (lf 4630814725) (lf 4630814725)) (lf 11208532105) (lf 119860928987282) (lf 139647037456484)) (node (node (lf 1433735) (lf 1144037459111116896) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 55531981545509) (lf 1008889886126374936)) (node (node (lf 18143619768341) (lf 114358605185036) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956087) (lf 991350) (lf 11543642156)) (node (node (lf 12819112095) (lf 8781587015776552484896) (lf 12819112095) (lf 12819112095)) (lf 1777863) (lf 3342673) (lf 1144014369366638646))) (node (node (node (lf 1630343) (lf 17046683732) (lf 1630343) (lf 1630343)) (lf 8633859947400709554314) (lf 52232909905947) (lf 8264916047727113371672)) (node (node (lf 10805715085) (lf 7969669054559328321544) (lf 10805715085) (lf 10805715085)) (lf 12148170899) (lf 130857655943338) (lf 810733702887145500)) (node (node (lf 972861642219094152) (lf 107762072190996) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866527) (lf 3195139) (lf 102266661453876)) (node (node (lf 88521357631641) (lf 7674701309857208188966) (lf 88521357631641) (lf 88521357631641)) (lf 120410416439491) (lf 83571944390680) (lf 100063612108854))) (node (node (node (lf 1269899) (lf 14630649946) (lf 1269899) (lf 1269899)) (lf 96768634470564) (lf 123159933714588) (lf 819738703118647320)) (node (node (lf 14161240211) (lf 118756383326216) (lf 14161240211) (lf 14161240211)) (lf 12148048020) (lf 131407344681134) (lf 85769423847452)) (node (node (lf 8043492070650799079562) (lf 108861718052886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115624206496) (lf 3162391) (lf 12080513076)) (node (node (lf 8265006124671624773784) (lf 108864402407486) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 936861435992506508) (lf 12214951990) (lf 1144016568390025274)))) (node (node (node (node (lf 1335435) (lf 1053947873974894656) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 8781532989073698357310) (lf 11611185285) (lf 11611185285)) (lf 62128917192721) (lf 1106020)) (node (node (lf 647185) (lf 1008926171352268890) (lf 647185) (lf 647185)) (lf 16040452263) (lf 53332220182560) (lf 83570937462808)) (node (node (lf 810733704834072708) (lf 87970325725196) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015911276715) (lf 1728691) (lf 837764096744439852)) (node (node (lf 720662262378037388) (lf 7674611234566125731872) (lf 720662262378037388) (lf 720662262378037388)) (lf 55531042021443) (lf 3244351) (lf 864791190858891318))) (node (node (node (lf 10000375941) (lf 112158239932492) (lf 10000375941) (lf 10000375941)) (lf 1368201) (lf 48384216547348) (lf 9329115248)) (node (node (lf 1695919) (lf 8053981284) (lf 1695919) (lf 1695919)) (lf 106114751766673) (lf 6778552356) (lf 1053925882802765848)) (node (node (lf 48930482233367) (lf 8191210129628363997196) (lf 48930482233367) (lf 48930482233367)) (lf 106115691405495) (lf 69826908110942) (lf 1008900882584829996)) (node (node (lf 14966579355) (lf 7969786163542802956324) (lf 14966579355) (lf 14966579355)) (lf 1613961) (lf 3318163) (lf 12214648886))) (node (node (node (lf 1188959098322862084) (lf 8053882964) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1417261) (lf 50033282596890) (lf 9371720692151699734552)) (node (node (lf 14027202705) (lf 7010501413119470108680) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 62129856929895) (lf 819740899725983772)) (node (node (lf 32437673631771) (lf 118757188632596) (lf 32437673631771) (lf 32437673631771)) (lf 9371810785588751548590) (lf 3211529) (lf 918833287546896436)) (node (node (lf 123708011454623) (lf 7969786166841337839658) (lf 123708011454623) (lf 123708011454623)) (lf 8043708269824413548682) (lf 10469212171) (lf 864793389747929146))) (node (node (node (lf 42334217805837) (lf 128657893703776) (lf 42334217805837) (lf 42334217805837)) (lf 1433647) (lf 140202833862863) (lf 837753101628162072)) (node (node (lf 46732801122323) (lf 8781505937789120135176) (lf 46732801122323) (lf 46732801122323)) (lf 531458844581576726) (lf 7584202832) (lf 10469818396)) (node (node (lf 18143888236565) (lf 130851950936086) (lf 18143888236565) (lf 18143888236565)) (lf 12953452704) (lf 3162395) (lf 981883682867068980)) (node (node (lf 2617548835) (lf 111063828348996) (lf 2617548835) (lf 2617548835)) (lf 5302214727) (lf 12483387450) (lf 102262635364410))))))
set_option maxRecDepth 524288 in
private def p16920 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x85258bc11305ed2c560db80c081b7036c589c1b901812c46102825486bb06dc149837506b92c3e218845a961b12ac25e4b0b85560db2584c02b02cf0fb404140e5835203940b3458f80f20a64060433d81960172092c04b0249011e0238028845b0a2410182fb045a163c19e4b07857e023413c4b0589fa0aca581c1bb01de04ca580c32f04960c9a57fc33f05b20c9a57ec3dd08d12bee254851295f312a425d4af782220bc257ac21d05dd0486074817482370484008811a95e713842a04af185320d8a577c2d306592bb616982f495d7111c29a4ae980d6056a17fc2c7066e0bfa573c251065907a60f4837a88bb11ec22e4ae58a4a14d2571c43f0a1214d2570c50709712b7e083818a95bb094426a4adb84a20c9a56cc20504ad2b5e291853495ab0aec1bc4ad3839a0622568c4ab0999117e218845e880701cc2018574959f01d406b80c0951b0eb4546805e959b11ac23881770022025201cc03901292b2e14a840d09ed2b2622884a4958f03d41698174958b03a40d9818f02e92b0e0e0812c8b8712cc2e14ac188aa121a55fc3930722148255ec43108b12aee16882ee9573014c0e080c091e7091c4794ab78686030255ac293038a1b92527c1c5149d2ace08c812101d60bba558c0e702652abe015818100b52ab620a83b0949f0a845274aab85920c62554c2cf06352a5615084fa950f2a1c1ae4a8f838204c22b0c56100bd07ee0fd847303e52a1e150854a8b8f0e0c1d645c58382039c09545c1804604b22aac02301e20bc4111438d865e0dba140c1a102fe00b402d424f84c60a0403885550006093a1c5c38d071614822d2c05d0aee16922ddc2c705c90c46073812c86130c2428c83108b6f08ac2ccca8f0759049e0728126849f0a04127455580da166219dc04d0675013e0278554800f068c003405f8092017a030c04900c10176024805c82cf01bc0b34227809a089a042c06d01090eb602783ac879b01cc1e643ab809e0eaa116c04d045908ae026822a824f012c09341238096048a041c06d01050fce20e83f28aeb17142ba45b18b8a16c22d0c5a10b6d168e2e085ba8b0f17042c3400b8b8e002a2c4c5c70b45155e2e385888017155c005405b8192012402d4a5b809a2a1a2d2c0e50096169252cc07914b1290e03c8a5a87bf01ec1ef409b80ea026a04bc075012d0f8603d83e087cb01ec1f2423380aa08ca12ec07904b9095603c825484af01e412b425980f2096251bc0791485096e03c825a8257014c095413380a604ca04ac0750129024e03a8092813301d404c412d80a604b20bbc07702ed05d603b817482f301dc0bc459580aa28da127c595049d2a26297851280b72a5402d4a81836a014c0a48a888b8712c4014459f81ce04be029812e8263014c09843b180ae0ec218bca5309190a36146804d03560c5c540858f8b1e170c2cf457f8b8a15fa040c06d018a099c0198080954f00941d440f9825203e2114c04d04511f6626f87d88dcb037c20580c08db71b6c19b86e4954b0ae40604a8d8ade1572543c287150116ce2e385b28b7f01e414880c087c701ec1f14591860a0d921f3c07b07cd15b61f3801b0181028e051856d0b8a157402f4585827a16122bac56d01450cee2ba8228862f0c5c19d45838ac2166a031c04900c5001e09e80c90506001a2bec04914fd001e024857d0b7e1644113800700062a1a2bec0490aca15f454645798af2160a2acc00b014615642ab45af8b4216ba54aca9503a12a2e19a836c8b0b012406481a303a2048c2bc858484e701d406c82731515165e16482e68b2b16542cb82b0954708d41854aa184860de254fc19906fd2a7616783390635066606b8198953710c4289455b81aa156a53dc0a9015e29ea54cc2c905c92a5e2e1858e952b16142b0c5c30ac12a4e09e81d0952302f41b2456b8b8e15aa545c0410125162e0f4837e8ab701d401c80928aab162c2c885550ab615742d68a8b00bd16a62e185a8951f16442df85ac951b016c00081228b330204158856b0b8e16622bdc07b081203022b9c573014515e62e185788ae715cc2bd81228b3b156c2ce4a8b800a0eb20ccc075033229ea53fc05b014629fc2ae45a58352048a2c0c5c50b1515c62e385808adf17142d245598b8e15ba092c0a30ae215642bc81249513039c0954a878246016c2bbc5770b8a1572542c55b0b212a0e25584c881a303440e845758b22028c2ad85749503080c1134a7f8b8a15b253ec24306fd29ee01f809294f302ac1b24a778a4a150253ac52b0a8105ee03b817a86c3149429b435f86c202ec1af4a7383d629c6160837e94df071c1bf4a6d8396126a535c163030d29a6292854294cf0b441784a658a5a150a531c11114c30b4c1784a5f839a0dba06ec0dd06fd297601180250969296e14c825494b30a5c12b42fd8a5a0cdc17e4a5786520cb403c82050532095a52ac345065112261c784888b2f17142cb4a53815a02f40fa457b8b8215ea528c2d305dd02e605980b90051293e20c80c0949b03b421b45bd8b8a16f20fec0e7023107de0fe80a903ed292e05d81f89493036c1614a47852a13ea244c07b081e0f7a242c489017a121229cc529089a14e2522c3cb08b1290e10382549483109c21580c0947f22042238852947b14a429c4a3b8556141251cc2cf06620c6251bc207052e08ca51ac2ab04d1) (q (ReplayFast.packedGroup 6 0x15b603d856c872f0f2c1cb4c3188922662609cc1305dd30be224810517632ec41734c2d865e2c2a43bc47b10ed30ae23d86a298530b94613c50f097510a625584ca884b10942144c2584260b924ccc3a11331308e05e842c984328fc29a4af1865a2bc41944c1f88f23022592c43116491ebe29485270f5d031e29680c6983b14d460dc5250a52149c3e84c1997a20cfc0b48c17825a0c223a7c74f0a69305625784df09951d3e294874e8ee31dec23d87709827057452b4c1180ee01e41954c0f82d62fb2189cc0302d6300c189816902590fce1e583f2981b0b7c170802897130b641aa85311711302e1a2837a97df14a43dd431385b20d542988bef062530261a2854e899b0f2c2664c0787962d525f4c41d09fd28165068a0507de24ea5a8c1e706f9133623d845d16a205742868509099a150c1258be8980b0b645c4c3270b122e22601c2d906aa0ca2600c2d906aa0c9a5afc32f16bd2ffe155850097fb0aac5fdc41d0a092f6e11c8b8897372e6c5ed4bf9831e05da5fbc47b0a852fd625788ba97e700fc06c809297e311ec4414bef8b120c9a5f6c32d06520a6412b4beb8a6a14943bd4be9865e0caa5f3c51d064d2106292852710810d4616c8351064d2f9619b836c97c7148c29b885497c310c443c4bdf89562e0438b4bdd87421102334c1030cd12f6e1a28b8c97b3083c17541f3817607ca5ebc10716e12f56580854097a7148c29b40418082026a5bac213165d2b4610985ba87eb084c5ba853b08762c321cbc3a115a20fd413285b4872b0e541cb4bd185b20cfc194426b80fe09aa5e7c04101292f361518276979712ac5a44a558a3229525e4c3550a62153a5e3c3a108852e365c6854e978b0b641a983269787024413c4adf80de01b456f4bc1839a072435b46878d0e1baa5dfc0bd06c505ee011817a977b111c43d4429885203025ddc52d066e15025dcc1d701812ede083859694ef138c53b4bb5861a2ece0dd80ef02ed2ec6288843e97370d145cd4baf888e14ea5b8cb710a6d2eb62548b80975712a4544c2c715112ea623d88488c9b041c082864c974f10c45a84a5994b20562546c4e115192e962238ae49747138453b4ba1820e2cfa5cfc4e314e92e760d980c08d0f072c3434297839a061a103c207052e09725cdc04f0aa12e660e68820972f06cc0fc4b95853613e2582c4470ef11d5651e87548ac303342b0455581ce1552116c0d3160906be0d7822c849f03141274085806602125aac4e116a92c660178b18959b11cc566428182860a02233c1bf08cd05260da81488b2307042c84b9385a60c9a06ac1bf01a92e460888a66946f0a5c51b4b8f8082088a001c4c100052e3628c83269717084c1354b8985b20c2a5c3c3450a9917761a585dc96bb0b4c1944a5982622ac40ad404f88260a6c26784f68007000c0274549883207142a4848a907b010c08f45b587422c32232caf9097612ac41e40f790c60e8441f40d581ee119201cc0d5007116a619683648b13081c52c44f589620f4c269433d805a0cf2279c4f3017e13d21d2c25104ed031e2718540806b0fc401a80c707fa0e0c5ae85a70b5216242da83a5089210825c2c5270a6d2e0e30784470c352e0616385128bdb13042f6419183220252233c46702ed04960d1812496ff10dc2904125819e04921b9c2ab06e52df60d1805a810b099c042422783fe089a5bdc24d14712de6271833714e92dde251815896eb084c1754b7382da2d7a5b8c50b05cd2dbe29d85d696cb17840e6860894ff00ac53f4a8d8a4a14fa114c1ff04512666218843c8bcf179c2f982130c65000e0048003151925be029805116c923864b788e1027a26625b6c52b16d7138c29f4b6991ee04fc46a4b6596c62d94468805300a22d9e09b88d496cb014c5b1805111b52d8e5b1813d028625125b1c949027225a22edc33714c917262ed85c896c3015402982d1061d0cee02a805306960c22114c2830675013e027822896bf0b641944b5d87060eaa5adc1ff0bdb0a3c1144561884215842da4591853a16422eec5310a991196232817a824f06a40934397872e14820a4c1490259173e23981768b9317242e781070b95176e2f685db020a17722f6c103020217b20c6c07f03192d6625584b896af14c41a5854e8b1f06dc2c74b5596a214342644b53895212e25a8c47b08b12a9e0088aa6969f0de45a6c2a30a0118c62fb807500f20aec10e82748bff087417b45f78bfe17dc2398b4d0bd2178c238807500ee183403f846b0c5e058c48c45f7969a17dc16786170c622d3c5a8863d0c7614bc257851296a301ec03c84d9094e144c297863a969f10c4236862e8c7f0b3c19c8b1a8c6302cc052842d169a18c431f860d0c2e0084007841d0c6a0ea41d08a00955f06845574499883a12625a6cb410bed2d2e0f7837e96930e8425c4b47874210f25a2c949128e06044834b43820a0b9a5a0c5290a6d2cfe16382e6967b111c5714b3b889215da59cc10705cd2cde255824d0796133259ac4310892041421f4b33841e2a62598c07900ea2cc2594c2cf16512cc615d8278965f12ac25d4b2d843a09ea595c24106fd2ca60b1831a964f099418e4b2588f6116a591c1e306f52c8600e80af02652c7e2238a3c8aef10c421f41238aee048a58ec4e914e92c6e12683188417082c106852081bf037c2164b1983fe) (ReplayFast.packedGroup 6 0x1aee5ac86ba8b9f084c62544cb88323062256c1bf125d119e23585ce842f1384265417f84a20cac193851d01ea119c26c4085903a23ac0bf400984ce0024002858d0ad6155c0428217095a0e7425c481d830a05fa3f0cb9f0d911e7e40e87e106721e7a001c4050005246614d825c857f2d9c2a7417f923e05fc48c42038706080c20282be91d7060c4c144f9854213e20a3cb69028e04f44be48d391a6051c09e897291a7234c09f88ea98b7082c12a4c5988aa05da62bc20b14850ffe1c283ff0759315625384d88263070c098424f898e093a0ddc0ef0375314e01d811c98a3103c1c783b08b7f21445c985bf06f1312e6258536989f2e94014810b05e1313629a8c4b8a0e12ea624c6530e71311e1a4837689570aec1d2428589560a1425d40a38092028a1d5c3ff070a0eaa106c25904aa08342694b95899e2e52622c41d0939310e313861b0ba2113429d4c4193aa0bec4fd4c3f8196017a199c33306d930f65718626987710140ff82be98730f242694c3780a601440ab4c3584262be22b9c107088510a628e8515061d0a16214820f049609da116cadd04a22f9a062c2850459021606280848293039c0a4404b809615ca2ccc29505850afe26085990bd90ade15f82b7018130ce0998c3185ae0bc21b8c2ab06e130ae2188c25820610fa60cc29501b52d9e1a7834d018104e64af88f7027225f25b1c129061d2c8659081589047067c58181528f1714943c5466b866a19aa400c8011045277e0db8af0904f113441349bf96c6236c5b388d0937b01dc03c832c82f705ec12a493193c627bc1318938925f0714194492b9256277c4988265137d24ae495826104ce24ba495c92b04c626f2609c3350635303e148825898030a4412a41bb837604b25f5c20504b52f7e0dd80ef02552b0e1878ac306152b465f8887894cb150c5328ad0975f2ebc3a542ff8a5a0bfa400c80106621f6a5dec33506dd2ee65c88c1696eb1a5443c400792fa23dc4f789d5000e26aa44ac89516e903ce18780f30a412ebe465824d10012ea60868028974b0b5416b802896eb1f8c19c87a096772ea442546858d0a203a592c11105ed2b4629587ce956f27ec4f7836913550c6619a83188d030cc43404a9b91da25540a189a28d4b30ac352489f8a6614823eec7dd06721e6a44ac337066a1e62444c0eb01da148239dc5250e7507860f08bb890ff0cd45cf48718a4e2252428c341156d212604482bf04f11a16402844b0d091a8e424844b0d451ec6428844b0d55194e393844b0ca51eb656c8b928f1b11cc189478b8a56224a3c1c0ab01520d8a2b6c4130ad91df619f837a8ed30a4c1b147558a720bba3a7c52511351cf63a482130f191cee29687c08e570d5c0b483288e532be440d471b88621c9a34ac43110a9133626f88b2895f12bc2654397889a1a9a189c313099a0e5c1fa8ae5111d1a0e51e8ae50f990fd65de884c872f0e5c16282d307ea1a0c3c18c250e791a0e3418871099a0fd41cb82d908de1a5439487170e7614a42188bde8d2b1e2c3d64683899a12ac1fa839705b20b4c16287510eca14a42378a9b0ef90fd61fa839705b20b4c2668683088e1da43d88ad10e551a0e1cb82d9099a0fd41898a3d15ca1f521fac3f5099a0e5c16c8b750b121d3a1fac313099a0e5c16c82d30d2a1d8c572871a872f0e5c43f83970d06133442583f50e691a0e1cb877315ee13341cb86830f72212a341c68315ca1332341c397062622121cbc4cd10e20e5c341875508f6162429282130a860cbc19482e502ba144422d48718a7613323a7ca3d0e290e5e3a783970d291d3e26683970e9e2e245f5474f899a0e5c3a74695960a1d8a341c4cd0eaa14942378535088e21222c4c4470e4d0e5e2668755174a0e5a29cc21b044200a21cbc4cd072e2bdc2c486830d3614e43d8468390e20bba1cbc46f099a1d541cb8b91186a2b921cbcae5089a1a0c34a83370a4a2fdc1cb477f841e0bba3aac4cd06262ebc42b471b8eaa28f41fa871a899b223444f8739112e0c4c42a888908de2c94266847516ea1d82266c4cd0b6a084c3bf4b2596ea1e3a58fc4e111652226444889f90aa11bc23a889e8b130b4c57b8c0f0b11222642a831305a611bc44482d310f2304c592488991520bc407d811116761b22438c20f165d162657f8589183121be2968bf686270c4c437887a8f7b14a43de486f963e0c4c4268447186622242238c3106aa14c46018c0102ba092c29a85070a1221bc4384c31888e30c2619c16d180630c651e87bc963f0c4c446486f88b621bc2654569879a16c42b448b3965e1404130842890df11e426e85528d2b2bdc337468395ee1a0a1cbc7ab147a113457b869486270e5c1898b8918661cd2189c3130ee60e5e4378baf10de0c4c23783968f17084c586843b05d50e5e1cb8b890f8216ec1098738872f1c4c3bf878b072e11d43b0486f86261d8c4288b750e4d1e8e1258268862711bc18987a308ea21bc43f8735072e20b244fc8b3113e1cfc1cb88368f73112c35247a390960c4e23782d308ea30dc1898b9102220bd41078c31088e2c7c3dc89990f4530c66188831112e0e5c39c4c31914a16d44194313862630e458f87b90ce230c43d14c3990f21abc6188830986f0b4c57b831310aa30d451e87a8986b11343494c33842616ec3dd4c0f8046303a3d6cad10f59))) (q (q (ReplayFast.packedGroup 6 0xa5c30d40b5816a005c233411f814e17440f2861b071a114408f805100a6056430380b5002e27c419785f5066217f42338b5c93e3181c2f7c1c706dd0e36028805303ca186c2288159038e181c02a838c83cb27c422389e503ca17ba4f8c44712792796053805300a2279407d89f11886055c501c4450a76189a4f8c0fb13e211142288b6e93e330dc2e849e585c6029c4f28627167a186c2e8811f80a6014408f815893cb111461e438d871a0c220fdcc4112f9029e09a8017001a029c4b7811900a601440a3847308a5029e05a80a7026a07ea4e2c44b0c1d079656b8b60823f079408f498b841e2942304c20f15f1181e3048b850c0d233e1a28c11119d24f629a892f8a5217d239acb67150d0a6626984d90536316a105c299041516262c4873490e301dc5ce47718ee21dca413c07f120d05162a5836480e301c4037898a8277051409d47f7915a230445f88bd16aa228221ac521086710d4219802889fb286427e89ee891f153424747ed912a104c56e46e9947e226236ec25104f10c86017856081eb06f419080f48007030c00146db8db61b74374479d868a0c9a3b7c051007624ba3a5c51509a919c63a4874b0ccb2e7c3a246498daa1924083866489971ea4338844b0f8111264368449116d01b62a684cb0a9d001650c89c51422282400289d4809b01b4026466396ae0d2c33147598a562fda37dca6b0d691bbe2248c2a8d43058c3ca44958862058c587843f092a29aa326c163153909d603a82748203193435086fb02021dba08fc00d002e014408f46db8dba1b6a08fc11f02ad086610c821f00511b763ac86ef06721b7236bc79d0dae040c080876c8f3b1a7c32581070ccd1e561988aa88eb30cd419886e28bdb0b245a145b78896209a2d7c8b517321c322c9c7950f39082e28c851f041503c607887f68aab111460e4525839e2ef2215c1a30eb1101621587ec875b104c5ca4303831e2b220ffca6914c90646008855481af1494438405f81ae0642002c1ff0bda16042ae85930b5e1304202830314060eb4002805f077e23da2c6c28f0b6d079e16081e706fd0c961928bc318190c5e0dc831689d308c427b436b8a62300c16c83551769098e081818c81fb041c0c3408193ca24f413189f080db01b446284e9119101b627084e31185013646388cd09be232a019c36b11d9002e0368049018629fa004c1ff009a099c019806d0b1a00242b585570016020407e82148b6f101426085b698e7044c53348098182120c277880898e301fc1364c6d90ae112c3584bf989b2134c14d84fa979b09245bec29d04652d360de8362969307245354b4589522d2242dc34b10b52a1e331854e919f0d143318c088ecf10e428942fb9372270417d896c827f04f409f88ce8a9311bc23985488d3304f45be466386f60de4265854c8027004c011811883e702ac0f946478c8e1a6408181070cc51a6634c81010ecd1226543854e881312241e3840907bd2cb605e80a90859029605280af03f12c561268c14962703a40bb4ac981d206cc0bb4aa3804e095412d829b09e92a4e128827a928b2aec0218a66807b010c01e81569203087455d485b85a22aec55183788fdb07b456446f78a4e21ca36ac6f70206041436a46f78dee04043b547b98e921cfc20e8724828b0514225844d10951a5e5e6885a8d2701ec2088b12828b220c224885482771a4c3574139827204ec4a2814511a904ee0a0813b11a11a4e34987b90d2d1a4e22386928a7b2404481853d11f5051e0a387ec92d313745a6492d838a123244ac25109b105ee0d9817b14c203a45fc468185422c5233dc135023626fa334c6690d020cdc19c867a903313cc27d841309b1171e223880487cf00c402f430387fa171a104c209060608ca1f0c3e708da0f82404c54b0a2a134a400c40509820eb2105c20b04b9028e06680a28ff7105c1d847f7838204ca023c38b008d017e066805e8fbf034c2bcc28f0005049e093857901c91f461778a6700860462042c08516891e7e3cf87fb06621f423cec7cd10320cc43fb47958f2a1e7419c87de8f2b0cdc19a87948f2f1e7c19b83350f2d1a0633486810d1519a633486788fdb26ac46d814112d11e4e44a88008e831d2c3a084470e611d660648a928deb201c37681070eb11a8632686a08db303dc45d46d382e22d72335c32d037a0c9a323c6470dea041436946698cd619b2326c64d0cd21b620bac335066e1e4a07ac0f502e918763db87ed06622022309c613088e1872300c24d0c01245e03a80791659180603d807500f201dc03f892d122e0f2c0b1860098d302c4057836518d118c657786308bef31a405980b100f601e423981e306fe0aec63685f7062631be27d84d686d7268c09e897482c307241b5415f82be05842ac4c6d868a0aec2fb4c6b80f601e426c4c6998222b542fb4aef80f201dc5774293843a2c92138c27105260cb40de80c0859b09ec06c809481fb0b3407e82e698cf104c54a4c658eda0e843b04c638a1e0b92330c44b0cc12bfe1288afe98c30ae41bc4c5f847a0de262ec233049130665c1862690b7216c2268698979b111c22586b88daf1be408286d696d3078c0ad46a788961a9a352c6a50d612d661988a3906da260e1258bcc850b0a8c1424973849a28d2497c889005103ce185830f038203cc09648eb86962b5240ec34506f1) (ReplayFast.packedGroup 6 0xf41f7420b863e082a078c30101e1057e037815e8dd70b443e8427180ea09c22dfcaef0b7d18ce31988928c8b1bac32281cf0e051bce37e84470de51ece08887e88cfb090c2c542b58b3e30c409742078fce112c33e414f95ea17fc19d821d057609dc103820b0492053c1bb425d84fa09ec15a825c8a4b0e2c02283a882eb18743ee833702ea14943c8474f8e9e3082396c72d0f651dfe110804505ed1b8e20d85048a53129c28e877f0975067e57285350a1214a433c87b7033e1b8a028c5cd00a1113629b8529089a2fba428cc1b0a6d1fa623a87e8909b0cec1894397872e21ea3f4c1e3104629cc04b40518baa008c028472d90ca21ac396863f0fd11eee0f785d100d61ea2029c05314c11ea652c81c102b11ab61108b168cdf214c22586ac889b111c226866e8ec71eec22387a88ea31d4442687648ea3111c3b1474d8ea2111c3a6484d888e1dca416c2bb1695202e205840d028920264ba814111d9070e0e181c10a9d1efe2ca82768f3f215c22388848c5705c431547978f2e1e7a3d6c7ad0a691ebe36985348f5b142429485270f5e1e945a387c68da7149c369475590e611ec43e41bd81ea06f4090c12105e11cd608a82210436006208ac2ef05ee04542e640198032173417846e585a629443728b4d14ad1b961698a5115b20c9a009c2d500251b4e29487be8d6301fc35846398c7209da358c103120d1aa605d83430f591a9e0a8837a8d27222408c4681815602fc21640dd81be03742164663888e20b2330c6a5142d171e2e3880a82ab05540ab8067172d18e65e78278828723dc4af814313550d6e05680bd03f10816298835b040918de353884c8c67213c22586a88c5710cc234408b81160302313c6610ec5187e442844d0d61186e07481788c2b2d5c20c85dc8c1f220422686ac85bb0b745b142f58a620d5417a836a8c1314e455d41f183e229c22fcc2d305de088452b8a6109fb03a408c448989fa2842243c33910dd12060db8a7903e90e0e5168a1d13b227241c18a22839b07340c643f1890e12221f7c6090c1d0bd600d8c04856f02ac525429182d20ada036c37500d909be137829107da0fac499429193fe0fc449a426f926e282c1f78a00840b12042a741d791a626820eac15b02ae075c099401380260bd201ec1d5068a304416980b503ca2d741778b03103a302c530826f007a081414881db03d6042c181802904ae0f742fc460f868a181c40e8c0b0da60b040fa45e78582179a304c46b0c0f0d145ae81e505a620746058af5057205ea301c0d90131003600688708bfb003439a4435801a10d2219c00d086517ee00688ce80db00340364219801a08622fcc00d101117d60068a86864b003419245f3801a1a4a2bdc00d0af5011e00680468bdf00343404271801a09c22f3c00d15490afe00682be856f003415b45d7801a2d9a2dfc00d0b7d17560068c4e83c300340f045d3801a21422e6c00d1749109600684248a73003429c45cb801a30322c7c00d0b1d036e00680da8b93003456745c3801a293a251c00d1569115600686e481830034060438d801a2902014c00d0051047626f811c86770b4c57a42fb80aa2b72142c3a115c22baa0e9c34b1645067e2258c24827b14c442d411d850a140208bc20f157502de1e58a82816b00342988662814f01f40cf405784a22f9c44a4055801a170a029c10b00a300343aa401b801a086c29c84b10869006600681151751005e2298146801b045c00b800d003611d41d440178946005c05a80570486029c08b84a305760d9c05b805500a6014400c82f714a225b44dc88dd04aa04f44dd899706ea063c4e082fb051a261a02bc057002d02d65018017041e015c028811705ee014c0cd814680af11541c685d6802f015c22281d300ae128c1218445001a115400b811d014e0aec02a805312de0dd418480b5127a179a05ac05300aa029c251800d08aa005c08e896f06ea0c2417d80b50bf5074e05384550bae28f40e94057801a115400b811d09460a8c02b805300a20f1c09c841b0a0a17520e9c1d30b99045e006801708aa174c08b833b12de310c0298051094204e219dc4550ba6029c2e481d3867601540298309065e11540e945c98b9a172c16385c905cd174e25185d30bc3090c17b428f84862aea001c28f0005174e22a8017001a04621c1c3831875115631385d308aa30622e9c0a7127a2b9419d862a8ba307bc1bd44a38ba6174425180a68ba3174c2e8861b014e106c5c18a6f093d128e251837e8ba717842e985d108aa0e362f7838d0a6917862e985d100ae015402885e1078e0e6c124820f0bde186c57584bf0c2917be2918b61125d178622285d100aa0144124820f189a187a2ecc0d70a69174e2e885d30bb2029c02a8051016a23ac124820f18960d8431b45d980aa01440068019044609222e9cb410ba318cc31c805500a2182412441d594c2054460541d38bae17542ec8a770ba502760ea809d03a51156053805300a207bc2288158871b27142e841e585a61e7208fc45507bd029e053860e816b2e142fc40a7814e181c029805113ca047c2f985d7016a079422885ef02b10796303811f13ca17cc05385d7016a014c02881e5022217bc0a941e58c36181c08f89e50be6029c2eb80b516ca0dba05ac05500a60cbc18485fb0662180c5308b5d01f604440ae85e1016a)) (q (ReplayFast.packedGroup 6 0xcbc52186df152a204c09d8453048a04e432c85d90cee21f4362424f95420012086c8cb108e21b42da88c081db22a442388c1133221b2045c0ed000a1cb4086808b067e2dcc30f8303046a2ee2045c0ed0e5a04ec229810d000a087410d872714861f54279808b065e05f41b3807500f602cc496846f0486093c31186fd173e18b2045c00501da1cb408684530e4e0d243ea821d068e0cbc304808b0f6e04ec2ec408b874e10943bf8c51075e022c1fb47d5843a086c5218347044202e410e821b14860d1c42d477f848a0f1a05cc4b1102602e427d472d81da0014176821d04361e8c021845302761cb41978347148608e418785150a46216c40c87d508da1dfa3eac5350f6f19440268671112e22cc44d472d8e5a00123bfc535090a1d66027804d14651cce1e984d88e4f1c9c396c23906111c9e0a4824306ed093e4fa8a31128628cc12789ea81db03b431fc63f1101198625884da89a312c426984d9053621ea240c84710662e9c415443590ba20dc4568b4511610c5e57c86c081db18fc318800505da086c110811901da03a42998661086a120452e832d09a211a418b837e8cc30014176863f04420464074813b043a083c3308303065a0cbc125871b0c9f193c338471b82763072377c42504e60fda330c63f09011956122814686070c0c1bb444988921b22327c6550c9e11b432f88a90e1e1b24615886c8c9f193c46388c110da2d1442346558ca211b432a465f973e195e38486c310c630ac4514655918a229c46687591169193e5cf864e8ca3211445f88c5168a21a2327c83f04d61c22307c60f0d8d020602680808c7f090c002461f82d215ea2dbc8a30aee218a2bdc34316b914f644488c083b31c3443488a70d8e1bbc45a40db8726227a002c2f705de146455d863101b601a40ec80050bfa0dfc0cd8870863b0e9c1e78398809f2b4444e4005863a076417b82ef0a32147416a8abb0c62036c3b7851f078a08fc1e183bf07720e6409d8277009e001218ec31d05de146409d845315760ad431881d905ee147416a80db0ede0194034851f14a208fc1e183bf07720e6429e83dd09e6001229ec13b08a614f45218aa303f61eb43e0453d81f611d408ac13b08a6025c4958114863b076455d8a510901076612380da835f1ff454187f681b70bbc55d82d501b61c0a08ac727087e1c6c39940db85de146455d863105720b0406d8115056a114c09d81af075e17f406081d9028e11bc2428660835f036c17785190276114c55d82b5057218c452882d50576095408a82c10a3a147c0d785f5069e17f403683e1028e0c741cc83a70f5a115636283b38d821a445e5869e863b0e242bd83c6835f04ec22982b9057608cc160851d0a3e0c7427981af07320eec00241af871211d40d7431d84aa22920d7c51d0a3e0f1c1cc8b2d0af503d63a488c90ffe1f5c31f88cc81b7294417782d505720aec12a82a30a322aec318851d0a3e0bdc5f980f514a62a04562837500da036c119885b08a606bc62883b3076a11a41fb853d0b6e1a9422a831d009a225c36088b30d8d0c76307861f0a0a2db418e45b787ee09bc2db804d10861c9441d88b3108914f60fd87af10e506be177851901ea294417b8abb0c6201b415c8a5301b6291c28e82bb05aa0954540885b08a608cc1ba813b05760bdc5f98a5105de0b5415c825515760d9c0fd81af00061eda0d7c9030a7a06bc3ec87d4890f126c45844558c9e194432b8655090e197a07ac2bb05ee294417782d5057209541608abb0c62146407d823d056a1e6c00a877f08a6051c07a85f5069e17f41f0872d0a962ab422a83c68e5b1fec56583c687c3147428c84ef0a96104426d40f58276114c151851f114a1edc0fd80f50daa1b7c1f084690e59229628e885a8e5b067c02685010e5a15dc453483584de20d244dc8bb163a2302444c70711421fd432687ca8ffb1ff43e94885950230c409546598cb219721b2cabb14a20d92440c19b06fd21f633f863f0d9104fe488813f1249196e0888b6881e3078c08880f086070c0c5ae46598cb2196c5d1865e90f72c4426c487797a20cfc0dd830890e70fdc43947fd91961c2c3fe864d114916fe12b825b015602ec05f85be84e709cc54f487384de1e9a438ca5306fd21be03d83d300a121ae2e98a4309b10506250837e800721ac437814112ee2434001897e90df24e45048003143121ae4ea814112e12196250837a90b7206426a485385360952409c4d509ae01ec02a4045808a1a4a3e8c5470a651ede33b8ae50cf103c6078837a87af0f5c23447ab85de0b5438146bf8e060dd43d446b39866055a34dc7a906f51a3e34d86bf0d66266434747a394ce251427e8bd08f372acc17b41af91d2239446b88fb0a7a06ba0fac0ab017607d23b3caef05a610d20adc2f102b6055c16b81db026503c617880f102a51c0e5e6837889030dfc24083788dfb1bf44404131951e04c42a746fd90ee226a36fc0bf15211b560e2892d017e0d920fec4df0101010e17782f1008607f214ac29509ed0a7e14f854c8da71d9c29a46b98f361b7c3c887ab0f6e058c609469d8da614da346c4b90a1a1102090cac70241082e28c891904161532343c32d0cd62c4a324ca511726083c3d1431d8d721074346415f82be0c72322c6490daa1a721f7c9ab063f19145e086871025014e16980528603) (ReplayFast.packedGroup 6 0x1c628e87330b99000e001806b00e211440f785d11696056415c81c104860d920a7c4510f7501c60388a5114c20d0c0a741db8e7606be579889682b71ba443488bf178e21120a7c1af02b601c4426800306762bbc0298a5114c21aa401282d314ae05dc0a78a51041e06aa0d7c00300e2056c19d86ad15de21340298a510d5200941698a5702ee009c29987670f5e14a41fa41ab809a06ac04088ad17d220ea0d5c8c9165e22fa0a7c3d1081e0d04630407180e2240455d81ab08da056c0d7820f009a053c32841af835601c455d820f02b6035c29a83f508da02020d5c1ab009e12140ad84f3009a286a0d5c0711576083c0ad80d70e9e14d43cf83f515f21d540ed407180e20aec10e81ae80e3056c038846d0356083c42880f5009a053a0d5c15b035e0a8c12782a30e9e1ebc3cf83f50b122c7c0d581da835f18c400186ad00a2009c035870283571414280849309c622ba0a7c4ff01021ee43fa88bb162a22f2040cb2f097e119457c83a110c101c6001808100d6196c0ad8071041e08740a787fd165e14f20a7cc1b0a6a1ba41fa8c27089501c604080030d5a18c4028802700d61afc001815b029e000c035815b0d5a18c4028808105de0b1432d8135090a009c12d84f3004a05e418186e90896013c0268071139a06bc27f89ed145e265448283fb051206ac01780cd0af9112e3cf83f51836162458f81db10ea1d5459d843115f50c0e24284f30f5e1d62127c0f5009a14020edca8d16da22bc22388608103000c356863100a2009c0ad8445049e076c10e825b089611b40208c1d06060cbc36f84f904860202181c15b03b608742228c1d01ea01345a7424f800611140ed821d08960c0c60e832f049d112e356806b0f650c0e0ad81db041e111412187af06ee013c3fe81c7165e126c45641db80061114356863100a2056c177851f0a3a0edc1de839907921ebc0268303112d056e0ad8a5114c2076c1a1c33f0e4d05ee0bd8bb302b1076e0ad8aef0006014c25880270d5a076c299876683b7076c0ad8a6114a22bbc001805314c60cec03583df0f520d0c1a081eb0ba60f6423b840f874e1bba1efc2d3064e0ca41298b0302f605620edc15b14c2000c0a881db06fd0f06423826b0e1d076e0ad824314a1056e001815b14ce042c55d821b0d5a076c0148079016202e4635429d8c2618a20edc15b1576086c533890103b6290c39341db8006076c035828f89621ccc26c885b071e0e2434083c683b7000c0ad8a6702a20dfc147815b80061ab4035815b05261eca0adc00300d6076c0ad829d088a076c001863105ee083c2ff86ad00a2009c268886f07ba0f7c52183c087bf13441ee83d9041e12c426a8a9507830ddc0e38c1d009e121c0768af911110a762f081db80061ab431880510962009c03581db043a29cc121837906fe290c36f81510e660374435838f07120f1a0edc00300d6076c131c2bb0f7e09220edc2ef0a32147c00186ad0c620144258806b14e60f0415c82630d36076c06083d90531098e00186ad0c620144177851f088a1a9c19786d5037a2bf43d7824f809e07fc44e40c784aa216a045c7470e16219c13188428007000c2ff808b03e20bdc1108a6714c211cc049821b056a11c4235824f053a2a841978a430ce216d409c889904820dfc49881c7099618cc0638202853b083c26487ae849f11143d78aa1065e16d42508b2b137d05060f8837906f60ae40ef80c08007022c127867d011611c400186eb003a022c12782ed00860a741a38349071a07c4060832f0f46103c10e8221041e03ec553814108d61dfc20a84a514ba071c3498523089619c402683df0a82080a225c4c90bb1103e04584710006093c176821d043607c422586eb00860074553829d06920d1c52180c1071a1dfc20b840f09ad112e127821d011611c400182ed01f61114021829d065e11ac121837f038e176433883df0406197c204c84510d2098c38643df8c961bec33f426f84de1bc44158c2b10650a761bc82350611000e127808b0cfa093c122800284e718cc2db4203908e21b4131870e8007022c1278631043a000c2fc8221023203a4176846b08e22a9c19682530af60e34012827304860dfc10186091836093c10784c90a69080e25084088007022c235814107be022c1bc824f0442086c318811901d20bb410e8a4306fe06dc2d4829d03e21b7c2f7832f04e6010c22583bb076a21442da800311c623e447388f1040623ba264c63315f218da225c14107be022c1bc824f0442046436f802508e22a9c1d8877e810302043384141811605041efc243049f022c17785190a3a11cc349806507820aec12743c195761eaa127c2ef0a3a022c16a8a5115761464239869300ca00fc00a80450572300415a83c1049e0cbc36f8375028e11ac23883df09f6136c2da8c1d189218cc1f1c44b0f61093e15c82a318d203ec0f8837b03be03041c6846b078e105c20784db049e312431983e30d561abc225c66f099a18da1f1c3f704de18242258824849f0fdc12743c19576022c52882ef0a3a0b5428c84730d263004151803f008a03ec22284c90dbe291c1e0846b08e213541f1824f84de1ebc423824f0ca1182613788308b6b192c35a8677165219fa264c86501150c0e5418bf50991093e28084e30b6d022e04582f105ae001410e8a670442298410d82b5049e)))) (q (q (ReplayFast.packedGroup 6 0x1e4c06e846d006601c409540dd80061e4c44c835f013603740a28141025610fc28481af113905160278485127e07fc4d781810e1d050614c807b07ba0142095c1410e5d037618d87f30dce0a5c3f1403390de0a6200bc04f090a264c4b1893f03061c02009c003002e004c1698a5114c200f457a820f044213f40a78329065a12b4197824b00660374363865d146a1a2206ec00305a62bd429d8c490d0a2c2c337403385a62bd45288a6108d6092c0db832f01f600cc238865511321114107873903ce0f02019c1b705a62bd40018555094a106c60d853518921a1451d866e8027005c0018013043a17fc3cd803f0066037433f86770d92192c326846b0d69037613d827d04960a8c06e8685099628e410340dd95ca0512019c013043a17fc3cd806500060d7c2cf8033025605ba019c017002617fc10e879b00ca000c2cf835f094200cc001812a8027000c009820f01ba19a40bb86c70cba1a2432585b5055631c4236869082ef05dc1b08c6c82ef313434141758d8e1f84361413d8e76150206ec01700060d7c009820f02ea091406e81c7027a05bc2228471033e19c410183650e7615042718371103505d62c98793189a1a14265833718d905be40489fa828b19a41b6868a8027005c001801308d619a42da87af0cde31b434284cb16f218ca009c00300261e6c032814505ee0d7c2cf812b006505160f98a4918b904ae428879281bb00cc02182ed153502160e581c91029005e06e8221043a083c0018245010a0b4c530814f007a04640b78329065a0cbc1258017028a04ac0ba860f03722e7c5a0844882eb07dc3278c4d07dd04ae222864f15ca05da00bc1f7002d02161078085025605d457c81b98d2e1b0a0bac4bb033e12a4361412b8cd206e2042c35f03ee05d417889bf05ae2f7c09580a901262a6c0fb80850db505d60fb80fb05da010c0a3844502e903763cd80650006114c06e871b03c9037617b81f701b9079e5cf85b683730d7c0fb81b883cb1b0c33b86890d922de4363417586be00cc3c98ae302e906f605d80a9000906e618f89a282ef28f433c414f85a6298427e8af0828b19d43398b9f0cf105064338b1b0fd504f60da888482631e4c02689fc81e31bc43f288331692200a06ec59f028d022e55b81fb0cd901b605d80a90585011e0bb8af0807b2f7c2e28328800b0b0c62e4003800604f40028473029e0014238803c808b2cbc57c88c2807b0014001863103e201b40dc847f084e011410e830117d6088401e85390b9a0bc4023852308d603ec0498aa707ca0374252877f038e1fec2a88375011603c429a86430d4629ac10340f18d8a1ad433f86c10d222cdc32e408b81e2312431983e3113207f404540f18a6a09ba06ec4a114f901b60018631000a07c41808045044200f429c821b0b9a0bc40238515043a01b42a38a4309a901c65f0843e80db050423f84ef0aa1011e2fa85fd0d260d341a7847f049e2972022c03d00060c04318800503e20bdc17785190a3a0b542e6846b0bea01142fe876f0e0600fc1a6834f101611fc15d806d1802051425283e10ada11c422287af0c1100f600183010c6200140f88025002a04642ff82f705e2147c28c851d08d617d42fe8465069a0d3c23f83af028a13742b68399074e091409883bd027200f462484550f6219bc4598636807b1a3c3d783b2800b001403580f1000a000c01e86ad0c620144539807101ba08740498047074e06f428c82f1037202fc0f241b98bae0de415c81b8837b17d42fe834d069e202c1e783f6808f000c01e8a730d5a014406e802708ee10cc0de80bd0242011a0deca730bae2a8206ec00305de147c28c851d0bea17f40de83af008e0c7423b404789060f5a002c631000a086c11080470a320bc40f380290032114c06e8453027603ec291820f04860a241bf8379076207d40db84250efe0e6c29a844281bb2a9c14483b101ba1dfa0f3c04703ce146431f82f083cf0094023851905e20014110811883cb02f41e7840e8373175c060829506f606e42a84047800a01c410d82210c62011c01480190b9a0bc452e8692808f000c31885f5069e0d34002821d00e2086c2df81e5004a0c0c0f384530bfa0ebc405877f074e011c1768005056a114c09d824502721eb43574303800618c42fa834f069a0014204845306060e9c21283c7071e0ebc12183f70b920dfa181c00504420ad40018631043a01c420485f5069a083c121837f038e21c404d8453004a046409c813b08ee13dc06e854b08f21184181849b07361aec35b4303893620d459786b680e318c400180710d5a00f4539805108ca146457a82ef1542009c1814465896217f4225c4ef07b2134a204c069048221c42eb837880e3001410e821b0c62000c03884090e6a112c23786068897079c55083038a8e290c18185d6881301c40018005043a086c1808aa10a8e290c3a54071800a087410d8631000617ec2fa8a4300e21cd40f385fd09de0c0e1ec866080e3000c31885f5069e0d34002821d043617ec5218221041e0c0c09d84530812109403882f101f60464012828907621dfc1cd844388860d061a0885e8813000c1818631000a17d414485d70582000c3188005043a17ec2fa821b1486088404d8453027624c439c43658e9210243634343911a0d0657c8892860704ec3d74289848621c2127c4ef0289) (q (ReplayFast.packedGroup 6 0x4ec299838b157e0f1c34080130f06308c1b14013807a0ca40c781470115003e005800514c20b4c001800f032e0ca2007ca9505422efa005c0050006002c009873500f2003c00e8475122e204c34e800f00f20d7c02687930752011c31a40ab90061e9c3928b7b1085011e50f89e901ee29d45d74013800a11d40028013070e0e4c055800b00060d7c1db83b509a61a743c9804d143e28a45168121087604ec08889648027000c009869d00160d7c0984013801612c426980050712002c00183d907ba0f241c0835f002608742ff80470b2a067413e824701be0f1c22287af0f26194421a8481083a28844eb89c7187628a2009c0050712002c1ee800306be02f40638af7164a01ac162824304721dfc2228013090a30740278a2513b627cc51788fd0fbe289a063c00b017a0e24001835f08a61dfc1e382ef047e0b1409d8013070502f625880270d02031a005c005001602f439a80b1082e13ea05ec4f300160e4c00280ab082e2fe2055c07b071e1cd2012caa30e65002e00584750009006605580ad09f5002e002800b00322bdc59282d7022209140ea4019800a002c57b851d0a3e00941de84f3073231ac39a400b804a0014279800b00ca0efc12282ef0a3e147416a839918d60062005c453017a0e6c001835f0276002c4fd40bd878e103405e4025800a0094592807b0e6a0e2420980db017a1dfa06dc005004a2bdc162807b0e6a000c22284dd09e60f7400987ad027a03b2012c025000a17fc10e83ad008f067413d4025800a01ec39a8027004a104c2298047017b1a0427d4047800a01ec39a801507121dfc1e382f700d2091c07d84f307ba0452012c4cf04b5004e07a8592800b0014577801300a6036c19d8003004a13d437280bb02dd009606d846d0006004c0028aef00a602f41698025082e011c05d84fa817b036c23880bc80cf019c0f68158817b054406d800515de004c029802714a20cec16986ad000605bc05d84ad0c56050405e86e482df0094169846d008d0506002801302a2036c57780530676000c05d86e50962050428b83a7073105060028aef0026014c19d800301761b9425881510d5a009c16984ad0c56298422280fb0a4210bc60e843f10ba050442c847b10d9054606d800515de004c029802506760b4c356800310de0f4437280bb008d036e0028aef0026014c16980db00260544228806b000a2944577805306760b4c299838b078e05bc52b8b0316ed05be00986ad000a29440a8853308a201ac5778053004a0cec16980030036029402340db8722036a0a8c013000a1ab4528820f15de014c01282d308ee14cc00d869d03550506403886d0bb61ed2090c85d10d2107441540bd848a02961ef81b70f5101860b18ad28017164c5a98796800b002c2388005043a097c001835f002604d4171806b014a1a743c98060814b004c005806b0006001410e8af50a3a1ab448b801700a2092c2ca82490546026c42880a5073602f45a98032817b1fe440d8a390f9d029622883c70836141444c409b871e026a00bc2cd04ed002e00986ad000a002c48b805115ea087412f800306be04d4171806b074e029434e84f30f2601344e58a1f11fe00dc00b40a5874e147428f886f0732026e1d78bf88017004c002821d04be000c1af813505c6002c34e879300d6018602684f3139623fc017801780c2157c2ab8215163208044ee859513d1002e00986ad000a245c0288af50a3a147c23b83dd09a62fe405e8419024211a2002c01708e2000c0028593001600ce3fa88bf102e230443f88ba8017002c5a087cc80172d043e38b9f0f91001600180050d3a01343c9815114ea232c4368bcb108d001600b8003000a083c23584bf09762be4283850f01ee14d40058032800b000c00b80130d5a026c17b82ef01f60b1428e82d501ba186c07a8141000a1a34005c4390742002c57d80f716821e92005c84101ee14bc3d3400580d603d4248835f026a1ae405281ff0a5a150423c8407080a001413f800b02de2d4c5a08862801724a44c488df035a002a0b7c4b7006e144c22785b90b4616f42b1806111b206b422b847c82831eb42db8651173e21b42bb88a881eb1e4c3cb80f5183612a43698b5281eb18743ee8335066e1e4206ec51f0a320502052cb4110d900ce5a086b8802f000c1af80330436005c06e869d04b61e4c23680a481bb005c00980330442086c43780dd0a3a12c417885d5021602e603c80b10171005e00180170d3a1e4c07a81db1139054634e804d118e206c5dd87ce814b013c24289e703fe2eba00bc0330082004c03582210436083c001835f10a21e4c00b80a500d605bc29e814f897e052e57c80f6802f005c31485d4802f04d4012814f02f2013c2428017132623f449f81510296030c01589af1302060455785a50bb61c3a0b7c4b107ba0a3c269829b018d053e258802107ba10cc2998298814b17540528b20828b2be458688c281bb136442984d28067004c17b82ef022603740a7800306be1a740198793028a03d20a7c06b17e60664049824902b202ac104414585de0b5412d804d09e6272c4f48941175e099433240338d3a000c3c9801301ba0bbc28e85190a3e0bdc089835f0066050404d8485009e28ac0ff893f0e82211c03f870e82572d043b140dd85de004c17b811301f611140a8851d0a320b1428f8003183a) (ReplayFast.packedGroup 6 0x12c41ee80f70036026c1258021002629841698af514a2083c07d80be81370cb40cc832680cf1c3442281570e91009e00180210026203c1698af514c203ec09d8177030210d40768128803b004c528821b05a62bd453080db0d0e094c12580fb041e2bbc010847700ce0014052805308a212c4013809b06a600741cd816e814b0084033801305a62984343824b14a22bd4110820f000613f4194832f01f219c451a811680cf11dc0098a5104360b4c57a8a6101b61a1c1108aef0042000c1b580b900a601ac22880a509620f7c5588a590896019c2c740b989fa0ca419780f90172045a05fc01d00871b6457c888c804f0b4c530868714a22d745d9817b046e0c2200ec11910761c1c13587428027007407d801300060084013820f0083051401940278026007e55d8004802f299c00240138026010400e8113003e087457a82d50416005a00fc0210026000c00e80fb003e203c0ad8893017e137c44b401f803a004c02081130042007c168853102a211ac102804300d611441c68525078e2afc028401f80260084001846b025d004e020801d0042004c10e8113002e092c4808003101e037c3f840138026010400e8021111a224c57c820f0216044c01080f100aa0374177401380820074010810b0226004c168853101e204f2009c147008201ac00e81130216008400180fb101e05540ad814b15f202fc26e801f041e204c2ca8012803f044c00f802682971fe438488a30d421f3a0a3c041003a008400180fb02aa018410781458296046625e850d09521104431406188a201ac00182ef0a320b540de818f15622964124806706ba16642a6401d94ce0072023c04702960512023c8bd117e22ec60a80471179007603080210bfe000c407801d03560bdc10781190742051208cc1190f9504be40788990356060c00e81ad02320e845a987f90d42228a08cc8bd0fea2dec3a1406194ce0182078c6170c7618345a2863480c317fc020806105ee0bc4110851d01b9018601080f1000617fc07c806105ee083c0a740f1808203c40358ae903ba1aca078c4510081018641d87f50e0e22b4450874300fe0182021c63d0bc618142f4860d0c0218ba020c04100860b5c08c803b05a204bc010800301e211ac0fb8453028e1aba078c0f10083010c2ff82d100820bda056c0a9015a0fc2098c20f0685010e0c68af50042000c07c811705de010c23581f70276114c35780ed0262051c1558241134106be0d7888c831b0bc4078c0fb0042000c44681cd10aa06340784179911a2be43198656822f060436340418082083c001802102f2226408b81c8839b1a443618b450d3d072618b86c282f305e434440f581ea07620dcc435039e22640948434835f20c45e38854835b1e643e587190f862cdc3e941ab8f6a219c3978b7b0fd5067e25f888c83330c8c3e884da832f1a44361869f168a1b020c7c23316fa0a7a0bbc1770d1106365f08bdc83071b2c3858709099a1c1a0c0c70d03920d920bcc7210dda200c358880682ef1974348864b039a1af20abc5af0319045e08b81c90e0105560aa8816817b208440b80bd1035055645087070fea1a843e54141892a205207ac0f5017104c639287450e5e2d143a14129893e0dcc3dc40b9961602e41b740bf89fe2ffc3dc40bb84aa290c05d80bf09e204a207ac0f5022d04a6247855281eb03b407a40f981f2205a08bc36f06e61c7c1988718822b03b41b940f99036200c5a2880681eb19fc1988676817302e432e40218042240434e408188da036a010c53b00060084040814113161322040c0f90d3a0b440408a5104362e4453080db0a76000c2358a51041e11b40aa4081822e0084001853b01ea11c4001869d01f20084040880d1116223c08a8886822f055c107869d1722000c29d846d08d60552010c0f90d3a2e2401080f90a761a74168800305de083c10387b10d0a31244b9866e80431a7429d84450a6204a416880f9022e04c400f8021096a2dfa098c69d18e604c4013c02700a104c634e80030a761114298812918e60b440a8802907162afc0ab8239061e0c2c09881c102df0e343bf415795761a72094c2d1021604a417941518a620d64118830a822f1a7407c853b08d60fd42368081822e020207cc0f914a21a740a8813e82ab0fd42e386f3147e16241558af918e2198c41441518a620d545ed414198da081c342866f10fe18ca07cc0f9027f035c29b40f581ae1e7c07a85c7147e0cd45cf87550a8504c622285c7147e162403582ab0dc60f1a07cc0f90a762e1431940f98d3a14ec63980f91576086c533810b041e14c41688131004210dc29084a709761882098c531026104a609482dd046e055a09ec055026214840138a4c82630154014839509a61364278825481f331cc5c88531088a0b44001846b053a2aec10d801b0866042c094815501f104862938886822b21fc2718bff0e3903de5288aef05a20bd207ac7e7088e1fba076c1cf03921c1206fca390f81036e5f680c71625021634480850dd9031e05d82570cd5022e344808b0e4102f640f84cd0e4102e60e486ca81570aac44c408b827e238413381d6801712cc00540478fea09343a1400b81720152002c00508e6002a00ec0ab0fc9004e6008248801f02fc5df400b8016294411c8245048600141698af506262bbc39a800f09ea298457b800308a6))) (q (q (ReplayFast.packedGroup 6 0x6ec4c8828d0502278c4d58c01036a1702020c23d000f0be41bc834901ae04ec22980410622046c0cd8006808323dc4f7833f068e0d9c063895f060e00b40208c3f0b0602f2045c5170115035e1bc833f06ce0be42c8813b08a623dc4be80c7023605f40cd80011355031e47b89ef019625f40638139014206c40318a170aca24b420584190b3a122415940c792fa23dc17c813912be0cf407081228183092409680230022088a05fc1a3034225f40dd8990817b27544f7828311ee092406582b104be2c445c789308177010c36b40b986f6077c60b40018b0a000434c40998cba1a4408d86d70132209c32540ad861205241bd40ab8e5e041c36540a5896205ac02a8219011e2a4a04dc69f10ba072c37c408b8a36147c079408585b22b6a038c787160a1db2036c0030492083c57c82eb0f11019e0808645173e191a030c1df188d014e03c82748083008c16d822f158500f612388ec806f05ac196402987a600a2019c6dd04862a4a012c0330db9007e42485d28037000c00f401380a6004c09f8025006e23ac2ee84dd0a6217ec30a8b5706960104293801b05461404445401b89ba006c1bb8225046228dc27481eb098617cc62a4037802600f2012c05300260e5c29d401380a604fc29d801311d601b42264013827e004c012803700ce1c8c109806080cf177426e806704262fa439b406797d212ec2548890806f00942e78b410e29009609f8013000600942ee84dd0eb62fa43bb40258006014c09f853b00261d6c0018025103a0a8c5fd8776804b000c38880030eae1dd40018af904222d4c1ce8037088e0094033874d0bd62fa45fd82cf09ca139c13082ad02bd004e029813f00e2004c2e785e50169004e02980128103084c134407180061e043ae8003168a1d92009c5cf002501b6035826280cf1b4414286ce80c312ec254882e80a71a7402981ef00c20d2c1bd406180ce1a74029882d157601841b0877a80a71a7455d806d11d6014c29d406d86c2035c636853480cf0d8444740618b9e0d845b88731020e1b32029c6530c6e173c313405189621cca023c0770649011606c827080870d840804041915622e45f48838804b00943af403d8f7a14da01dc25102fe2e32019c25100ae0cac11684130521009e128885a804b1e14142876a8043137461c401f8a6e149c3ba86ff17ae213a00ec1e306fd006e1248377029a0c2200bcc0b0bf6064c52a401396821c5a005c82b00fe1cba002c4f109de0302001c01308ea004c002800b1576086c533890105a60204002800b002e00844808abb0442083c53382d315de004c001801b00a621bc25884f517f20064206809307ee0e6c0cf401b81f613f4196832908da092c1978671008209a40558684802f2aec110890105a614c41aa8c0301ee03bc186400b800a0b4c009802100362bdc00b821d15da11c423780fb0015005e002801b002e1e3200dc01b0676001200dc017000a0b4c0108003003a02f417882ef01f6083c52b815d111a1c0414b8af91161005e00b84750025002e09d800a802f001419d801308da004c002801705a60bbc10782f101f60084001847100821114374806b111a0f7c57c832f0f52206c3a281c706e1005e0108013000a11c409d8a6101f611b400b820f0081005e169802108a604ec530803d01f6000c0fb801b065e2d7458984fd00da29ec01d808b00e2005a00dc071004e21a200bc69f10d204543974005802611d4002400b80e22152002c01b004200140018017041e002a00bc01b003d002e0228032800b004c001801b000a240401080170086042c089800b18d60094028404381f611b444c889d04e6138c39c8bff101d005e00b801b8026006c2388003002617fc07d8901004211b4030401b804204c455d801308da0084001804701f6019c00d820f0085019e39086ed102e1e8440d87e310220b3c0b18af9164e062a00dc04701f60084001801b00c31fc4380885500c2050443c406190aa21e424a81630f2a1f1200dc04700c2006a023c02100060bdc10780430e52205a021c14b00862be4383404382962be43fa87cb0d42228200dc0130042006c107846d02f1006e55d801a804f01c440386f90e5e1a7c15581608037004c00e846d0006008407a86ed0fc60214408801b14d50076238801280371bb43448103100d004e009801b05a62bdc57a8021000603e400e819708e606e200ecc4911320aac61686488037004c00e85ff15ea0b5410e801b033a097200ec01d041e008400d8046803b0074010801305ee03ec592804280370084001801b000a299c0138aba808301c41a04027841e03ec020401b803a004c010801b0bfe0a4c033401b8042009c5338abb01f6083c00d4027803a004c0108003004e2bdc08886ad0a32147416a82d700d603c439a846f089602b405d8097102613c40f08822804f0074010802700cf03ec021c13b035d009e01082f7041e053c446401d88e6004a00dc04302322232009c01314a20b4c57a801d14c2006c07d820f0042043402680bf0f162f5200ec067003a004c53080fb14a2083c1698af515de008401380530136092c05f409b87ba12c426c406788d6007200dc01d00260b4c57a8a510436298401080030036295c063817302ba119c40780fb086a019c14b81828037004c00e8a5104422bbc23582d315ea298401380530216) (ReplayFast.packedGroup 6 0xf6176883c80771fc442a8bb70ef100d6197854f0a9a11e426e849d06d2140a018ca99041e0db44c18aaa805b2b6c128822d00ae05fc028851906562c1c20982bf148e011a00cc251045a015c0bf8b9b082600645238638804311ec5d380210a7d00ae15d827680230cfc56a400b85820044205802b03d2002a015c4a308e600c2008c0110056078c12388da802300ac008824711e2105401a80af08e617dc0e9846f09150046016802b026a05f41b3803b00820ffc00885ab0b5a161c542804301a2069401e4041848e23e4260823d11c500460e2802d00760e14015813502fa0aec1b383ff0b5616b42c38a850082010c06881a3048e004446a404391ea285411d824113a62d6c4e14041826a0be402080d111ea285411d858d13a5010617c80a1034608ac12388d5060a238a01dc549164500d60f18415008500b6015804f11e500ae02781e3026a05f415d82c105720d9c02c80410056016c03185630b0e00b40e881a5034200d44c789f900ee2ae42e18415141e281c2bc8011060a274201ac13503c6010402d80630ac6161c1b3817d005a02740e881a1034a15742c0856f00560aec1d5849100b2004417c81d3006a123420a89f7131a0c1418380d518ae273c52d89e0805b078c02789a7026a078c020805b00c6157c2b5817d005a2c2401d80490832179c03a891e8093078c4d6403b82fa04d40f1804100b6018c2af856b005a2c2401d89a5123e105403a85e68077078c2bc823d133500460998ab100221fa2016c1e3135100ae0208059009e078c0be82bb0582054c087802b013e032406180cd007626cc4918075032a025c2f3898507d2105420c89b1136e0e1401685a70ae216cc07283cd062a13142638c0f133d00b6400823d133900ae0f1805902a60104027813502fa0b04031855f0ad62c8c015802d00ee06542f385c300c210544d38049161226a2024c9210af208f448d402d80562c8c09a80630abe15ac2ae804f03c605f415d82b9005a1524033806900920192034c98516122452024c0610afe01240d480e508060c54145820d133e2c2448e406783c6269a016c02b164604d403185670b42078c02c8159088a054c0878041009e11e415d82c100ea025c2f385c307d20fe420a802d1366126c210402d857601640f18153021e0b0404b813500c6159c2d0855d0b6215bc15c89a5135a0fa41c283ff079a131426f84c70846267c238802c805704d403185630b0e05f41b381d1085606844b3813500c6158c2c3817d06ce10ac591855f0ad6078c02c81530082013c1608077032a179c2e1841512f200ac489890f0af208f4485402b8056020c1f6897a80cb25ac584890880c326d4493802b02ce26da020c1e30081016e06480cd1351013e0f1807b0822010e2f38041838a0dea01dc0c9019a25aa01ac007062500c6059800b88ea10b2003c2d9067e26f4001800b0ba2001a005c33f06f6002c16c89bd0006078c003400b867e0de416c89bd016a00ec57f8bd1067e002c00d8031006a2834301893b008228141f683bb1425010641f884516da211a018c2d9137a02d40188bd080171df400d800a806b11b401a400b85b22f440e389bd016a000c0ae8aff009e11b438081890016010407e87608083061c03f80ab0e2500ee01d833f06f22c8c11e887680770cfc1bd8bd106f20b644de81b30bce0f6c01acbb3047a0c22018c463090900be3798700805b0c4c12c4025868a009401d402395ce147444a40138426000c3a9400993be0ca2003c00100b6001c00080b50026008c1a38349071a091c43b858b0012010c1e2804080130d9c17c86d7129e254c4ae828301a6002412f82b10b362a5c1138245129900264a9894f0ab6241c14182f9048a253400482268047004c000806515aa01a40f4809307860f141dc83bf08e2006c04c86d712ba257c4ac8957006a241a009c00108e600040038023069200c42f383f906ea0aec1a3838d10ee02d4248802d008623444ae8243129a004c1f48320805b0fe436b894f11a225744a4808b005e19ec016402f83760c1c0968191128e316c4a6806f034225440178287014500c6000800700460d1c1a4838d065e21dc05a84910b16019c468895d0062010400080b5000e008c197858b00ce01b4446403192a6032c4a783bd076e255c4ac80310af20ff44b0856118ce0fac4ad4023816a0d9c0f483090376018401180bb05f2253c4aa8947051a2542011cad510ee300401180b880c32b5418480610181001e000800700b711cc08d4007847e02d462f833f0b22001c2398139005a010c020c95f040e165c313402d8dae19fc2cb8666800f08c462f8349071a0cfc05a802d047a12441b3858b008623444a9800712b900b62c8832f005a0dd44df8174805b0e3424883670b161b5c4ae86d712a62344003c239077a0edc4a6895712b200bc1f383fd0ac215941f5859d12b60314633896080030be4000813b08a6001c07d8c530236039c074817d016a25f44c8846f090a285c3b88597024d001e05a8001048e114c09d895f06f204ec229800708de0cbc0334007890a285c3528771020a2cec42b4001816a0d9c17c80070576010409d845311ee00b408d817d015a0d241ba8311135600044be402d8276114c47b887706ce257c01680bd06ea26ac0a180bf00b605f429d86d6817b275417c830913f6)) (q (ReplayFast.packedGroup 6 0x16402180eb002e1dca003c473000d0126070811905c9010e00f80a48083007c0528017802e010c1978040808711d40214021894e141c0104043842616ec07283a100e9005e1098367000a022c2dd8043017a11cc00b80488087022c10982d900820dbc1b6807505d60b940e380cf054a0e8c1cf80fb01fe0b2c021832d02ba2c3c22f81a70802040403c404384960c8c0538b8a80830b64045801f02fa0ca4193815d04960164109807501022c3c1d083a3073e0aa422f8b8b0f1a100404184c50ad1008e0118064806f2c2c06540238112001405d852b08e6212c0458005017611ec5b54007803e0c4c00384750116001407880230176022407380cd08f614b46228bf7038e0cbc1bd402381e211d4009808b003e00141898007166a044c0f1801d06f60a8c1978017018a2fec061401788f607fa009c08b08ea000c3b98005016611ec3bb80e10932000c02040058116007c085847300460c4c02183c9000a147426c824b002e0142002c00500860f2400f810b00ca11cc0018023062613643ce8327065a0164253832f02ba013c23a81270026116a002c01f0216008c0028475049600da002c72b137a01fc00f847306260d140028b8680272eac00980d080a311d401b401380b201940398af900a2004c54480a280e702bc3bb81110b7501461b884971475013e0648c350ee5010e00f810b0006116423c807f181201ec02780ec806f01940018059024e2eac0588013015e28d4068402388e6300c09482d90e560d542988bc900c22b0200fc47508e6007c045805901ee037c07880f907420fca00fc01f0046026200fc473011603dc23a803700b2007c04c84e1008602dc06c40438132301c06f401f806e0164021825115ce018c19580730a3a0b4c16c832f003e03b40288048808703c405f815d00ee00dc22e80430792023c04c40bf88ea037a021c3cb08ba03c201bc08b0266026423a80c3017e03f406280c704a200dc27f8bfb09ba0a8c02182fa826704cc23a80c2826702ec21881031489031e062841d017d012605f80eb0092031a098c107014104be00180ec8207040c060402587aa0092096c171004904ae1ee8024825305b4012400d86ea0032093c06500b2043c5a94047852e011c52f41258176033419c80b48247016410980a482432be4032411981c2084c071411785ca02ca01bc2e1006d043619782d9065a0db40ae80ad021a062a08ac0e701c230bc06c405980b22232039c05900e5013e02c804e80db0164036411380b21aba02dc05900b5004e02c80128077016401d411180b21cf204dc0590135043e02c8c64809b0164026410d80b21bd2085c0590d29040e02c8bf08203016431240fd80b2190207cc05910a903de02c889881eb01643e040f380b21fc2078c059110503b602c877881d7016440a40e780b220aa072c0590f4d038e02c872481c301643b040df80b220c206ec0591005036e02c884481b3016441b40d780b2182a06ac0590e19034e02c876c81a301643d040cd80b21ed2065c0590e5d032602c873e818f01643e240c580b22332061c059108d030602c889c817f016445b40bd80b21f6a05dc05910d902e602c87e4816b01643f540b380b21e3a058c0590e3102be02c87d6815b016437640ab80b21c3a052c0590e71028e02c871281430164380409f80b21b8204ec0590df1026602c8896812f0a9c1994093806a00c2047c0a51129022e237802481130164434407b80b2203a03acc63097901ce271889280930124039407180fe17ea033c3350061012629584a917022eec59f833705fe0dbc5f280e309da13ac09b8070805b2de4016402384a201d413d86dd057a087c024802300f6019a024c25100ea09ec10f86dd057a01dc024407580ea02240478067009305ac0b4804880ff2f4c001877917a6224c5f1807f0a62024c3e58b450115024e5f1807f08d62dd4449852308e20b1c04b8b451672024a04bcbad1075024e2398706811711c43d3407f811601fc56b408b812611b4045809300fe215404b857308de1c02049c07f16ea024c42a843d012f20c41d0888c8127215404585310f8211d45d087008117000c3bc407f80fe215403f888d11262d4c03f888d0006010429887c1058e224c291843915f501fe298812a80c3153c20c854c8017002c00e400580c20012006c1b70ed1002615b835b001a07e40048353065101ce5dd85db080e0cdc163836d06de16ec17e80cf034e01ca032c89300b30164090853680b3016429b80030a4e1dd202cc53b0a6e149c285850705ce016425c402d80ca00b203cc0650ab101ce032822880e30194092404b80ca012a037c0650ae901b64df81530d5d013e44688990e72013c380847308ea220c39c889917fa20c2012c8790dee14da00cc34500320d140128251171a08b4044832b037e0012034c21716022bca033cae704a20b8419583570091007e3f68251003d0196032861900de01cc22f861080cb000c032846f0bbd01962f88adf0c21018e03c807b016202cc637402980f600a2030c2c116a1016e39d889c80b310ec427405188f61512016c33717ca0dbc157802c807b03ac01e402d858e2eec2ed85bb05fa101c0d38228803300b400c404f84260aac13682eb030a0dca00dc01b0dad012600282fa80271c6400987ca808f05745af4043811e09e2020c75100e1) (ReplayFast.packedGroup 5 0x4bc005800f000202640018005002203dc004801301f2041c174820f000d00060008003000a003407c80a1020e2f64003400f80e2000a005c0f300020b2407c8b390141000607b8003000201fc007800b003a25a42a54001800a007c0798b33000a000c15d805308e6007c171827704962aac197837d03c6044c2f68001024900160918c2900b1000e00180ed01f2005428882e7000a04c200ac0050262001421f8017002a00ba00bc00300f62cfc01d80f5002a011c078400f802a044c007810502762ec2007c01508a6005c089807f0006212c007801b0236026c04e8597129629b405a8c1f03ed003e23a800e802f003c238813a802b11c4007c0df002e03e2006cb310031002600f80a0800f00242558009000e092c0154009805a002436e8251001a0d44549800f004e08d4214400f805a0024549800d05b22b9c077821f001d0026016800d04a2021400f807d002a299c0048091010e18e4151810c8013007c016800d002a0b64573825106a22f1400780ef10b610a4010808d004601b45668008804708ec11b83a4804300e402f806c801f09441a88063001d005616c8ae704a20d4403180e9007e003e02a885a801b016c0168059001a0e941078120801b003400a800f065e007c016825100060114076851d09aa13740108541004602ea006c015003e00b41288a930dba00343b4866b0382090401e806c802b007c016803304a20c9c16f82e1045a015c209832b00c600c4012812d002a02440144015812a005408f402584a20c9c170822d00ae104c1958c59148e009431c403184a20c9c170832b00ae02a40438c590256172a016c0f70132016408e80648047041c59f80bc80430354055809f005a02b2009c50f058a142c16380690179001e0038064800b00842398003002601fc002803101a620144258089004600d404980368063008400bc065168a0162002c00501e5004e00280f30182004c00b833500f5008e425841d01110086239808b0006004c002847501c202e407380d701ba036408a859715322c3c55e8113021203fc10781650042030c03f80db012e008c0188b5901260cbc20f83fb0a9e0184037804b0aba017403588d503862b02011c4750006038400280b90592012402c402195320b2418c8a8b00ce098407140178f16150a009c01308f201fc2a7832f0006005c00280ed01e600c403d401780f603dc58580a4802711cc081808a800f026402684ae800b007c001808b000a11cc189804300b2008c00b8007004212f410980128043143c010804e800f008c0018475000e016408783a100820372027c0b30426045a00bc473000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16920 : (runProg 6 (evenMask 217) (s16920,get4 s16920 0) p16920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16920 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5586 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z7743 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1992 7),Z4408⟩,⟨⟨Z268,(R (R (R Z5799 u43 43) u107 107) u120 120),Z268,Z268⟩,(R u7 Z1132 7),Z2437,Z4825⟩,⟨⟨Z452,Z6878,Z452,Z452⟩,Z1379,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5027 u43 43) u107 107) u124 124)⟩,⟨⟨Z654,Z7262,Z654,Z654⟩,Z1659,Z3443,(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5650 u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z7777,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2052 u36 36),(R (R (R Z4600 u43 43) u107 107) u114 114)⟩,⟨⟨(R u7 Z314 7),(R (R Z5826 u114 114) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),(R u110 Z2493 110),(R Z4867 u106 106)⟩,⟨⟨(R Z492 u106 106),Z6939,(R Z492 u106 106),(R Z492 u106 106)⟩,Z1485,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5245 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7440,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1729,Z3613,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5746 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1008 84),(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4732 u124 124)⟩,⟨⟨(R u71 Z333 71),(R (R Z5862 u114 114) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u84 Z1225 84),Z2632,(R (R Z4892 u114 114) u124 124)⟩,⟨⟨Z555,Z7008,Z555,Z555⟩,Z1581,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5297⟩,⟨⟨(R u71 Z748 71),(R (R Z7522 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u116 (R u100 Z1861 100) 116),Z3823,(R (R (R Z5479 u43 43) u107 107) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5779 u106 106) u115 115),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1077,(R u110 Z2323 110),(R (R Z4790 u43 43) u107 107)⟩,⟨⟨(R u1 Z389 1),Z6802,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1280 121),Z2827,(R Z4964 u124 124)⟩,⟨⟨Z605,(R (R Z7136 u28 28) u92 92),Z605,Z605⟩,Z1602,Z3353,(R Z5371 u124 124)⟩,⟨⟨Z795,(R (R Z7645 u28 28) u92 92),Z795,Z795⟩,Z1920,(R Z4114 u124 124),(R Z5516 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5616 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z7750 u28 28) u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2007 71),(R Z4462 u124 124)⟩,⟨⟨Z287,(R (R (R Z5803 u43 43) u107 107) u114 114),Z287,Z287⟩,(R u7 Z1143 7),(R Z2450 u107 107),(R Z4836 u124 124)⟩,⟨⟨Z460,Z6902,Z460,Z460⟩,(R Z1388 u92 92),(R u57 Z2940 57),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z7311,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u65 Z1692 65),Z3489,(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5712 u106 106) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z7790,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u100 Z2069 100),(R (R (R Z4616 u43 43) u107 107) u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z5837 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R u57 Z2509 57),(R (R (R Z4871 u43 43) u107 107) u115 115)⟩,⟨⟨Z522,Z6950,Z522,Z522⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z3022 57),(R Z5270 u106 106)⟩,⟨⟨(R u7 Z716 7),(R (R Z7448 u28 28) u92 92),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1763 u106 106) u114 114),Z3645,(R (R (R Z5464 u43 43) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5753 u43 43) u106 106) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1017 84) u92 92),Z2255,(R Z4748 u120 120)⟩,⟨⟨(R u7 Z339 7),(R (R Z5869 u120 120) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1242 57),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4903 u124 124)⟩,⟨⟨Z573,(R (R Z7072 u28 28) u92 92),Z573,Z573⟩,Z1585,Z3257,(R (R Z5310 u120 120) u124 124)⟩,⟨⟨Z770,Z7535,Z770,Z770⟩,Z1871,Z3974,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z2347 u125 125),Z4798⟩,⟨⟨(R u65 Z418 65),Z6825,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2836,Z4978⟩,⟨⟨Z628,(R (R Z7192 u28 28) u92 92),Z628,Z628⟩,Z1614,Z3372,(R Z5378 u106 106)⟩,⟨⟨Z800,Z7659,Z800,Z800⟩,Z1924,(R Z4248 u124 124),(R (R Z5548 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5630 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R (R Z7759 u28 28) u92 92),Z871,Z871⟩,(R u71 Z2018 71),(R (R (R Z4555 u43 43) u106 106) u107 107)⟩,⟨⟨Z292,(R (R (R (R Z5808 u43 43) u107 107) u115 115) u120 120),Z292,Z292⟩,(R u71 Z1158 71),Z2454,(R Z4857 u124 124)⟩,⟨⟨Z478,Z6913,Z478,Z478⟩,(R Z1392 u92 92),(R u57 Z2947 57),(R (R Z5199 u43 43) u107 107)⟩,⟨⟨Z680,(R (R Z7358 u28 28) u92 92),Z680,Z680⟩,(R u65 Z1700 65),Z3505,(R Z5421 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5723 u43 43) u107 107) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z7837,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u57 Z2089 57),(R Z4668 u124 124)⟩,⟨⟨(R u71 Z325 71),(R (R Z5845 u115 115) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1203 u20 20),(R u121 Z2550 121),(R (R Z4875 u43 43) u107 107)⟩,⟨⟨(R Z544 u107 107),Z6988,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1554,(R u121 Z3057 121),(R Z5276 u106 106)⟩,⟨⟨(R u7 Z723 7),Z7469,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1817 u107 107) u115 115),Z3661,(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5757 u43 43) u106 106) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,(R u100 Z2286 100),Z4770⟩,⟨⟨(R u7 Z343 7),(R (R Z6738 u28 28) u92 92),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1265 121),Z2764,(R Z4942 u106 106)⟩,⟨⟨Z585,(R (R Z7108 u28 28) u92 92),Z585,Z585⟩,Z1590,(R (R Z3261 u125 125) u128 128),Z5320⟩,⟨⟨Z779,(R (R Z7591 u28 28) u92 92),Z779,Z779⟩,Z1902,(R (R Z4014 u43 43) u107 107),(R Z5502 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5790 u43 43) u107 107) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1105,(R u126 (R u110 Z2388 110) 126),(R (R Z4804 u43 43) u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z6841 u28 28) u92 92),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2866,(R Z5010 u124 124)⟩,⟨⟨Z641,(R (R Z7217 u28 28) u92 92),Z641,Z641⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3385,(R (R Z5382 u43 43) u107 107)⟩,⟨⟨Z804,(R (R Z7696 u28 28) u92 92),Z804,Z804⟩,Z1937,(R (R Z4279 u43 43) u107 107),(R (R (R Z5557 u43 43) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5642 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R (R Z7765 u28 28) u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2023 71),(R (R Z4591 u43 43) u107 107)⟩,⟨⟨Z297,(R (R (R (R Z5814 u43 43) u107 107) u120 120) u124 124),Z297,Z297⟩,(R u71 Z1169 71),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4863 u106 106) u115 115)⟩,⟨⟨(R Z488 u106 106),(R (R Z6922 u28 28) u92 92),(R Z488 u106 106),(R Z488 u106 106)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u121 Z2957 121),(R Z5220 u124 124)⟩,⟨⟨Z689,Z7407,Z689,Z689⟩,Z1706,Z3546,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5738 u114 114) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 (R u84 Z1000 84) 116),Z2138,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u84 Z1213 84),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4884 u115 115)⟩,⟨⟨Z548,(R (R Z6997 u28 28) u92 92),Z548,Z548⟩,Z1566,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z5283 u43 43) u107 107) u124 124)⟩,⟨⟨(R u71 Z740 71),(R (R Z7491 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u116 (R u100 Z1854 100) 116),Z3725,(R (R Z5473 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5766 u106 106) u124 124),Z141,Z141⟩,Z1073,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4780⟩,⟨⟨(R u71 Z363 71),Z6770,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1274 121),(R (R Z2770 u118 118) u125 125),Z4951⟩,⟨⟨(R Z597 u92 92),(R (R Z7130 u28 28) u92 92),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1597,Z3322,(R Z5350 u124 124)⟩,⟨⟨Z787,Z7601,Z787,Z787⟩,Z1909,Z4046,(R Z5507 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5794 u43 43) u107 107) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1126 u94 94) u118 118),Z2401,Z4812⟩,⟨⟨Z436,(R (R Z6847 u28 28) u92 92),Z436,Z436⟩,Z1341,(R Z2875 u120 120),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z650,(R (R Z7251 u28 28) u92 92),Z650,Z650⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3425,(R (R (R Z5388 u43 43) u107 107) u124 124)⟩,⟨⟨Z808,(R (R Z7735 u28 28) u92 92),Z808,Z808⟩,Z1977,(R Z4350 u115 115),(R (R Z5579 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5606 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z7744 u28 28) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1993 7),(R Z4414 u124 124)⟩,⟨⟨Z269,(R (R (R Z5800 u43 43) u107 107) u124 124),Z269,Z269⟩,(R u7 Z1135 7),Z2441,(R Z4828 u106 106)⟩,⟨⟨Z453,Z6880,Z453,Z453⟩,Z1381,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5036 u114 114)⟩,⟨⟨Z657,(R (R Z7297 u28 28) u92 92),Z657,Z657⟩,(R u1 Z1663 1),Z3445,Z5399⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5652 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z7778,(R Z915 u114 114),(R Z915 u114 114)⟩,(R Z2053 u36 36),(R (R (R Z4604 u43 43) u107 107) u115 115)⟩,⟨⟨(R u7 Z317 7),(R (R Z5830 u115 115) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1182,(R u110 Z2495 110),(R (R Z4868 u43 43) u107 107)⟩,⟨⟨Z514,Z6941,Z514,Z514⟩,Z1487,Z3018,(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z7444 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1732,Z3633,(R (R Z5455 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5748 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1009 84) 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4742 u43 43) u107 107)⟩,⟨⟨(R u7 Z335 7),(R (R Z5864 u115 115) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1232 u120 120),(R (R Z2635 u52 52) u179 179),(R (R Z4896 u115 115) u124 124)⟩,⟨⟨Z557,Z7031,Z557,Z557⟩,Z1582,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z7526 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u116 (R u100 Z1863 100) 116),Z3854,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5781 u106 106) u115 115) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1079,(R u110 Z2325 110),(R Z4794 u115 115)⟩,⟨⟨(R u1 Z396 1),(R (R Z6808 u28 28) u92 92),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1288,Z2830,Z4965⟩,⟨⟨Z609,Z7142,Z609,Z609⟩,Z1604,Z3355,(R (R (R Z5373 u43 43) u106 106) u107 107)⟩,⟨⟨Z796,(R (R Z7648 u28 28) u92 92),Z796,Z796⟩,Z1921,(R Z4116 u124 124),(R Z5519 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5618 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z7754 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2012 71),(R Z4545 u124 124)⟩,⟨⟨Z288,(R (R (R (R Z5804 u43 43) u107 107) u114 114) u120 120),Z288,Z288⟩,(R u7 Z1145 7),Z2451,Z4837⟩,⟨⟨Z469,Z6904,Z469,Z469⟩,(R Z1389 u92 92),(R u57 Z2941 57),(R Z5052 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z7340,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u65 Z1694 65),Z3498,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5715 u106 106) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z7791,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u100 Z2074 100),(R (R Z4618 u43 43) u107 107)⟩,⟨⟨(R u71 Z321 71),(R (R Z5838 u114 114) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,(R u57 Z2512 57),(R (R Z4872 u43 43) u107 107)⟩,⟨⟨Z540,Z6955,Z540,Z540⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z3029 57),(R Z5273 u106 106)⟩,⟨⟨(R u7 Z719 7),(R (R Z7449 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1787 u36 36) u43 43),Z3647,(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5754 u43 43) u106 106) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,Z2258,(R Z4749 u124 124)⟩,⟨⟨(R u7 Z340 7),(R Z5871 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4935 u124 124)⟩,⟨⟨Z576,Z7078,Z576,Z576⟩,Z1586,(R (R Z3258 u125 125) u128 128),(R Z5312 u124 124)⟩,⟨⟨Z771,Z7538,Z771,Z771⟩,Z1879,Z3986,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z5787 u106 106) u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u126 (R u110 Z2377 110) 126),Z4799⟩,⟨⟨(R u65 Z421 65),Z6835,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2842,(R Z4985 u114 114)⟩,⟨⟨Z631,Z7197,Z631,Z631⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z3373,(R (R Z5379 u106 106) u120 120)⟩,⟨⟨Z801,Z7682,Z801,Z801⟩,Z1925,(R Z4273 u106 106),(R (R Z5549 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5632 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z7760 u28 28) u92 92),Z882,Z882⟩,(R u71 Z2019 71),(R (R (R Z4556 u43 43) u106 106) u107 107)⟩,⟨⟨Z294,(R (R (R (R Z5809 u43 43) u107 107) u115 115) u124 124),Z294,Z294⟩,(R u71 Z1163 71),Z2459,(R (R (R Z4859 u43 43) u106 106) u107 107)⟩,⟨⟨Z480,Z6916,Z480,Z480⟩,Z1393,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5206 u124 124)⟩,⟨⟨(R u110 Z682 110),Z7367,(R u110 Z682 110),(R u110 Z682 110)⟩,(R u65 Z1701 65),Z3506,Z5424⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5730 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u115 115),Z7850,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 Z2126 121),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z5848 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1207 u20 20),(R u121 Z2551 121),Z4879⟩,⟨⟨(R Z545 u107 107),(R (R Z6993 u28 28) u92 92),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1555,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u71 Z733 71),Z7474,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u116 (R u100 Z1847 100) 116),Z3663,(R (R Z5470 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5758 u43 43) u106 106) u107 107) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R Z4775 u43 43) u107 107)⟩,⟨⟨(R u7 Z344 7),Z6753,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1268 121),(R (R Z2766 u118 118) u125 125),(R Z4947 u115 115)⟩,⟨⟨(R Z593 u92 92),(R (R Z7118 u28 28) u92 92),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1591,(R Z3263 u125 125),(R Z5325 u124 124)⟩,⟨⟨Z781,(R (R Z7592 u28 28) u92 92),Z781,Z781⟩,Z1903,(R Z4030 u115 115),(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5791 u43 43) u107 107) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1114,(R u126 (R u110 Z2390 110) 126),(R Z4808 u115 115)⟩,⟨⟨(R u65 Z428 65),(R (R Z6842 u28 28) u92 92),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2872 u115 115) u120 120),(R (R (R Z5012 u43 43) u106 106) u107 107)⟩,⟨⟨Z644,Z7244,Z644,Z644⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3386,(R (R Z5383 u43 43) u107 107)⟩,⟨⟨Z805,Z7702,Z805,Z805⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z4306 u124 124),(R Z5570 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5645 u115 115) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R (R Z7767 u28 28) u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2030,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨Z298,(R (R (R Z5815 u43 43) u107 107) u120 120),Z298,Z298⟩,(R u71 Z1171 71),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4864 u106 106)⟩,⟨⟨(R Z489 u106 106),Z6933,(R Z489 u106 106),(R Z489 u106 106)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u121 Z2961 121),Z5221⟩,⟨⟨(R u110 Z691 110),(R (R Z7413 u28 28) u92 92),(R u110 Z691 110),(R u110 Z691 110)⟩,Z1712,Z3547,(R Z5433 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5741 u114 114) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1002 84),Z2151,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1219 84),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4885⟩,⟨⟨Z550,(R (R Z6998 u28 28) u92 92),Z550,Z550⟩,Z1574,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z5285⟩,⟨⟨(R u71 Z742 71),(R (R Z7502 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u100 Z1856 100) 116),Z3729,(R (R Z5474 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5769 u106 106) u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1074,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4781 u120 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z6783 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),(R Z2771 u125 125),Z4952⟩,⟨⟨(R Z598 u92 92),(R (R Z7131 u28 28) u92 92),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1598,Z3326,(R (R Z5364 u43 43) u107 107)⟩,⟨⟨Z790,Z7602,Z790,Z790⟩,Z1911,Z4058,(R Z5508 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5796 u43 43) u107 107) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1127 u94 94) u118 118),Z2404,Z4813⟩,⟨⟨Z440,Z6852,Z440,Z440⟩,Z1358,(R (R Z2876 u115 115) u120 120),(R Z5020 u106 106)⟩,⟨⟨Z651,(R (R Z7252 u28 28) u92 92),Z651,Z651⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3427,(R (R Z5389 u43 43) u107 107)⟩,⟨⟨Z809,(R (R Z7737 u28 28) u92 92),Z809,Z809⟩,(R u7 Z1981 7),(R Z4362 u124 124),(R Z5580 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5608 u43 43) u106 106) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z7745 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1996 7),(R Z4416 u124 124)⟩,⟨⟨Z270,(R (R Z5801 u43 43) u107 107),Z270,Z270⟩,(R u7 Z1139 7),(R Z2448 u107 107),(R (R Z4829 u43 43) u107 107)⟩,⟨⟨Z456,Z6882,Z456,Z456⟩,Z1384,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z5040 u124 124)⟩,⟨⟨Z663,Z7302,Z663,Z663⟩,(R u1 Z1672 1),Z3471,(R Z5400 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5708 u43 43) u106 106) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z7779,Z917,Z917⟩,(R u100 Z2057 100),(R (R (R Z4613 u43 43) u107 107) u124 124)⟩,⟨⟨(R u71 Z318 71),(R Z5833 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1184,(R Z2505 u128 128),(R (R Z4869 u43 43) u107 107)⟩,⟨⟨(R Z515 u43 43),Z6942,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1490,(R u57 Z3019 57),(R Z5266 u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z7446 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1734 u36 36),Z3642,(R Z5459 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5750 u120 120) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 (R u84 Z1012 84) 116),Z2242,(R Z4745 u114 114)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1235,Z2719,(R Z4899 u124 124)⟩,⟨⟨Z561,(R (R Z7043 u28 28) u92 92),Z561,Z561⟩,Z1583,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R Z7527 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u116 (R u100 Z1864 100) 116),Z3866,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5783 u106 106) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,Z1082,Z2334,(R Z4796 u120 120)⟩,⟨⟨(R u1 Z398 1),Z6814,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2831,Z4966⟩,⟨⟨Z615,Z7144,Z615,Z615⟩,Z1605,Z3357,(R Z5375 u106 106)⟩,⟨⟨Z797,(R (R Z7651 u28 28) u92 92),Z797,Z797⟩,Z1922,Z4228,(R Z5540 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5619 u43 43) u107 107) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z7756 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),(R Z4548 u124 124)⟩,⟨⟨Z289,(R (R (R (R Z5805 u43 43) u107 107) u114 114) u124 124),Z289,Z289⟩,(R u7 Z1146 7),(R Z2452 u107 107),(R Z4854 u115 115)⟩,⟨⟨Z472,(R (R Z6907 u28 28) u92 92),Z472,Z472⟩,(R Z1390 u92 92),(R u57 Z2945 57),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z7355 u28 28) u92 92),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u65 Z1695 65),Z3500,(R (R Z5415 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5718 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z7793,Z943,Z943⟩,(R Z2080 u120 120),(R (R Z4620 u43 43) u107 107)⟩,⟨⟨(R u71 Z322 71),(R (R Z5841 u114 114) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,(R u57 Z2515 57),(R (R (R Z4873 u43 43) u107 107) u120 120)⟩,⟨⟨(R Z541 u107 107),Z6976,(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3031 57),(R (R Z5274 u106 106) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R Z7452 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1788 u36 36),Z3649,(R Z5466 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z5755 u43 43) u106 106) u107 107) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z2261,Z4750⟩,⟨⟨(R u7 Z341 7),(R (R Z5872 u120 120) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),(R (R (R Z2744 u54 54) u61 61) u181 181),Z4936⟩,⟨⟨Z577,(R (R Z7085 u28 28) u92 92),Z577,Z577⟩,Z1588,(R (R Z3259 u125 125) u128 128),(R Z5317 u106 106)⟩,⟨⟨Z774,Z7565,Z774,Z774⟩,Z1894,Z3990,(R Z5498 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5788 u106 106) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R u126 (R u110 Z2382 110) 126),Z4800⟩,⟨⟨(R u65 Z422 65),(R (R Z6839 u28 28) u92 92),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1322,Z2843,(R Z4989 u124 124)⟩,⟨⟨Z635,(R (R Z7205 u28 28) u92 92),Z635,Z635⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3382,(R (R Z5380 u106 106) u124 124)⟩,⟨⟨Z802,Z7686,Z802,Z802⟩,Z1928,(R Z4274 u106 106),(R Z5550 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5636 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R (R Z7762 u28 28) u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2021 71),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z295,(R (R (R Z5810 u43 43) u107 107) u115 115),Z295,Z295⟩,(R u71 Z1165 71),Z2461,(R Z4860 u106 106)⟩,⟨⟨Z483,Z6917,Z483,Z483⟩,Z1447,(R u121 Z2955 121),(R (R Z5213 u43 43) u107 107)⟩,⟨⟨Z683,Z7396,Z683,Z683⟩,(R u65 Z1703 65),Z3517,(R Z5425 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5734,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z997 84),(R u121 Z2128 121),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u71 Z327 71),(R (R Z5850 u120 120) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1209 84),(R (R Z2556 u114 114) u115 115),(R Z4881 u124 124)⟩,⟨⟨Z546,(R (R Z6995 u28 28) u92 92),Z546,Z546⟩,Z1557,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u71 Z736 71),Z7478,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 (R u100 Z1850 100) 116),Z3691,(R (R Z5471 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5759 u43 43) u106 106) u107 107) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1070,Z2295,Z4776⟩,⟨⟨(R u71 Z361 71),(R (R Z6754 u28 28) u92 92),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1270 121),(R (R Z2767 u118 118) u125 125),(R Z4949 u120 120)⟩,⟨⟨(R Z595 u92 92),(R (R Z7128 u28 28) u92 92),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1592,Z3318,Z5326⟩,⟨⟨Z784,(R (R Z7593 u28 28) u92 92),Z784,Z784⟩,Z1905,(R Z4038 u120 120),Z5505⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5792 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1123 u94 94),(R u126 (R u110 Z2394 110) 126),(R Z4810 u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z6843 u28 28) u92 92),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2873 u115 115) u120 120),(R (R Z5016 u106 106) u115 115)⟩,⟨⟨Z646,(R (R Z7248 u28 28) u92 92),Z646,Z646⟩,Z1640,Z3388,(R (R (R Z5385 u43 43) u107 107) u115 115)⟩,⟨⟨Z806,Z7727,Z806,Z806⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z4334 u43 43) u107 107),(R (R Z5575 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5646 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z7772,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2044,(R (R Z4596 u43 43) u107 107)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5816 u43 43) u107 107) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4865 u106 106) u120 120)⟩,⟨⟨(R Z490 u106 106),Z6934,(R Z490 u106 106),(R Z490 u106 106)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R u121 Z2962 121),(R Z5229 u114 114)⟩,⟨⟨(R u110 Z696 110),Z7418,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1718,Z3550,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5743 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1003 84) 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4716 u124 124)⟩,⟨⟨(R u71 Z331 71),(R (R Z5858 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1220 84),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4887 u124 124)⟩,⟨⟨Z551,(R (R Z7000 u28 28) u92 92),Z551,Z551⟩,Z1578,Z3231,Z5294⟩,⟨⟨(R u71 Z745 71),Z7508,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u116 (R u100 Z1858 100) 116),Z3750,(R (R (R Z5475 u43 43) u107 107) u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5772 u106 106) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1075,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4782 u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z6796 u28 28) u92 92),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1277 121),Z2825,Z4953⟩,⟨⟨Z599,(R (R Z7132 u28 28) u92 92),Z599,Z599⟩,Z1600,Z3351,Z5366⟩,⟨⟨Z791,Z7604,Z791,Z791⟩,Z1914,(R Z4082 u106 106),(R Z5511 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5797 u43 43) u107 107) u115 115),Z247,Z247⟩,(R (R Z1128 u94 94) u118 118),(R Z2423 u43 43),(R (R Z4817 u43 43) u107 107)⟩,⟨⟨Z446,Z6853,Z446,Z446⟩,(R (R Z1363 u28 28) u155 155),Z2888,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨Z652,(R (R Z7253 u28 28) u92 92),Z652,Z652⟩,(R (R Z1656 u94 94) u128 128),Z3428,Z5390⟩,⟨⟨Z810,(R (R Z7740 u28 28) u92 92),Z810,Z810⟩,(R u7 Z1984 7),(R (R Z4386 u43 43) u107 107),(R Z5582 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5615 u106 106) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z7748 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),(R Z4450 u115 115)⟩,⟨⟨Z285,(R (R (R (R Z5802 u43 43) u107 107) u114 114) u115 115),Z285,Z285⟩,(R u7 Z1141 7),(R Z2449 u107 107),(R Z4832 u114 114)⟩,⟨⟨Z459,(R (R Z6891 u28 28) u92 92),Z459,Z459⟩,Z1386,(R u57 Z2939 57),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z7310 u28 28) u92 92),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u65 Z1689 65),Z3472,(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5710 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z7788,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u100 Z2061 100),(R (R (R Z4614 u43 43) u107 107) u124 124)⟩,⟨⟨(R u71 Z319 71),(R (R Z5835 u120 120) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1191,Z2507,(R (R (R Z4870 u43 43) u107 107) u114 114)⟩,⟨⟨(R Z519 u43 43),Z6945,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z3020 57),(R (R (R Z5268 u43 43) u106 106) u107 107)⟩,⟨⟨(R u7 Z714 7),(R (R Z7447 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1739 100),Z3644,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5752 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1015 84) 116),Z2254,(R Z4746 u115 115)⟩,⟨⟨(R u7 Z338 7),(R (R Z5868 u115 115) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1239 57),Z2735,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z564,(R (R Z7058 u28 28) u92 92),Z564,Z564⟩,Z1584,Z3255,(R Z5308 u124 124)⟩,⟨⟨Z758,Z7534,Z758,Z758⟩,(R u100 Z1866 100),Z3868,(R (R Z5494 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5784 u106 106) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1088,Z2336,(R Z4797 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z6819 u28 28) u92 92),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2832,(R Z4977 u124 124)⟩,⟨⟨Z620,(R (R Z7178 u28 28) u92 92),Z620,Z620⟩,Z1606,Z3359,(R (R Z5377 u106 106) u115 115)⟩,⟨⟨Z798,Z7657,Z798,Z798⟩,Z1923,(R Z4246 u124 124),(R (R (R Z5542 u43 43) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5623 u43 43) u107 107) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z7758 u28 28) u92 92),Z864,Z864⟩,(R u71 Z2016 71),(R (R (R Z4554 u43 43) u106 106) u107 107)⟩,⟨⟨Z290,(R (R (R Z5806 u43 43) u107 107) u114 114),Z290,Z290⟩,(R u7 Z1148 7),(R Z2453 u107 107),Z4855⟩,⟨⟨Z477,Z6910,Z477,Z477⟩,(R Z1391 u92 92),(R u57 Z2946 57),(R Z5056 u124 124)⟩,⟨⟨Z679,(R (R Z7356 u28 28) u92 92),Z679,Z679⟩,(R u65 Z1698 65),Z3501,(R Z5417 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5720 u43 43) u107 107) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z7795,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2083,(R Z4644 u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z5843 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1202,(R u57 Z2518 57),(R (R (R Z4874 u43 43) u107 107) u124 124)⟩,⟨⟨(R Z543 u107 107),Z6978,(R Z543 u107 107),(R Z543 u107 107)⟩,Z1553,(R u57 Z3033 57),(R (R Z5275 u106 106) u124 124)⟩,⟨⟨(R u7 Z722 7),Z7458,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1792 100),Z3651,(R (R Z5468 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5756 u43 43) u106 106) u107 107) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1046,(R (R Z2264 u36 36) u43 43),Z4769⟩,⟨⟨(R u7 Z342 7),Z6727,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1248 57),Z2761,Z4941⟩,⟨⟨Z583,(R (R Z7097 u28 28) u92 92),Z583,Z583⟩,Z1589,(R (R Z3260 u125 125) u128 128),(R (R Z5318 u43 43) u107 107)⟩,⟨⟨Z777,(R (R Z7590 u28 28) u92 92),Z777,Z777⟩,Z1898,(R Z4010 u106 106),(R (R Z5501 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5789 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1103,(R u126 (R u110 Z2384 110) 126),(R Z4803 u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R Z6840 u28 28) u92 92),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2865,Z4990⟩,⟨⟨Z637,Z7211,Z637,Z637⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3384,(R Z5381 u106 106)⟩,⟨⟨Z803,(R (R Z7693 u28 28) u92 92),Z803,Z803⟩,Z1931,(R (R Z4278 u43 43) u107 107),(R (R Z5552 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5641 u114 114) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R Z7763 u28 28) u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2022 71),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z296,(R (R (R Z5812 u43 43) u107 107) u124 124),Z296,Z296⟩,(R u71 Z1167 71),Z2463,(R Z4861 u106 106)⟩,⟨⟨Z487,Z6920,Z487,Z487⟩,Z1461,(R u121 Z2956 121),Z5215⟩,⟨⟨(R u110 Z685 110),(R (R Z7401 u28 28) u92 92),(R u110 Z685 110),(R u110 Z685 110)⟩,(R u65 Z1704 65),Z3545,(R Z5426 u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5736 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z999 84),(R (R Z2131 u106 106) u107 107),(R Z4690 u114 114)⟩,⟨⟨(R u71 Z328 71),(R Z5852 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1210,Z2570,(R Z4883 u114 114)⟩,⟨⟨Z547,(R (R Z6996 u28 28) u92 92),Z547,Z547⟩,Z1560,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z5282 u43 43) u107 107) u120 120)⟩,⟨⟨(R u71 Z739 71),Z7482,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u116 (R u100 Z1852 100) 116),Z3696,(R Z5472 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5760 u43 43) u106 106) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1072,Z2308,Z4777⟩,⟨⟨(R u71 Z362 71),Z6760,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1271 121),(R (R Z2769 u118 118) u125 125),(R Z4950 u124 124)⟩,⟨⟨(R Z596 u92 92),(R (R Z7129 u28 28) u92 92),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1595,Z3319,(R (R Z5331 u43 43) u107 107)⟩,⟨⟨Z785,Z7600,Z785,Z785⟩,Z1908,(R Z4042 u124 124),(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5793 u43 43) u107 107) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1124 u94 94) u118 118),(R u110 (R Z2396 u106 106) 110),(R Z4811 u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z6844 u28 28) u92 92),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2874 u115 115) u120 120),(R (R Z5018 u106 106) u120 120)⟩,⟨⟨Z647,(R (R Z7250 u28 28) u92 92),Z647,Z647⟩,(R (R Z1653 u92 92) u94 94),Z3422,(R (R (R Z5387 u43 43) u107 107) u120 120)⟩,⟨⟨Z807,(R (R Z7734 u28 28) u92 92),Z807,Z807⟩,(R Z1973 u118 118),(R (R Z4336 u43 43) u107 107),(R Z5576 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5648 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z7775,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2050,(R (R (R Z4598 u43 43) u107 107) u114 114)⟩,⟨⟨(R u7 Z306 7),(R Z5821 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4866 u106 106) u124 124)⟩,⟨⟨(R Z491 u106 106),(R (R Z6936 u28 28) u92 92),(R Z491 u106 106),(R Z491 u106 106)⟩,Z1484,(R u121 Z2963 121),(R Z5233 u124 124)⟩,⟨⟨(R Z699 u94 94),Z7429,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1720,Z3609,(R Z5438 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5745 u115 115) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1006 84) 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1222,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4890 u114 114)⟩,⟨⟨Z553,Z7006,Z553,Z553⟩,Z1580,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5296 u124 124)⟩,⟨⟨(R u71 Z746 71),Z7518,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 (R u100 Z1860 100) 116),Z3756,(R (R (R Z5476 u43 43) u107 107) u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5777 u106 106) u114 114) u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1076,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4783⟩,⟨⟨(R u71 Z370 71),Z6797,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),Z2826,(R Z4956 u106 106)⟩,⟨⟨Z602,(R (R Z7133 u28 28) u92 92),Z602,Z602⟩,Z1601,Z3352,(R Z5370 u120 120)⟩,⟨⟨Z794,Z7639,Z794,Z794⟩,Z1919,(R (R Z4087 u43 43) u107 107),(R Z5515 u114 114)⟩⟩,⟨⟨⟨Z267,(R (R Z5798 u43 43) u107 107),Z267,Z267⟩,Z1129,Z2435,(R Z4824 u124 124)⟩,⟨⟨Z450,Z6855,Z450,Z450⟩,(R (R Z1364 u28 28) u155 155),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5024 u43 43) u107 107) u115 115)⟩,⟨⟨Z653,(R (R Z7256 u28 28) u92 92),Z653,Z653⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3441,(R Z5395 u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z7742 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1990 7),(R (R Z4388 u43 43) u107 107),(R (R Z5584 u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16920 ok16920)
