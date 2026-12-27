import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 106113677910169) (lf 7527091331768779194412) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545760) (lf 828753600967917590) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15571108004)) (node (node (lf 352267) (lf 900818890580885556) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 12214845494) (lf 15637733513) (lf 15637733513)) (node (lf 99740291179273090748661770) (lf 1071957877122252832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 14161191059) (lf 119855223881739) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 14630764634) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 12349472816) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3514795)) (node (node (lf 88520954929289) (lf 116558433779736) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 84671790792716) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 1044946171204288582) (lf 14832853197) (lf 14832853197)) (lf 3359031))) (node (node (node (lf 1597575) (lf 105562176487435) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 128654404042796) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 909809593067552790) (lf 117111478853827) (lf 117111478853827)) (lf 135805726957799)) (node (node (lf 918828891648401546) (lf 963870384875814966) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1044936280432214152) (lf 116561655005256) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388872717) (lf 12349374500) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 7674512142180183867400) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 12752191550) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 14698143899) (lf 10201579544) (lf 14698143899) (lf 14698143899)) (node (lf 104466222563498) (lf 1044936278015803404) (lf 104466222563498) (lf 104466222563498)) (lf 105784551419033653416149022) (lf 3211591))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 10000343173) (lf 10000343173)) (node (lf 1417381) (lf 126455917625396) (lf 1417381) (lf 1417381)) (node (lf 47834058006599) (lf 792718201510559770) (lf 47834058006599) (lf 47834058006599)) (lf 2040041)) (node (node (lf 1695903) (lf 105561572507659) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 116561923440716) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 936849888703545382) (lf 5436465227) (lf 5436465227)) (lf 206716307161192)) (node (node (lf 47832447000599) (lf 7895981166252251250712) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571364) (lf 8560009900915381501960) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960574849172) (lf 1044946176573243466) (lf 120960574849172) (lf 120960574849172)) (lf 3375389)) (node (node (lf 6375612447) (lf 1053947873035026460) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 87970862596116) (lf 69823350956063) (lf 69823350956063)) (lf 193520556818512) (lf 3424599))) (node (node (node (lf 1237127) (lf 229383) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 918834387998048310) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 7674593220167616217120) (lf 44535120437257) (lf 44535120437257)) (lf 630829)) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 1044926379994955814) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884563640414)) (node (node (lf 7895918115861830975622) (lf 8265006119719660945432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 107761266884616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275530) (lf 999903577189695550) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260711)) (node (node (lf 14966841503) (lf 117656200593436) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 107762072190996) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1859683) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 123708011454617) (lf 7379562415175108132908) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033746499) (lf 96767089967126) (lf 5033746499) (lf 5033746499)) (lf 1892455)) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 116561118134336) (lf 12416491657) (lf 12416491657)) (node (lf 129206375243971) (lf 909815090625691680) (lf 129206375243971) (lf 129206375243971)) (lf 1666396739890462770)) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 136354475212896) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 855780690921766960) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 101715094446217) (lf 117657945423896) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 87970325725196) (lf 16711622837) (lf 16711622837)) (node (lf 1008927827197329612) (lf 15972810822) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3277119))) (node (node (node (lf 1597587) (lf 136348502523915) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8486322028001467220020) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1044917583901933590) (lf 14295802051) (lf 14295802051)) (lf 1071984270166999206)) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 963880279876485192) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 936838887815823396) (lf 121509793849541) (lf 121509793849541)) (lf 7986798679)) (node (node (lf 117108257235077) (lf 1032203) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 828744803935240200) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 909834889216999492) (lf 1744981) (lf 1744981)) (lf 3211543)) (node (node (lf 18143888236557) (lf 1053936877918584860) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551409306) (lf 9395814412) (lf 104465551409306) (lf 104465551409306)) (lf 123710025162959) (lf 3342663))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 7527136373262611120182) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 882790194058133530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449960523)) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 123158993305676) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1071957877524906022) (lf 5302214727) (lf 5302214727)) (lf 136905775456441)) (node (node (lf 84023517546408279848181766) (lf 6715425574329711493144) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 846777897163456660) (lf 93467615510536) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65426780905495) (lf 1071971072872398928) (lf 65426780905495) (lf 65426780905495)) (lf 3490077)) (node (node (lf 4228112407) (lf 13422362652) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 90169885884436) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 193520556703776) (lf 3440987))) (node (node (node (lf 40133852274697) (lf 8455946247) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503646887) (lf 8265105215404137693238) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 765699902281170976) (lf 114912455598217) (lf 114912455598217)) (lf 61030076833839)) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 1008923972731666518) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 792726997603581994) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249018049)) (node (node (lf 1253401) (lf 9150449835259330035736) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 122054918258696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 122058542137406) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179)) (node (node (lf 35736342732825) (lf 1117015860944044060) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421873) (lf 114359142055956) (lf 106115691421873) (lf 106115691421873)) (lf 1925347) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 1008911880453079192) (lf 109962706092076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235326147) (lf 12349259798) (lf 15235326147) (lf 15235326147)) (lf 61029808365607)) (node (node (lf 80999653353768227677749252) (lf 12080734260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881009) (lf 8634085138372831739968) (lf 15637881009) (lf 15637881009)) (node (lf 8043708269824413548682) (lf 1044923081460072480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859795)) (node (node (lf 29139004465171) (lf 15436144742) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 936845484885590064) (lf 5839151171) (lf 5839151171)) (lf 3326217)) (node (node (lf 828746454143238280) (lf 981868290106933272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 792710504929165324) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690001999) (lf 122059750096976) (lf 53332690001999) (lf 53332690001999)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 819738704125280280) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 105565196386356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 127553416003606) (lf 13490495621) (lf 13490495621)) (lf 66527500755017)) (node (node (lf 1433745) (lf 963875882433953856) (lf 1433745) (lf 1433745)) (node (lf 15772016811) (lf 981894678385999944) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 122056797306916) (lf 121510062301325) (lf 121510062301325)) (lf 16712130775)) (node (node (lf 954846693886673028) (lf 900803493189877784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 7453178234893030866952) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 114361557975110) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326231)) (node (node (lf 1279039888305635348) (lf 864790088797028380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559221) (lf 828744804740546580) (lf 12953559221) (lf 12953559221)) (lf 1008928926708973774) (lf 3342667))) (node (node (node (lf 13221798021) (lf 100064618266652) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 105565330604086) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 1044919782925189146) (lf 1646665) (lf 1646665)) (lf 131407411765419)) (node (node (lf 3288473609) (lf 13691314252) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 13691240524) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8560145025396877279270) (lf 7449862223) (lf 7449862223)) (lf 140754200477880)) (node (node (lf 118207768879251) (lf 8264961083723387158552) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 101164197134344) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145746) (lf 1044957171689521246) (lf 135254830145746) (lf 135254830145746)) (lf 3277089)) (node (node (lf 10805829783) (lf 13690830876) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 855785094202769428) (lf 106115691372719) (lf 106115691372719)) (lf 141302345490593) (lf 3342687))) (node (node (node (lf 10268778629) (lf 864785695783780396) (lf 10268778629) (lf 10268778629)) (node (lf 12416508069) (lf 119858981978166) (lf 12416508069) (lf 12416508069)) (node (lf 1044949476249731208) (lf 96767761055776) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 1117010364392734806) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 936842186350706730) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 18143619751945) (lf 8043681219631762702360) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719541) (lf 675616914617319436) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 13153910852) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 53330676293661) (lf 128651317035036) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 130851816718356) (lf 106115557171377) (lf 106115557171377)) (lf 15504007363) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 104463671476246) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918)) (node (node (lf 112711552835717) (lf 864791193073483830) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230564) (lf 136352327729216) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 122056528871456) (lf 1679437) (lf 1679437)) (lf 2023543)) (node (node (lf 46731190542357) (lf 15704580202) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 15704506474) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 127555160834096) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 10404098780955983101962) (lf 1008889887871205400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12684976283) (lf 909828289194442764) (lf 12684976283) (lf 12684976283)) (node (lf 52232909938767) (lf 130856782774366) (lf 52232909938767) (lf 52232909938767)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 954846692946640920) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8043744285419708792884) (lf 11611185315) (lf 11611185315)) (node (lf 14295801989) (lf 7674566195271317061658) (lf 14295801989) (lf 14295801989)) (lf 1908967)) (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 128656283091016) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 792724798580326438) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577650871)) (node (node (lf 954862087250813060) (lf 1116976278524887064) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 169328347742228) (lf 720650711867850760) (lf 169328347742228) (lf 169328347742228)) (node (lf 120960574963908) (lf 130854232637510) (lf 120960574963908) (lf 120960574963908)) (lf 3195163)) (node (node (lf 1302559) (lf 1035927976698888220) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 7674539170375017906196) (lf 35738356211759) (lf 35738356211759)) (lf 1008928926440472734) (lf 3424597))) (node (node (node (lf 188423) (lf 117656804573212) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 7822338321638029361206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 7674584212968361459744) (lf 57729796874311) (lf 57729796874311)) (lf 130857655943338)) (node (node (lf 5436219409) (lf 1035944471588290644) (lf 5436219409) (lf 5436219409)) (node (lf 846771849111306380) (lf 126458065109076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 909818389160575014) (lf 14966972619) (lf 14966972619)) (lf 2105533)) (node (node (lf 118208171532435) (lf 7379562404179991855128) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 1044936277747367944) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830145686) (lf 107764890763326) (lf 135254830145686) (lf 135254830145686)) (lf 3309861)) (node (node (lf 12819095707) (lf 981902372551442460) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1044936278552674324) (lf 1581121) (lf 1581121)) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 11543085067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637129) (lf 126456051843126) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 936849888300892192) (lf 1663051) (lf 1663051)) (lf 131407344877742)) (node (node (lf 5570224147) (lf 14630469643) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 9150593986731289870426) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 127554758180906) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3318163)) (node (node (lf 1261025489527668744) (lf 7896125281440327368728) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288719513) (lf 828747003226963980) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920078253801626) (lf 122058944790596) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391797)) (node (node (lf 87045020344130017658339344) (lf 7379508371979579588652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695665) (lf 828750302432985110) (lf 141300197695665) (lf 141300197695665)) (lf 15638225093) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 7822239236948668891180) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 747680006213517334) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 127558517031076)) (node (node (lf 614411) (lf 954862086109429812) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 109964048269376) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 882793492593016864) (lf 120410416455883) (lf 120410416455883)) (lf 974899)) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 1117012562812010586) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229187940496) (lf 999900284157935664) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3547567)) (node (node (lf 101715631349911) (lf 8043744270026546003992) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526453) (lf 8781343810401557757964) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 13959299142) (lf 15101305045) (lf 15101305045)) (lf 3424567))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 936831191234428950) (lf 13490495683) (lf 13490495683)) (lf 131407143526567)) (node (node (lf 918828891447050372) (lf 981884783385329718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1400875) (lf 8043744296414825070664) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 999900283352629284) (lf 5436448781) (lf 5436448781)) (lf 8523800679)) (node (node (lf 117108257235091) (lf 16643981323) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 81372987424776) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 999903583229689918) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 14698111123) (lf 810742494416699420) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563482) (lf 1071957875780075532) (lf 104466222563482) (lf 104466222563482)) (lf 105785658228184424395685918) (lf 3227975))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (node (lf 1482917) (lf 128654940913716) (lf 1482917) (lf 1482917)) (node (lf 56630151028807) (lf 7453277323980437848090) (lf 56630151028807) (lf 56630151028807)) (lf 1908937)) (node (node (lf 1695919) (lf 963880280480464968) (lf 1695919) (lf 1695919)) (node (lf 3288702989) (lf 117661435084876) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 12349390886) (lf 5436465223) (lf 5436465223)) (lf 25233924214)) (node (node (lf 47832447049751) (lf 8633850929201975492632) (lf 47832447049751) (lf 47832447049751)) (node (lf 846777897163571348) (lf 90169080578056) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 13960151120) (lf 1761367) (lf 1761367)) (lf 3391773)) (node (node (lf 2080595991) (lf 12885426204) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 8560009907512451268628) (lf 69823216672815) (lf 69823216672815)) (lf 193520556818464) (lf 3490135))) (node (node (node (lf 1368199) (lf 1105948) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 8634031089679745056822) (lf 12282290339) (lf 12282290339)) (node (lf 57729259970569) (lf 91270202834976) (lf 57729259970569) (lf 57729259970569)) (lf 1957999)) (node (node (lf 10805715081) (lf 116557293273172) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 9150566962934502342742) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 114360350015526) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884563640382)) (node (node (lf 7896026202252887867526) (lf 8486367048604578218008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 9127378952) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275482) (lf 1044939574134489150) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309863)) (node (node (lf 1318945) (lf 14630469660) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 936830091722801172) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7181492323) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 7527136367765052981292) (lf 123708011454609) (lf 123708011454609)) (node (lf 97322144410151951708749891) (lf 855785094336987158) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 61029942616135)) (node (node (lf 1663115) (lf 12080021511) (lf 1663115) (lf 1663115)) (node (lf 15637880997) (lf 117660629778496) (lf 15637880997) (lf 15637880997)) (node (lf 129207314784459) (lf 936836688792567840) (lf 129207314784459) (lf 129207314784459)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 123154363039840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 15033417824) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 104465416306736) (lf 5704933443) (lf 5704933443)) (lf 3227913)) (node (node (lf 6789122479188201341064) (lf 963853891597418520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 8560009903114404757516) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 8560226109981379395658) (lf 1826911) (lf 1826911)) (lf 3309887))) (node (node (node (lf 1597603) (lf 83571943637016) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 111060741341206) (lf 117111747322053) (lf 117111747322053)) (lf 1108013067185963174)) (node (node (lf 1187979) (lf 1116992772206690358) (lf 1187979) (lf 1187979)) (node (lf 11611234467) (lf 8265123239698251857992) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 11006427172) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 117110136316053) (lf 136348502573176) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 675614715594063880) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 936856486981271620) (lf 46734814781461) (lf 46734814781461)) (lf 3227927)) (node (node (lf 15944730714125) (lf 11543085084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581245) (lf 1044912086343794700) (lf 1581245) (lf 1581245)) (lf 123710025162911) (lf 3408201))) (node (node (node (lf 13221601413) (lf 83571944439832) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 7896071254737473241142) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 909811792090808346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 61030076801099)) (node (node (lf 3288473613) (lf 109960223506504) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 126457528238156) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 855775193363628070) (lf 6375989323) (lf 6375989323)) (lf 141303956185273)) (node (node (lf 84023517546408279781031942) (lf 7379508360984463310872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 828759097586614280) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 14899675230) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522845)) (node (node (lf 6375596055) (lf 963882476215304220) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 91269397528596) (lf 12953575607) (lf 12953575607)) (lf 123710025212113) (lf 3490139))) (node (node (node (lf 9739988966106397196292) (lf 9060728860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 8486466144289054965814) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 828759099197227040) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324303)) (node (node (lf 14027071633) (lf 1035945571099918422) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 1044936280029069354) (lf 114912858317001) (lf 114912858317001)) (lf 17248821441)) (node (node (lf 18143619768341) (lf 7527172385566955733016) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 127552476479496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350171) (lf 127556100358206) (lf 122610379350171) (lf 122610379350171)) (lf 3244331)) (node (node (lf 53328528777241) (lf 1053968763756265500) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389089) (lf 8560226080294565445652) (lf 106115691389089) (lf 106115691389089)) (lf 1859779) (lf 3506539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 999900282413105174) (lf 14161633475) (lf 14161633475)) (lf 56631493189671)) (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637815433) (lf 123158187999296) (lf 15637815433) (lf 15637815433)) (node (lf 8634004080183119200394) (lf 1071944679626948640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859763)) (node (node (lf 46731190509587) (lf 15435874315) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460881) (lf 15436071014) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 11811733552) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 828750302635278472) (lf 8634085116382599184408) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 855785093665898508) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 127557308317776) (lf 69825498701911) (lf 69825498701911)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 864774700399067160) (lf 2483101701) (lf 2483101701)) (node (lf 1315075282931302404) (lf 109963242962996) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14295867589) (lf 8560289131788860375062) (lf 14295867589) (lf 14295867589)) (lf 197919140266056)) (node (node (lf 1695889) (lf 981890280943468608) (lf 1695889) (lf 1695889)) (node (lf 15771984035) (lf 123158724870216) (lf 15771984035) (lf 15771984035)) (node (lf 121509793800333) (lf 127554355527716) (lf 121509793800333) (lf 121509793800333)) (lf 16712130743)) (node (node (lf 954862087250813074) (lf 1035911484024258584) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 169328347856932) (lf 84671522357256) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531270608053633044) (lf 1507398) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408153)) (node (node (lf 1279039888305635340) (lf 1035926877187244060) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559213) (lf 82473304375316) (lf 12953559213) (lf 12953559213)) (lf 8265145767599913156766) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 105562176487452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 8265042165009354391606) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 122056126218266) (lf 44535120453701) (lf 44535120453701)) (lf 129207851638955)) (node (node (lf 5435957257) (lf 13690830859) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123812) (lf 117661971955796) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448523) (lf 8781505954281794551846) (lf 14027448523) (lf 14027448523)) (lf 136905708339384)) (node (node (lf 100615985504407) (lf 8486322012608304431128) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578662) (lf 936849886690279432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060220809366) (lf 1071978769453793374) (lf 122060220809366) (lf 122060220809366)) (lf 3178789)) (node (node (lf 12819112095) (lf 1053958868151468060) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 936849887495585812) (lf 12819292335) (lf 12819292335)) (lf 123709890896033) (lf 3375457))) (node (node (node (lf 10268844169) (lf 918828891312324652) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 8486511180285328752694) (lf 11208532105) (lf 11208532105)) (node (lf 127556839309448) (lf 8560081971703559094304) (lf 127556839309448) (lf 127556839309448)) (lf 131407411994831)) (node (node (lf 1812111379) (lf 117656804900950) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 14362329174) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 11409080362) (lf 114912724066449) (lf 114912724066449)) (lf 3195139)) (node (node (lf 1261025489527685140) (lf 8265042148516679974936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639157) (lf 82472767504396) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 999906875724578884) (lf 120410684874907) (lf 120410684874907)) (lf 3260721)) (node (node (lf 35736342700049) (lf 16643981340) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557171361) (lf 693636810684973078) (lf 106115557171361) (lf 106115557171361)) (lf 15504007331) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 83571943604235) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692867) (lf 8191210135125922136086) (lf 46734143692867) (lf 46734143692867)) (lf 108203214782563847118798886)) (node (node (lf 774698310208405636) (lf 900819990092513334) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1044931881714614408) (lf 12885934144) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921925) (lf 127554087092256) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079)) (node (node (lf 46732801155093) (lf 15704342539) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 16644030584) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 130853695766576) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 10404368998033136959498) (lf 126454038577176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 936849886958714892) (lf 12819259563) (lf 12819259563)) (node (lf 69825364451415) (lf 130857453863016) (lf 69825364451415) (lf 69825364451415)) (lf 3457347))) (node (node (node (lf 4630683653) (lf 963853892201398296) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 117659824472116) (lf 12148056227) (lf 12148056227)) (node (lf 7822338331541218279556) (lf 87971265249306) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712016103)) (node (node (lf 1433735) (lf 12885426187) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 9150639012831959007304) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 96768163708966) (lf 990904631520952460) (lf 990904631520952460)) (lf 1117028512710705334)) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7674566185375712411656) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960574963860) (lf 936859785516154954) (lf 120960574963860) (lf 120960574963860)) (lf 3244315)) (node (node (lf 2214846491) (lf 1053942375476805660) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 84672327663636) (lf 35738356211743) (lf 35738356211743)) (lf 1004422578034032798) (lf 3490133))) (node (node (node (lf 319495) (lf 123154362794012) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 8486421108292781178934) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 8560027928508030550048) (lf 44535120453641) (lf 44535120453641)) (lf 129207784521898)) (node (node (lf 9731940489) (lf 14227767303) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580074636) (lf 128657088397396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 936839987327451174) (lf 16040714443) (lf 16040714443)) (lf 1810621)) (node (node (lf 118209782145171) (lf 7527136356769936703512) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 1071957875511640072) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 909831583300108350) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 14966579355) (lf 1035945568885194780) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 1071957876316946452) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564941984) (lf 3514795))) (node (node (node (lf 1138699) (lf 11543863340) (lf 1138699) (lf 1138699)) (node (lf 15637815463) (lf 1035927978309894198) (lf 15637815463) (lf 15637815463)) (node (lf 58829979623499) (lf 12349341728) (lf 58829979623499) (lf 58829979623499)) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 14630871130) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 126458467762266) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 882806693846089776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326211)) (node (node (lf 88520954929301) (lf 8633995044390051610648) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184567) (lf 693631313126834188) (lf 136902151184567) (lf 136902151184567)) (node (lf 990912328639266970) (lf 127556503011396) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424565)) (node (node (lf 87046200935750735069642768) (lf 7822230229749414133804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197695649) (lf 87970996813846) (lf 141300197695649) (lf 141300197695649)) (lf 15235326117) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 106113677861009) (lf 8633895976193365557292) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602263833815416992) (lf 91269531746326) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15168209060)) (node (node (lf 1155211) (lf 963869285364187188) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 112163071557696) (lf 11879620745) (lf 11879620745)) (node (lf 129206509478091) (lf 107762877497376) (lf 129206509478091) (lf 129206509478091)) (lf 811059)) (node (node (lf 12013723795) (lf 15033491552) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430800) (lf 126458870415456) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 1044936280431722544) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 88520954912905) (lf 8265105198911463276568) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 720652910891106316) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 14898937926) (lf 15101305037) (lf 15101305037)) (lf 3522871))) (node (node (node (lf 1335435) (lf 123154362793995) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 10066903062) (lf 117111747289283) (lf 117111747289283)) (lf 135805726941351)) (node (node (lf 385041) (lf 1008906381149601846) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 8265105225299742343240) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 1044936279626416164) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663)) (node (node (lf 117110136283283) (lf 16644137080) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 8559955857719852957704) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1044939579503476798) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 981871590588432522) (lf 900814488306286620) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 104466222497946) (lf 855760899712466956) (lf 104466222497946) (lf 104466222497946)) (lf 123710025195735) (lf 3260743))) (node (node (node (lf 13221568645) (lf 10200743947) (lf 13221568645) (lf 13221568645)) (node (lf 1351813) (lf 136351522422836) (lf 1351813) (lf 1351813)) (node (lf 56630687899719) (lf 101165405093914) (lf 56630687899719) (lf 56630687899719)) (lf 16712016073)) (node (node (lf 7600842271574581133446) (lf 13422878792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020201997) (lf 963882478899740748) (lf 3020201997) (lf 3020201997)) (node (lf 6376005711) (lf 999900283486847014) (lf 6376005711) (lf 6376005711)) (lf 25233924200)) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 828761849185206420) (lf 828753600028393480) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 47834326425623) (lf 999913478834339920) (lf 47834326425623) (lf 47834326425623)) (lf 3440925)) (node (node (lf 4228112411) (lf 1116998268757737500) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 8781370836397368541204) (lf 69823216672799) (lf 69823216672799)) (lf 1585320401457250336) (lf 3359067))) (node (node (node (lf 1122313) (lf 229387) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 116560447045686) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 8191102054232423186464) (lf 57729796874249) (lf 57729796874249)) (lf 69826438324327)) (node (node (lf 11879456905) (lf 116556688949259) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395921) (lf 122056931524646) (lf 53331750395921) (lf 53331750395921)) (lf 1720444884563509310)) (node (node (lf 7896026205551489900678) (lf 8633941001194523066392) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 111059801817096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1071961172301365310) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326247)) (node (node (lf 35736342749213) (lf 1053965465221333020) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926222913568) (lf 9932685332) (lf 175926222913568) (lf 175926222913568)) (lf 7181459523) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 864779649745617040) (lf 105564659515436) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13624713411) (lf 101165136658454) (lf 13624713411) (lf 13624713411)) (lf 61029942616103)) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 15637717129) (lf 963875881829974080) (lf 15637717129) (lf 15637717129)) (node (lf 129207314800843) (lf 10737991712) (lf 129207314800843) (lf 129207314800843)) (lf 2023635)) (node (node (lf 1220629) (lf 123153758814219) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1117015861346893920) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 882802288686039088) (lf 5704933395) (lf 5704933395)) (lf 3260681)) (node (node (lf 720660063086346376) (lf 8265123213309972791320) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 747674508655378444) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034775) (lf 122059347443786) (lf 53332690034775) (lf 53332690034775)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 774702707851493400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 819754096684089396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 114359276273686) (lf 13758963909) (lf 13758963909)) (lf 1108016365787996326)) (node (node (lf 1187975) (lf 100064618856502) (lf 1187975) (lf 1187975)) (node (lf 129204227498147) (lf 119860189937736) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 1044925280483328036) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575)) (node (node (lf 117110136283269) (lf 774702701744455704) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466531) (lf 82472499068936) (lf 1466531) (lf 1466531)) (node (lf 186922681647172) (lf 13154844740) (lf 186922681647172) (lf 186922681647172)) (lf 3277079)) (node (node (lf 18143888187405) (lf 1116987273641295900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 122055186694156) (lf 1548469) (lf 1548469)) (lf 122610245099727) (lf 3457353))) (node (node (node (lf 11074183301) (lf 83571339624459) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 8486367065097252634678) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 936833390257684506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61030076604459)) (node (node (lf 5435957261) (lf 981896874993221643) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 128656551526476) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 104464745218086) (lf 6375989319) (lf 6375989319)) (lf 140754200477928)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 96766150443016) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 15570763880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178785)) (node (node (lf 6375858207) (lf 1008918473160097820) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 7674638249566820237332) (lf 12953575599) (lf 12953575599)) (lf 141302345490641) (lf 3539291))) (node (node (node (lf 79791760533807327459983364) (lf 8455946251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8634040096878999814198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127557309112516) (lf 792721500045443104) (lf 127557309112516) (lf 127557309112516)) (lf 69826438324271)) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 1035945570495938646) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 107763548586026) (lf 123709085573325) (lf 123709085573325)) (lf 141303889002688)) (node (node (lf 13745439023113) (lf 7822320290746845429784) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 130851011411976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 130854635290686) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 35736342732817) (lf 15435874332) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744825) (lf 122055723565076) (lf 141300197744825) (lf 141300197744825)) (lf 1859747) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 116559775957036) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 1044936278686892054) (lf 15235375299) (lf 15235375299)) (lf 61029808136231)) (node (node (lf 81000834017446539126980612) (lf 98965107228724) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880969) (lf 9150593972437638709312) (lf 15637880969) (lf 15637880969)) (node (lf 8634058123378647646346) (lf 114359947362336) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1728691)) (node (node (lf 46732801122323) (lf 1117019160485757030) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 1117019159881777254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 114361021104176) (lf 14430150867) (lf 14430150867)) (lf 3195149)) (node (node (lf 828750302635262088) (lf 123155503644696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 882806691430170636) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690001951) (lf 130855843250256) (lf 53332690001951) (lf 53332690001951)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 900803497418096664) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 112162266251316) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 720660607472500762) (lf 117111747289221) (lf 117111747289221)) (lf 16712016103)) (node (node (lf 1302667) (lf 1035933476472012864) (lf 1302667) (lf 1302667)) (node (lf 8633859947400709554314) (lf 1008916276150272072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990906280989769924) (lf 130852890460196) (lf 990906280989769924) (lf 990906280989769924)) (lf 16577781975)) (node (node (lf 7822230218758660702340) (lf 1053925882802176024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856916) (lf 828750301493461000) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681532436) (lf 122058139484230) (lf 186922681532436) (lf 186922681532436)) (lf 3490073)) (node (node (lf 1279038238836817932) (lf 12080021532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 8559964871516177481748) (lf 12685058221) (lf 12685058221)) (lf 1008928926708973726) (lf 3375445))) (node (node (node (lf 1105927) (lf 109960223064092) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 8633977046484216512566) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 127553684439066) (lf 57729259987013) (lf 57729259987013)) (lf 130857656139978)) (node (node (lf 3288604689) (lf 1117004867103031372) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 119860995244116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 882796791127900198) (lf 14966989007) (lf 14966989007)) (lf 140754200363192)) (node (node (lf 118208171548823) (lf 8633895965198249279512) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578646) (lf 12349145096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951382) (lf 1071984267011932264) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 14966595743) (lf 14227767324) (lf 14966595743) (lf 14966595743)) (node (lf 12819292319) (lf 12349243412) (lf 12819292319) (lf 12819292319)) (lf 141302345375905) (lf 3408225))) (node (node (node (lf 13490069641) (lf 981879282806915083) (lf 13490069641) (lf 13490069641)) (node (lf 15637733541) (lf 123157516910646) (lf 15637733541) (lf 15637733541)) (node (lf 127557309112456) (lf 855785095008075808) (lf 127557309112456) (lf 127557309112456)) (lf 131407411994799)) (node (node (lf 1812127763) (lf 117656200593419) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1117010363788755030) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 1044928579018211370) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 109961363914776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136901614297269) (lf 6125012663782550487052) (lf 136901614297269) (lf 136901614297269)) (node (lf 999920078253867210) (lf 1044942872669372484) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 53330676293657) (lf 1032220) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 7453178242589612261398) (lf 106115557105825) (lf 106115557105825)) (lf 15772442819) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 9059926027) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 882787995034877974) (lf 46734412161093) (lf 46734412161093)) (lf 108203214755541699262988326)) (node (node (lf 918813498284261508) (lf 918834384642424843) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1044936279761125512) (lf 112163608428616) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 8781695102167609573408) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 46732801187861) (lf 15704612970) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 76974940848136) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 104465953243198) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 10671579283) (lf 128653061865496) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 12349177868) (lf 12819194011) (lf 12819194011)) (lf 69825364451407) (lf 3195205))) (node (node (node (lf 4630814725) (lf 981868290710913048) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 119858847760436) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 747682205236772890) (lf 47833655337027) (lf 47833655337027)) (lf 15638257865)) (node (node (lf 1695879) (lf 1116998269764829248) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 136352864600136) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 855785095410728998) (lf 990906280989720716) (lf 990906280989720716)) (lf 2039929)) (node (node (lf 30238247673875) (lf 7379472332187444281368) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447573) (lf 87970057289736) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112082825364) (lf 13557497930) (lf 117112082825364) (lf 117112082825364)) (lf 3277083)) (node (node (lf 2214846487) (lf 12214255644) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 828750302298767380) (lf 69823350956087) (lf 69823350956087)) (lf 1843297) (lf 3539285))) (node (node (node (lf 581639) (lf 126450682527751) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 8633995060882726027318) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 828753601639006240) (lf 57729259986953) (lf 57729259986953)) (lf 876621)) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 11140644902) (lf 16040845519) (lf 16040845519)) (lf 17181671612)) (node (node (lf 118209782210711) (lf 7822284261949826400280) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 104462731952136) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 936853181466984510) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 12819095703) (lf 1053959967663112220) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 104463537258516) (lf 175926223028272) (lf 175926223028272)) (lf 1153045214564843680) (lf 3539297))) (node (node (node (lf 106507) (lf 819754097288069172) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 128655075131446) (lf 12416508041) (lf 12416508041)) (node (lf 58829174300739) (lf 999900283084193824) (lf 58829174300739) (lf 58829174300739)) (lf 131407344681134)) (node (node (lf 10403094675) (lf 1117012563415990362) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 128657491050586) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 101166881488944) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 7453178237092054122508) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 130855037943876) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 87046201075363972919820304) (lf 98967589650476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7121298999747529801888) (lf 8560009908611962896406) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15637979301) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 100067101294636) (lf 123705863905425) (lf 123705863905425)) (node (lf 4765294659) (lf 792716002487304214) (lf 4765294659) (lf 4765294659)) (lf 15570862244)) (node (node (lf 1269899) (lf 981883683873701940) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 7896161332227578953792) (lf 15637815461) (lf 15637815461)) (node (lf 120410282221763) (lf 8560172043696106668064) (lf 120410282221763) (lf 120410282221763)) (lf 679987)) (node (node (lf 14161207443) (lf 15033171979) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 128657893703776) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1071957878195994672) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 101715631349909) (lf 8634040080386325397528) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 7674566187574735667212) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 15570108486) (lf 14832804045) (lf 14832804045)) (lf 3244351))) (node (node (node (lf 1335443) (lf 1105931) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 7822239241346715402292) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 999881586957139990) (lf 13758931139) (lf 13758931139)) (lf 1108016365787996386)) (node (node (lf 253963) (lf 12214919222) (lf 253963) (lf 253963)) (node (lf 10994736874783047434250) (lf 117661166649416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724082829) (lf 1071957877390688292) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631)) (node (node (lf 99516071190661) (lf 1106046) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499315) (lf 6124994647185017716744) (lf 1499315) (lf 1499315)) (node (lf 8043744303020015894674) (lf 1071961177267748926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162391)) (node (node (lf 18143888236565) (lf 954857684640038940) (lf 18143888236565) (lf 18143888236565)) (node (lf 103366039781530) (lf 936825693676290060) (lf 103366039781530) (lf 103366039781530)) (lf 123710025195679) (lf 3293511))) (node (node (node (lf 10000375941) (lf 10201686040) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 12080627764) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 936849887898239002) (lf 56630687883331) (lf 56630687883331)) (lf 1925227)) (node (node (lf 1187857) (lf 13422911560) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 119860458373196) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1044936279760633894) (lf 7449747535) (lf 7449747535)) (lf 141303956299961)) (node (node (lf 84023517438318590189256710) (lf 9150359763266782461976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846776247694688404) (lf 91268592222216) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232641372183) (lf 1044949475108126800) (lf 52232641372183) (lf 52232641372183)) (lf 3473693)) (node (node (lf 6375596059) (lf 1053952271081603100) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 7674584206371291693076) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1585320401457250336) (lf 3391835))) (node (node (node (lf 40133852209157) (lf 136348502523932) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282355879) (lf 954863185017077814) (lf 12282355879) (lf 12282355879)) (node (lf 12101532530700077023300) (lf 8560036935707285307424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 61030076833871)) (node (node (lf 14026940553) (lf 981902375571374166) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 9150593984532266614870) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 127554489745446) (lf 53331750363153) (lf 53331750363153)) (lf 17249018081)) (node (node (lf 7896026205551422750854) (lf 105563317338136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 114358336749576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 114361960628286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 53330676293663) (lf 15033171996) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421881) (lf 111060607123476) (lf 106115691421881) (lf 106115691421881)) (lf 1892579) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 7896107278036934131756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161584323) (lf 936849887629803542) (lf 14161584323) (lf 14161584323)) (lf 57731273252903)) (node (node (lf 42334217805837) (lf 12080021515) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 119859653066816) (lf 12416589961) (lf 12416589961)) (node (lf 129207314768067) (lf 999887084515278880) (lf 129207314768067) (lf 129207314768067)) (lf 2023603)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 128658296356966) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 107763951239216) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 828750302635278484) (lf 119856968712216) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 765688907164893196) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 127556905664586) (lf 69825498701915) (lf 69825498701915)) (lf 3375425))) (node (node (node (lf 872488965) (lf 810731504870522904) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 7896071253637961613364) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 122055857782806) (lf 14295834821) (lf 14295834821)) (lf 1908841)) (node (node (lf 1302673) (lf 918839886160166976) (lf 1302673) (lf 1302673)) (node (lf 15772000427) (lf 9150566955237920948296) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 114360215797796) (lf 114912724033677) (lf 114912724033677)) (lf 16712130791)) (node (node (lf 810731505810817156) (lf 819738698689249304) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 8559964864919107715080) (lf 1466515) (lf 1466515)) (node (lf 186922681647124) (lf 1044942878038360132) (lf 186922681647124) (lf 186922681647124)) (lf 3293463)) (node (node (lf 10477894764999764770828) (lf 819754091852234780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1548461) (lf 127552744914956) (lf 1548461) (lf 1548461)) (lf 122610245099679) (lf 3195211))) (node (node (node (lf 13221666949) (lf 98965106622492) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8633941017687197483062) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 10335338522) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13355938164155175485482)) (node (node (lf 2214731785) (lf 1053954472319729740) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059277) (lf 136353133035596) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 8191210143922015158310) (lf 7449731143) (lf 7449731143)) (lf 1153058410315186360)) (node (node (lf 100615582834835) (lf 7822239225953552613400) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 855785093397463048) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 15973417070) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244321)) (node (node (lf 10805829787) (lf 1053954470104891420) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 96766955749396) (lf 12953575583) (lf 12953575583)) (lf 123710025113761) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 819749693805658123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 117659958689846) (lf 11879637157) (lf 11879637157)) (node (lf 114362699776136) (lf 7674638256163890004000) (lf 114362699776136) (lf 114362699776136)) (lf 69826438291535)) (node (node (lf 1204243) (lf 14362001419) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 909820588183830570) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 18143619768329) (lf 7896107267041817853976) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 81373255860236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 8781695118660283990078) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 53328528777233) (lf 15704342556) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744817) (lf 127553281785876) (lf 141300197744817) (lf 141300197744817)) (lf 15772475619) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1008911880453030032) (lf 117659287601196) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1017928978064244931) (lf 855766397270605846) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 65427854647335)) (node (node (lf 112711552868493) (lf 98964502642699) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099600830600) (lf 128655746220096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478159274122) (lf 8560226086891635212320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 135255098540210)) (node (node (lf 29139004497941) (lf 126452897923174) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 122057602613296) (lf 14698586323) (lf 14698586323)) (lf 3244301)) (node (node (lf 1269787) (lf 9150593950447406153752) (lf 1269787) (lf 1269787)) (node (lf 12819341467) (lf 101164465569804) (lf 12819341467) (lf 12819341467)) (node (lf 69825498701903) (lf 127558247841886) (lf 69825498701903) (lf 69825498701903)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 900803493189845003) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 116560312827956) (lf 1351843) (lf 1351843)) (node (lf 13758931077) (lf 7453205266386399789082) (lf 13758931077) (lf 13758931077)) (lf 15638257865)) (node (node (lf 1695883) (lf 1053947874981527616) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 93469628776486) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781943)) (node (node (lf 954862087049461892) (lf 10200776728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387137825643986964) (lf 7231844327605877866504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 127555697705030) (lf 121510330671253) (lf 121510330671253)) (lf 3162395)) (node (node (lf 1279039888305586188) (lf 954863182198259740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 8781325800401094754324) (lf 1564735) (lf 1564735)) (lf 1008928926708908190) (lf 3391829))) (node (node (node (lf 73735) (lf 116557292929052) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 109963377180726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 738678304516898848) (lf 40136939708425) (lf 40136939708425)) (lf 130857656139946)) (node (node (lf 5436088337) (lf 963886877550231636) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123788) (lf 123159530176596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 107763280150566) (lf 16040730831) (lf 16040730831)) (lf 2105565)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 999900281473581064) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254360342678) (lf 882809985267433534) (lf 135254360342678) (lf 135254360342678)) (lf 3227941)) (node (node (lf 10671579287) (lf 116556688949276) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 999900282278887444) (lf 864796144030826654) (lf 864796144030826654)) (lf 1153045214564942032) (lf 3440993))) (node (node (node (lf 13490135177) (lf 1053936880133685292) (lf 13490135177) (lf 13490135177)) (node (lf 12416589991) (lf 8634112154473037873206) (lf 12416589991) (lf 12416589991)) (node (lf 1044949476249731208) (lf 101165807747104) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407344877774)) (node (node (lf 3422740499) (lf 14630838362) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 123159932829786) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 111062083518506) (lf 123709085524113) (lf 123709085524113)) (lf 3260675)) (node (node (lf 1261025489527685128) (lf 900803496814116888) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526455) (lf 6272586616372495335436) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 114362363281476) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375413)) (node (node (lf 53330676293649) (lf 7084360466799689891884) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 84672461881366) (lf 106115288670369) (lf 106115288670369)) (lf 15772442787) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 100064618266635) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 126455380754476) (lf 3422871587) (lf 3422871587)) (node (lf 11953868503918762827780) (lf 107762206408726) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 131407277777123)) (node (node (lf 7527046280383705464964) (lf 954863185621057590) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044936280432230536) (lf 9150503904843137646664) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 42336231399437) (lf 747687702794911780) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479)) (node (node (lf 46732801122309) (lf 1117021359509012586) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 828743704423596040) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 936853188446388286) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (node (lf 12013887643) (lf 999900281742016524) (lf 12013887643) (lf 12013887643)) (lf 69825364418639) (lf 3162439))) (node (node (node (lf 9463472261) (lf 1008889888475185176) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 123157382692916) (lf 11611185285) (lf 11611185285)) (node (lf 56629748359235) (lf 7453250302382673575962) (lf 56629748359235) (lf 56629748359235)) (lf 16712016073)) (node (node (lf 1433759) (lf 105562176995392) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 13422805064) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 101166210400294) (lf 1695823) (lf 1695823)) (lf 206716307161192)) (node (node (lf 30238650343447) (lf 7822194189957278826520) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 8191075019440519381000) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 999910180299456586) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293467)) (node (node (lf 4228128799) (lf 1035933474257109020) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 7674566191972782178324) (lf 69823350956079) (lf 69823350956079)) (lf 53332689952801) (lf 3359063))) (node (node (node (lf 1122439) (lf 128649974218759) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 747685503771656224) (lf 57729796874309) (lf 57729796874309)) (lf 876589)) (node (node (lf 11879456909) (lf 14227767307) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 14228111444) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 999890383050162214) (lf 1712209) (lf 1712209)) (lf 69826438225983)) (node (node (lf 6715326495144419672198) (lf 7896071238244798824472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 8191210127429340741640) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 12751257662) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 14966579351) (lf 14362001436) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028256) (lf 8781505944386189901844) (lf 175926223028256) (lf 175926223028256)) (lf 1153045214430625952) (lf 3457383))) (node (node (node (lf 221195) (lf 864790093561856052) (lf 221195) (lf 221195)) (node (lf 15637880999) (lf 136351656640566) (lf 15637880999) (lf 15637880999)) (node (lf 99739700883462732043010058) (lf 1044936279357980704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407076245678)) (node (node (lf 12013707411) (lf 119855828156506) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 936849889374634032) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3449251)) (node (node (lf 101715094462613) (lf 8634031073187070640152) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 7674539165976971395084) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 13556596806) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 87046201075363972919787536) (lf 7379517379178834346028) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545776) (lf 90170020102166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15571108036) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p26176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f463f887e88f9f1fc43ef47ad8fe21eb237dc8110df51e363c687e28f3b1e343e847598f9e1d623a8c7ef0ea11bce40586f28f37202c3ce475590161d52344c7f70d111bee3f9868888171e6c20540138df6004a37bc6f700251bd637a80128de71bcc00946ef8dde004a741c0cf00ae3a0a728c0f500b23942079c1bb01e53ade35886d09be702246f9433b809a0cea248c08b0921028e04280a2813f021404f44938116124a24ac08b092909b6031826c856b022415a415f80c2057a0b2c06102c9059e030816680f3017c03c409d810a027204dc0850135028604280a082c701840b1416180c205826d6c0871b59069604381a49b4b018c6d24e839d0601aa079c07f01e6069c0cc4eb58bea00b2759c4af09f939660688e589cff1ac436641c5838a016c1a78e7e8f131e24736814b0b3a1cbc3c583c88f13166c2cc878907911e1e39587869d6316dc2dc851d0af53abe07584fc8f171f3c3c544038dae1b6c1ff43fd88061b641fe47b18f1a1ec239bc8090e6d3ab626b84b89d5703c40b581449d5303f40164ea783a203126dec14f02151c860228dbc84b3016c12c40a98e4202a2752c66515013a8e0768ea189aa0312389c71301293a7e18580c49cbb1e7c38347af841a176a3d0c7a110161eba3d1c0e9041d1c7e0548e5d028d1c6e054871b0e3e20243fc87070f4601b40038448892f022c24b4e9d89aa16ea74dc34f00193a6601780948f671c2c3b544e98f6613a274bc2f70cf91c9639280a89d2b1b7c1e44e9381521c6c404870700dd3a4602b816f028d3a3e38d80a89d1b390c12c4e8b830e04c23c4c78901511fd640687f50d113a1e02b8e869d131c2c3b84e87806601aa725c16f019e0b7c006476380ae00d4231806c8e2b0f6c182400d80ae1c543e7876304ae00340028e4a8e2b015c387872f0e291e2639087ef0f11393600980a91c9a1bca3d4c78d0f511c4e38980a88e3b1c740544e8593a60f92741ce6f03f13a0638587169cff03d40a247618a1e16342b142a581020a92168c08501be0b443b04e7d8412177a4e9c7ff0f2525fe4bf81170236274a4bfc97f023a24d273dc5091c711c0638087ba9cf3140c2e14e778d361b0273ac8130f8f20343e347ff90021ffa391c723015139ce3e187db102d1ede40687b69c5738ac1994e718d4a164c3724e3f81ba395a407c811101e38ba37ec0db0df902d605780b51c7d1d9e40487668ebf1fe43af4e6f8e9e1c2e3fc870a9cb3016c72c4e6d80b202a472e814a9cc738ac36047698ed2398c18141858082061272cc03100d538b671686c08f4f03543b6475b810a038404d47138e36202438946fd810a00fc04d46f98f5202a437e87248de31d6c3b186f10df21c1c3d38e589cd71c7c0544e599cb201ba734c7f90f45399e3ba83029ccb266c4d0866513391db6054871b0de21db4181471580d6000c0a2409181220c0438a8e6390161dba730c08b1cbf134c0624e5b9cb602a2395c7f90e55397639587f90e3d396e3908dd302891dd637c87749cb3001c2254e57810a38fa393c8090e4d395602c8033019e05bc729c06b1c8302a472087068e7b1fbc39e474d8f3e1d32723ce470eb539460e181449c9f20243ad473990161ce23cfc8090f3d3936405871c8ec3012404d472d8e5a1fbc3b04e4b828a01ac724c7271c8f20243834e458df21d8a3f2c80d0fc9390e3b180a90df21c8a720c8090e3538fe023809a9c7b36cc35f4db78d3636da71dc42b0f0b161c29c47038e061e1271cc52f1c6f1eec36187018e022012382c705101d38d60f585c29c67055c1b54e31821a0632717c69b0dc938b619a8e2b8ffa1de640687789c531ff436146ff8ffe1bfc3c983dc8e0b1c143fd86c29c4f1aa4222854a9c4b043419a4e238d661ba41bd86d09c431a1c19a4e1f8d361b0a70ec5c30a0e1f5c70dc7b90a5d386635386e49c2f07d41ef4e158f1e1e0640887809c271edc40687d49c2307c41ef477b8ef60f7c37f87929c1f203c40887769c1b0c6419a4e0b80ee11d2704c5810db9381e0a083549c0b1d143dcc8010f711f163e288110e811cd638087349c071ed4700c8110f8937fe37f878306a937f62a58dfb8f6a1efe40887be9bf31d146fbc8010ef537d635681410a9937ce17982b49be3161c21984b49bdf1a2c6f6c6e70d9937ae2c0848b096937a62e085038ffe20043eb44f989f202cc2814de78d4e0ef41a94de58a0e14b26f1c019005210ea113c227044a0e9a19dc33b01fe04ba6f0c0fb025d377e5b3845916c5377637386d49bb70c0c3ad88090ed937661d783a69baf0ecc36e4dd581660304107418580be038c0c280789ba71fbc3964dd1875a0c841a04dcf875e288a6e6c6e90da9372e35786d29b93038c0e88181041d371e2c284bc842f02b405c82128423085c05782109b8b13542804dc3817e084a1fac3f501d20c522acc2f10cfd154e2ac868d0aa537062ea85d30db936fe2e685cb0db916d61218606849b022c206824c8b6316d406085b09b7b017c073846900f1093625284d3092108ee126823b005936ee2c286dc9b7313bc27b80c49b6f1b046dac6e31b671fec6d8c811101d36be34f86c29b5b04240d24dab8d421b0a6d4c5190a3600b26d3cda70cbe090c5214da78482090c4fe4da584520bcc1364da38b1a368628785609b3f138c6cec44508cd) (q (ReplayFast.packedGroup 6 0x401608c811711051f163e281b2a0070eac36e50018a2a3ffe35c86969baf1bac6eb4ffd8d660dfc3684fd58d021a0c7ea4f9f83a63e7a7fdc48b09753d9630085ff00a23d927fcc325024a0d1a7fbc58f0ac13fd6211843100593fce1de83de9fe3012c0514ebb8116022475d4fef888a34c27f6c0850112092416c4349847a0d227f5c42f08e53fa63df854c816f04647c240ab896e02dc05585009f9302dc055808b010a3f227f3c2090809233e33088ce90ef022c0448e9910f521ce43b88729fcb046c7f148778116022443b4fe3866a1dfc40386c29fc33c742e148778cba3a6443b4fdf8632045c19a4fdd8d6a155a7edc5831e753f663178600919f022c044865f119d3f3e284852e9c0f022c043857f1f9d1ab63568e069faf142408d8fd58a5e3f4e19a8fd18efe1ef27e7c5170af53f36042808905b1187e30f8696919f3a64467487b923a197c43d4dff9bfe20527e5c3550e06201a7e4c50109713f1e2c7856296ff06b40d38b7e9efb0ecc7be4fc58d623f0e37486d09f8306ac5c447638ec639240a24fbf82ae3ef628a85569f771de416283389f73368c2c687c70faa170a7dbc5b9015e13fa7dac0ed09fd3ece02d82190ddd3ec607a871e8997020c26587989f5f08641184fad8d461b8a7d5cd2d08c2350a021c04300f1203e40787fa9f53366c67386151b0d3e9e03085529f4b3c446d54eed9dda112273ace750ac5004e3d8801285730ae41524fa38dce1b720ccc1c301ea066238cc0370e313e8640587169f3f022417a80c49f3b1bcc384471f80b21c7a3d9c7b305493e6e10e82a49f3301440164f978be23e5635b86969f270c441d9809705ad3e46267860b08951c6624e82bf0e3202527c7c1d70206059a7c6cdf70f253e2e1e5832707413e262ce866b0dc1156626e85589f0f0e2c1a14f858a0e14ba7c0c5071f013e0e2e187d9102d3e06738852f1eff1ee440a4f7d861a10127bdc38f1b993de611e83409eef160c29c41398a3a15da099c139003204ca7bac42d0bfd3dce29c8f718d2217fa7b7c5171c753db617a83d69ed7145c29c4f6989ba19fa7b3c04b09563d96206843a9ec71b3434586009ec31a4c3024f5f8b1e170a7aec57f0a2e14ea7adc48b1db515a62cd85689eb3141c3db852c9eaf145c29f4f5584920d1a7a9c38506913cfe2c0869b0bd2122c2ba8f3f0ca93d4633186e08ab71ae42ad4f4f8d720da27a6c42f1e97145429e4f498b26170a7a3c42f0a813d161d88f4384860d227a0c6eb0bad3cfe331858b0dc13cf618c83bd06a9103e34886010bfe0144207843a9e77145429d4f3987621b7279bc58b1c5d3cd621986049e671ae40ab83689e630abc6ec4f2f8bd21952796c3b707453cae2c0848b0ae93ca63db85931e4f1f542e04f25885e17fa791c5ed00593c862c785649e3f01dc23b4e1b9c361f2278ec7d50fae1edc3ff852f0d021b0a78ccf1906693c6e2f685eb00593c6634186c29e2f145c2ba4f15875e1b72789c69f0d863c464e983de9e1f04740da4f0d855e195a785c5e90c013c2615783a09e0f089415a4f05861a0ffa781cefb0e893c0603f807d1dff07c40d94efd8ec21f2477dc7ff0d853be628485669def021406e80c49deb16042bd4ef380960272408c0eb102139762258e5d00dd3a860ea80eb1d413bc62f786549ddf1c8c3c583c69ddb39740364eeb9a26343e22b8d0e9dd300fc04e4ee78b5a14742ba4ee59b92060476d81608adf15bc6d64ee38bde19f22eec5dd0dae1762770cdcd1bba084a76fc1d702fe057a741c3db037e3a0a76ec1c9069e0512153c2e5043a396415387069db714742be85a50ae93b6606184fc9d6b17dc75a42ef85de0c5276bc41108753b5628a85389da714242b04e4784323a1c72382569da30c7c1a04ecf81be395a766c06103ba0312765c3f10db93b2602680fb067e05fc0974ec783be057a762c2f106293b0e2f485fe9d4f01847534ec1819200bc0354ebf8b0e1b7275ec3d7064e0e9a1e7c3cf01893aee2f7865a9d73145471d4eab81f6059a344c4dd05f919c616f860d0ce1102e20586889d3317a432d4e6f8bde18aa733ce6f03f51c6673387189d23161c29d4e8f86661de43c883dc84bf1cb412f46f79ba61bda746c1e303190fb61f686dc9cab0b7c3068ddb04b113a63cc84e89c97061c10642a78ece0a9a17ec2fd0cfd20462e78212901b03ec0af480b8e1601aa404c0e1095e027a400c79707bd1046208840f0d2d1fe617e83d68fef1e043bb4091819600dc15f80908fe70ddc10a436d9b8214021b2c3650d1e0db23c4c1cd0f11024603e80908e2701f438947f180b63a32378c05d0de11fbe0de8e548e2b0b8438a47e9837a3aaa3f1c1bd1d211f7e0de8e4a8fb701f474c406f80ae01ba035c05700d501b602b806c833301fc0cc425780b6095a04ac07d0129066e03f819a88970174225448181061202224c05d0891113e02e844e889b0174226425b80b6096a12fc05b04bd097602d825c829701640a5414780b2051a0a4c0590291051602c814488ff020c23f409380fa024a153c081054d1f0640087c08f0720043c14743901a1d0a37ac7f90de91d5e3fc87568f33202474746ef90121bba3cbc7990f2d1dfe3cc877e8e971e643a547d98fb61f623e5c7db0f951f0e3ed87c28f771f6c3dd47498fb61d22205c7f10815) (ReplayFast.packedGroup 6 0x154068882708b6115c22e909d2156352c6bc8d91185e365c14585d509fa32c464c8499095e00cc0de8443175942ae37580bb017201842e885cd192a30b43ef834b069e0f5c6b3509d99ca173467148279a66422c4138d851956173414590889ac3072474d4827a0c2358484e82df104e1fba830c061184935863759061213a358445c509d9b0a17446464d618dd602ec05c806107b635841eb834b0fbe30926b0cd5d0b9a3582830c6e70dd6119483084c70ba2249c45c8921191a0f6c6db4e43a126088402f909d16c6414402f8ddf20b211445b38b6b08a6130c5b090a305162d0c853806300be2d1c10c8b6b00c22cb405d80b900aa1bac2e88291167a2d340de80d705be390c5ae83d70696095c3af88271cd5390e16f81bd00aa0d3c1ed82571042390a854c80f1ced429e2ef86dd214b061c00f8015067a04ba851c021002a14dc84fc5850875427602f8b5508a202f4056909d09f91dbe3aa876ea0f7114483d509da126088482c85cf00c6018402f80550932427484f8b63165a2d1c59e8b4316c206f401e845516d60a445a680d51b7e110c58e90a1875e4282221c2df04320afc22150a1815a005404d44438e26025422187170ebe096284fc28b067e007c00a81371ee23dda84ed0930442416400f80151b7e0cf42198136a1370ecc16d50998d42398c7065097803e005409b50958042005425685370875424e38e8904a12302e40568187041d423e3fe908d8ef23832845c06319b942266c184651b0d421e3db853484432f94746845d17de3a342288221206e40fe22d8be884431144746845708b608845f68be900c2017c2e78bb3178206340b78639207d41ee05e80ad09f9024e0d4809284432fb47ed85a517d2017c0308021002a173c5f08bb31782063421d816f095e419c5b78bbb035220aa10fc221043e1bea839c6fb0ff53a3602f8b228e47017c0308e8c8e3b16f407a907308a202f4056805f0a022d9a30bc5e70c01184e348868b0aad04f643381f1117903de16f80550e3a1c8c3f886f31c8a185c30980f701f2095c37d813d0ff61afc4245073a0f618bc07a8fa120e542161738e9aa1070a4468a508184b20d2c82b5073a0f641cc07a845120a602f405680630a02338c1458caf006608641488d1501a20b7c83f884900d6391c1c6837d0e0e415c7278258a0ff018461680b9015a05a40b7820f192941ee07a8451017a02b483d85011b0541f61c38136a0f7117407a8451017a02b42808d928c5b1de419c46298c5a1a2c3145079805e394a839c0f508a202f40569072a0ef34cc22e8d4ca0eb30440b78c7aa0e714046a14fa19bd21b12286c451206d03d628680f51a65024e0178fa1012530d68398c3503562e12839c1ad034e2dea07ac0f5017a02e42dc9060964f1a1c341854a81eb2c9c07a81692092417a838c16f176503d6593850d09ce03d4421907108c235c2838c4651b0e17f4031806100be309466e8be5031a32ac0788e870e0e1c9c76e8d5f07d6085a748c5151d2141be34d86e0a0db122c32a40f5964e1184232850d09c2139c4218543030e361c6b88c8d00c230940de806319ba17f46558e870e0e1c9c3f18149001203d41a787ef189e357c172839d19e540ee1eb8d5e964f143437cc05f16c5143627084e720a6116422d845312421b143fe87fb100a1edc6d887810fb241b446e8de50a6a14b42e186810d0e143428590510df205ac81d88428df3209c031806100be015459389270dca1b840df82e70c2a1be4227503b82d2209c0de871f028e1cc43d4844f071a0df445c88a704aa40ea836c4e311a2114c22d805f08662d82835c3eb042941a610c87f088ff102423f4fb183863ec2833c0b9003e0692832c0bb01720f9c1eb504f82d6170a09fc0b9015a05a410a813e9cbb191446240058022001472e4e4d83c6062a09fc06100be413a09ec13f027a3932831c11b0a69418602f8b6908b6361282fc06108b630940b78c8c9d1f0c64747505d80be2db430a8b62a0af02e40308c2d1b060d3c30a8d670ff23652829d05320ad416e0308fbca0af415c1c7806319ca0184617905920ae02ec05c80ad20b6085464c816f06fe20c41a783d71ad1416e1c99056a0b3017c5b45057a0a6352a82ac6450da5414e05e80b900c216e42db86b10a3a155a828c05f16a9413e5d8904f163e018402f8b2982d62ca2827c0611762017c59a504d803e00540984bb1a09a05bc0b88bb0a09b2ef40b68bf8a09702f40568e0909f5412605c80ad041d3b8e05e80bb00c61abc3158ee30c59411e03180610d660c9c1b5504587ba1e5c40c50438ef20cd2803c3ad0db940168029006a083018402f8c0d16a205bc63b503f908220d4222883aa07b018c030831f06d540ee1dc8352a073179c3155037817a02b42804dfb8a0e40d46fd8df4a06b046c7c247f185be1fc2378c6f104b140ce3488695045940c6193902f875e0e8a816c21920570ba412c5029807e036c03c50278956409620684909d2b07341758e94a04701640e58722a043037404d417b82f6058280fc58109063b9a80ecf110d89406e3dc8792a033197452f5017959640563308a1e94432b343308a20a0271974565501181d6176a807c65d1581403632e897ca01719744e84f8b87563e2a804c06100be08240c65007905620e408e882ea00b4014427811b10ad))) (q (q (ReplayFast.packedGroup 6 0x6660dd86d90db6177c0cc41fb85ca1fba0ccc1bb0df200340b880cf0062216c1cc81fb011a06b440583f901ea313403587070e6e06620fdc6f9001a05c4067803100d61c343a890a10376216c1cc86f9001a05c4067880b186a2e9c0de80f503f50e6637c800d02e2033c03190a1101606f41cc8ba7171a11945d5829117220e5c16f8e9b1749216e0dd86f9001a05c4086806100be34c40c580f5107d0e6600681ad2142202c0de86f902e2033c018806307f203d466d8399072e33c46ae82e51d350fe60de80cf07f1202e006806118462dc407a81ad10b506ee030880b037a06ec0df8bf3182e0e5c40581bd00c207046138dbf0a19202e22880bd015a140437c800d02e2033c0188e4b10161d3a725c5bd0df200340b880cf03f6003472581ad1751392e0d380b9003e428462781a5015a005404e84a7095e161404d810d00c2017c6df8575031a150434a8f55200903d62df80f49c8702b400a82cd01353256040821d0de52d0e7d388f08fe3008400a8583213d17662ff85d58d2214fa221c34f0fbd0fe60b783f19cce01aa04ac2bf01290cf61fc8eca81ef1c0436240938f7a1dfc19c400d812603dc006845100be2f545aa8d33212a07fe22b8d2c812700342288021003e005404985850b0610ec0ff8137070e04c2049c0f7001a114405e80ad09f612b404981ff80be2c8c5f2845717c1024e006845101ee02f405684fb0dae1b6c82590670962161c256849909be07fc2c58fa700c2017c00f80152122413409b816907160e14049833d0a8e2cb422b8c1e867b23a446b885911e222c478e81f10b91024e02f8b63191a2ea462780cf012503de00681ff0b16007c00a87f90baa03dc848833d0df2360c646846120be16fc6b8883f0a6e41f219ec58b01ee4244118858b1f4e018c03083f108b6338c6168c9502de41d484140f7803e00542ee85831d1500360ff858b1f4e018c030805f067a00343fc85d501ee1be42668231169a2d9c5968b4701b20b7c2a388230516408c5a18e450432095c1a5834f16ba110c83b85d6888702e405683f1030e41aa07bc7f901ee4224845858b00c2360c6898c25098a0b7c1458cab0886424464685bf104a1fba221c0b9015a175c2ec86eb1c9503de3fc858b1f4e018c03084cd0442117422d8ce3185a345414581cb0a8e034483a8caf104605a4033821920fe1fc42eb843f0d9603da006c33d03fe162c22880bd015a018402a903f20a21434006845708ba41ec81d8bb31812307c6188e4301a20a2c6e08bff09fa2fec0198499095e07042218b72a07707fc00685470b1640ea83dc58b1f4e018c0308827180900360318cdd00c2309419e8d1303fe40fc828850d0b1600340b78be5191a390c6e0400d85be40fc06881ff03964144286858b001a3a6c1a58be51abe390c36e9077817602e437583d6a0eb133402a81cb0a8e208c832c0d105be1e6438f8707000601aa828d03f20ee0cf4031805f1a66115c69685fd052d40fe0ff858b00c2017c5b18b2d0a8e40ee7d388ec9d1b1a443024e438db242942ed4d598dd61b741f985da8bab3a3481f8be4867b07fc2ea8d59067a1fe26acc6d90b16114405e80bb015a14042ed83f5875e0fd22eac1ff00be17545aa87f908a202f405685011a661fe42c58fa700c2017c60885471b82064c83a883a8ff3414469987ab88b6350a2eac5d5067908c611082308bab1b741fc8451017a02ec05680610522140427e8283062a175424c82b70ff23564233845d095e326c6188cb30f562eba6acc1ff0b163e9c030805f165a209e2a388ec8ff302b422880bd09fa017c5b1849900c21c742578cab191a30945d487ab819e05bc0198e871d02025238ecd7108c6361a233c45708ba35ea1f8c58b1f4e018402f8b3d16ce2cb42df854711d10cf617f829104620884857423180be377c5b5422188b611746c941ff88a208848498e4303fe116c22b845d067a08c41f88d930522350a1f8c45108b6115c19e8827017602b4030805f003e005436e846707e2064c38e8315076204ba38ec01f002a0ed409743f1817602b41f883af0629172e69682911af50cf68518d790b9635da118ce4303fe116c1109093104e08c419e8d43214a177a19ec2212126390c0ff823108ae018c0308467067a32146968c1f19ae343c067816f037a1f7c16f8e9b069641946ac433da126390c118822121260cf4233c5cf214a352a19ed07b0442018402f801f002a10cc8268193067a04da118c8270db907fe11090931c86209c0ff84511a66360c2308d712146429a0ffd0931c86361441380b900c601842e585cf1a66309466e8c8d019e05bc0de81ff1b0e1b741188d1305be1f7c74d834b1abe0f9c3fc86291b121834488423187e20a0c655803300c6337405d80ad00d61c243aa831504320adc11941ff9c86018461290931b0a173c646816f019e34cc38e82311ae200d40358061184a173c64681bd02de033c0318cdd017602e4386875103fe0f641488d130fbe0f6c1a5903a846318bc0308c252126390c6c285cf191a05bc067806319ba34cc26f84190516119c65587ab0066086474387790e121d541488d130fbe383416082309f7f1ae47df4827904e42b469990af0b9a3612857d0890522344a856c45b08ba42742e68d932106350a84ecd4b1b2e0a4468b482788a202f4056806300c2) (ReplayFast.packedGroup 6 0x3e9c41d42a78816114407a81bb001a05b4078810d0b9e3e9c26083f903f60a9c41d854708f9130620585cf1f4e00340dd816d01ea117422b806319ae35e42e590751a1d0a9e006810d081640242e78fa703c616f422880f5037605b422e80f103ca01541fc81fb08fa072c266854703fe0a9c41188b10e621e7436285a10b46201c3cb83df07ca0ef41df80d10f1111f607a845d001a00c40f280631b2e33945d68d8d213a01f42048e590e0e3ecc1458cb0854f151c153440b801a06ec0b680f503ca102c23e858b0a8e3e9c153883a88fb03d4205847d037600340b6845b01e20794086806300c2017c8298849031a078c2e387dd0f2e14341188ce3071a22f41488d151cb21c1c3938edd07bd11f6484847d20a5102e22880bd015a1404205447d8b16151c7d388e8881700340dd816d01ea117422d81e500c208c420585530b163e8423e883e86a301842a980bd01720d4223ec06319c60e341be8639114a415c481440b81ea06ec22d823108ba102c22285470a921afc40287d90b8218e4481440b801a06ec0b680f508ba116c086806100be23a441d86c5031a20140f1836d8fb217221a8cf5d0b6d0a9e1c988f083770d4402f800d021a01840dd818d108506ee1a881e501ea003402f836d04622d9c22984c316c211f420584c1037607241538b5c837703c402f80551cb601f40418b1d16ca12ac0dd42a788a2017c07a836d16ce114c5b084cb0fe2070c5998397054d102e02f80f506da2d9c0f2800d01e20d44261840b00c62d1c05d80b906960d3c1eb8b5c8997079407a836d00be2d9c00680f106a2130c265447d80c6017c5a382df08f9130602f84c0899702e4056840b0425130606c847d85222d32205c06300be2d1c02a83f707d62d345ae82df01b20d3c0e48e5b10360de440f436d86a203d40068451017a02b428080f1017202b402f801f002a16f42e78fa716d2072c266854703fe1cc43ce88590b4215740d28b330356157c58e8b65094e02721a8c05f03ca03d400680b9015a05a40b58b3d06da2d842298b67041a043482485d30a820d421b6c05f001a05ac59e8169017202b41078451001a079402f816b167a1fc41b683fb07e30fcc36e436d80be00340b4816b167a0b9605c80ad04190a9e07a805f0dba17447d3882716d10796006805f03ca0a9c0b68b54854f01846084251869e22820f2c05f03ca2d520fdc0bd015a3aca0f2c1e5019203d422b8451017a02b43fc84fd173a12bc69641e5801a00c403587f903ca07ec0308c1100be03d4006810d08a201840c890370b9e3e9c6a58547107507ee38387270e12003401880f5021a1144031806100be01540c5881b04a231ec6088cc307f21fa40de80f11a7a132420481fa84a3017c006810d00c2062c40d87070e4e1c2407a845b0062018c02a8c79181e33043f481bd01e2051c21e844103f707ec37941ff8396151c0a341fb84a21e620f2c1ff01eb34cc07a86f903f6344c15380f5001a1be4018906102da0b940f2908b1cb21c243aa828b19560864160823283cb02b400a81e501390b96830810d08a20fc484483f902da034405c806300aa33741728d7f05be39641f5870710220db46c243f9804200541fac4a5049a3d7421d43f1a0c205b4018908b1cb21c243aa828b19562ea410c82bf04650db60e584ca85a3072c0a242a781ea1be400682d1054d0d46104838320090b96068806300c2309466e8d5f05be3582168c1fb08a2018c03080551dd603446128cdd02da03c472c82df0e0e1c9c39b8edd1abe40dc6e085cf072e361462781c700fe1e640a3859903350b261418600854f35c42308d8283f70a4422880bb21120fd405e80ad06d9079684484af0e3906ee0568015013903d607a8c8c8333072484240f580c206ec0cc80f5037a309207acd830df200340b880cf00620fc42de80f4833306ec37c800d02e2033c056806300c200540d681a70332336c6118ba7189a06f404d82b703ca0b441648ca919e23a1c10c82e50f6507960308c2300c6336c688880b1cb23a6c3838d5d0ece0e747cd8cf0833300340d686f902e2033c056806300c2015400a846108ca0fe40cc8c0d18062dc460e8c29013a026c25582b705223084603880b0106130472c87070e1e1e643ba81e50601066600686f908c211941fc81ad033202b4031801503f632fc5c68cd519c2027404d8291095632e466c808309820a9c721839d193e332c17087ee854f0a4414582d283f706f400680f10df2118423283f9035a05c4067803100aa07ec5cb8bab05222e444058e590fbe3a6c383870906a20d345d28727073a1f8c5c78081054e32543cc851108fa1794205470d8b0212e20fdc0b9003e06940cc81bb0df200340568015013a026c38682d105921fe4232846110b62fcc2558291104a32b467a808303f52fce2328461052235d242dc4c50982209425585711ae520961488d808e1b216c40580ad002a027405c801f034a16040de846102e2033c25585711a1a35cc36e87df0b7e131474d834b0e1a355c83b882490b7202c0de8171019e216c38684c11afd216e040808319de0e7474d8d5a90170b7c17382e51a120e74674470d837a05c4067803100aa394a1fcc1a702e2033c056806300c2015400a8c35187a31145f98c4918a202740de84ab18960a4404184c118820e6672c82df1c81)) (q (ReplayFast.packedGroup 6 0x36aa765c2290f393af604681b69d673f4c81a4eab8092028a754c31906653a6e1d5832707960e8a745c6b70f393a1608e8c629d07012404e4e7b84d218aa631cfd518c5312e1de8c4a87c31d2c3cb81f1075e37641d08197076e3bfc1f0808d05fe0b5a733c11d1faa35ca72cc525034615da725c4d30925391e04682da9c4338842994e1d8b263872721c6b50c4d39061938f969003200440c4e3d84820b4a71cc1a51d7938ae6ec8e03874207640d24df3863238aa6efc587094a134c29c85190a2e125a6dec4d30a013606059849697a30ecc5e84d7583e232626b9c62d0d85307e60f8db69ac318b435f4d5d8b3615826adc49709a612f26abc1231b7934f606083d69a2307c449a45038b86140c35f4d0f811614e429d840d1d51343634d8efa9a130ddc1b24cf581fa04ba678c00d119133be1de8fa499d3249c482859311d933863e38f2699b700a400e813499b30edc1a94cd586320cda279c4f30189330674286c2997f055c2a94cb98d4e0ef43714cad882a125a0ddc5e30d3a06ea655c6910d161542654ce0f0dc507be0f784e8993f0da464ac1d7190b040c0d24c638d86207e3fe87790f6e207a628c6870a5d3136075850091b33c0c46c4c4b8ef63832624c6390bfd31163fe86c098830edc7084c3d883214ca61dc1f1036d30d63208b1492070c344814c2b8d621542614c3d506d1308e3328ab69843199456c4c1f8cca2902316c62d0ff93076296854b08a6170260bc02d065e17d62908696844308842fa4c0d8a12303477c4c0f9fee3036701852c980f14840ad855a98070f944e986c0974f141c5d34bf79f562d525f9c1191cf52e5e2838b9697b738dc29a47298e52064a407c80f0d852f5e2f186650c9d2f4618682da975704ec2a64ba7823a2e5a5d2c6390c012e5e34f8e389723423c6d54b8f8f7a1dfc7064b8d886e2e0612586048dbf2f445ed86df17ad2dce4f9811d15b92dc60e780c496cb183c2864b5d84821812599c37906c92c760068880962b0904303490984821802481c24105b5024e08e809291d3003442a4093812614d246cc1f103612296321860690b703f409b483f83e22a62413c1cf0425209618782da904729043328a46903f3884297481189aa3eda38ec1d11dc91be634f86f8812b00dc04a446788ce1c72405c5811ff51fe60198fae8ad3143c2b4471581aa1c521fcc1db07f1102e0ed840a86a33f6c1a8417b83a205ea3f8c3bd1c311fbe0818ede8fd3075440847db81921f6a005c32100151f8e1da8fec8f670e447e2456f83b615ba002c61500091ea626e82f701891c063808dae8f3b0c9c1b347998c8a3dea38dc6a50dc1002e1d683a080031c6c000800b1dd91e2619986870a591d9e06880048e731a541b5473782e200c4741473186420eb41d1472982ca3aac0ca471781c20282378c4db05ee194433d4005800a1bc2382c4dd03c216da326cd411aaa193467546f98a0e153a265c4cb1f8230ea33cc5830a7519de354869f0d4a2c52110c2211bbd17d65b58221844242222e5c21905ce095a2e3c0db1dd1168e28b85768b4317cc016450d8d3638f4370446b87ae0eac1d34229845237ca1fcc4d90ae216da1cbc5f509121952111c22304d908c633b80c30cf107ee15782d283cb012c04d41c7808a11ac03c41bba0e61b0207ac61520550036030845101ea06ec2d0845b185a40dc03081bb01ea00340f285a108a2116c6168457183e11746188291181207ec5b98031038e30bc2e78dbf17f606b40b88e830a1a0e5c60c41c788a201842d08457183e017c22d8c2d03f62dcc08681c7031a2fec0d681711055071e22885a100c2115c60f87f10b16356405c80ad041a018403185a1180a11746188457183e0a2c5ff82190b163e9c228845b185a0a4460482df03f62dcc064810d07f230ac20484c9010600c402a81691cb21c1c3cc8231038e3d748338bf68b43018402f8b2c84bb1c5c3ab82328463015472782590c12111412e88230dde0e1c08a82308b33161c29f45498a1214b21b6c36d1009130638286e088fb1d7412b44418aba16ca164c2910591102e2b881a4873306f406a871e854f02ec056838d0629097646b844511b108c644284451111070e2938696837700340f280f5021a018c0dd845b02da102c0e1823119c6097480482911a2a034472c82df0e0e393c1458caf1c8e0864840425d88a2102c07a81bb08b6115c0e18d770fe2018c6718231001a05b40f284c11b2209742ef908300c6338c0b680f101a2396416f87070e4e393c1458edd195e359c723821907d6420212ec0f508b642ac85641c3881600340dd816d01ea115c01880f1021a018c030805f00aa0a9c0c6881b098211f412e883b1fb6169441c884b107a142429687b51c0215842b184c90812070c0a387290e621ce437987a9089e1a8c10f80f318c5097600681bb02da03d402f810d00c20a9c0c6881b08ba115c03180550882097466b85cb190a343c06781bd0731097607a8441088a102c00680f1037605b402f810d00c20a9c0c684c108fa206c228845d03ca018c02a81fb1b7e15245c48c9b18c603241488c711cb20b7c3838e4f0f32050c12e454980be0434030818d02da14348338f5d075a4012286c05f021a01840c6882b099706b40d38b8088fb114407a8457001a04346bc83f903f611f2260c58b0a8e) (ReplayFast.packedGroup 6 0x3d643fe515380c6018435b8a5d0d260dba784c3af1e1141362ea860492070ecc48141fb875e07ea04ac0cb01292ca62be8b289e870eb47a1417b81f605ea3b4c2df0ed1396e02c8e5a9f6301fc7d84fbb85863eec826431186220c2406251518b06177a8a7c04100f13de61da8f78a29b17fc7d08ff4a297013c21d4f119e221b028a4c1171fc5451e58b865d159d45165ea8b5502da30428a1c58f1c314506042808b09754456043808b0af5119e2338b61222a2daa89fc15b0aad44f60ad836aa2770da4138836ea0cb3314832513986ba1a5a89bc14f06d544d6346868f021544ce21985fe9cf7179c73d513181b6027a897c5eb085217fa896c5ed046e098c194822ca2571a4c3458368a253189434b51278a1214ca794c58b0bb52be6073829e95cf17b411c860095c72b9c5718af897630c9c7194aed8d723ca233bc67715d9074e0e98f6c9653169409c4b1f97622cd45948b1e9417197450551258852146429f45f58d6a17d2891c08701120e9a838c08b20e1345e2db83f9196307841d14bad99622eb415f8d16a19333141784fff89aa16e2178c51d1ffd0bb617682f10cad075e05790c882c3075c0b0512180a217fa0afc1d70206057a838c40d00592cf659e8bc120e22c8a88fc0f1028d2cf659e8b2d02e22fea59ec16b02da2cf23bdc77b0665438e05790e2a14f429c2bd511d99362dac68c8c310fbe339a79ec6a71e79446e18f8ffea233121c25a5117891e3cba88ac45516c5444e85c857a8fef3aa43fb8f3c9f971a6c7e58e1ea2231adc6628696a21f11642328b50a0cb1ae42fa4db586460c940164cc586523312404c04b10113316195802c98fb1a6c6da44c18d361302609c05b20c91a06340852c96af33145ab8d0318261f7c63e510d89c61722571c59315c5442e7fc8347064600b2485c90b11fe163447951098d7214841958696a20f143c2cd8e269c671ae471949918d2a0d9a4c6cd211a020f6c63d4983930626342cd8984931726442c6898a80030174000510582ba156a881c7831029440607f81010d2d43fe08d8e1c95db1a7457643cf879a0f3a87ec5571d8e15420bac45702e943ee34d869f15e543e634d86a1150143de3738ffca1eb02c405783d6a1e708bc14b50f1853e010c14c50efa13a1afa876c5090a0e2b82875c6eb1e7143a60a08c10a1cf08ec1a050e5877a0f72400c3bd100232e273ac6a50b36143c73a86e0a1c702cc2dd44f589ea13b406245f183c639e22d0c6b50d2e17c42d042658be60992870c59b1e4d39ce212853e8a9b39cc2a64f278ffa1fec3e38db11e4e158a827c7fd0ff620143db87bf0fb2413a407c69b101d40ae1bb83cb205534367388d0d10293fa67f487fa8c5717c431550df80ee11ca714c6a11c5140ae193902b0f394376352850f0b3639d437250db8632046c19a4f839f061b9286cc6810ac5435e1c986d2a1ab163c2c98ae0a1a71fc47078ea89307163c2c989829f1b385c7c683348b671de439944f389b216ca275c4eb09e543460868534a19f191473f50cd8b1a170a865c0b30b7136d66da86c29dfb1a7c77e4c3d8a120d1c302810d1879432606084faa18f3ed407680c3062943160838162a187003446250c18a3e105a827cf85209e1532301c2430c053ca628f86969b9b3ca46f2439187223732367c3930d9d42fe7fa85fea17b0dfc3694f6d874e3db41d14eb382363aca85dc2ed074142e626c84929c87179c721426584ca18aa85bc225211142d61bc8f3294bb1adc3154a05871a0652500ca010cc219745024a0194ba197c5004de99bd21b0a859c01b005610ea7cac5e71f293f1e2848fc6a163091430350af884e1812856cadb0cbe2852855c42d2109429e26c85b8a14b003441a50a380be064a2dfcd93193616fc6cb50a1a11e0e826fdc5931bf5427e1c68192a13b1a6c350869d14f542562f682370c0933863b0858d19c1424e1d183a50112423a848c08701120e92847c32d065e00b2525c6a10d3e292a6adcd5b0975422e0708500a1130bb415a50858c8617fa841c40d0925420619685ed0d2d41fe58c865f14492886510865d0cbe284a83ec4e3157141ee57e865f143141de58b865f144541ce1438604a0d7197456350678cbe281a6e5c5050d0e372a830c68d0d99417e1db9045a08a1b8a38dc59b0e35415e2cd906e9893179c6245051821a3f8a712c5930a19372e712853e9abb143c6ae463b8c76372a825c6bd2095303e2848c0ea09b1e441f2504b93de3a1458b4bc584222f12765cf8b07963b2a7b5c57f1ed530ae28a8c2aa07f07c42e14943940a3f7c4a1503b822e07a46254ae78b36163c573503783ea3eaa815c2290741402621a84bc9ff70e9c1d182f505693fb618c8fe29fa7138c2e04fc1821a35ca7dbc3272001300e0f88c029f5f1a4c1d04fab9cf21b0a7d2c10d1c193e862f682370c013e6e361822f0c593e5e35a86969ef707c47f94f2d8afe145c028804d0a7d3c9e71781971e593c8e19386b30d2d1bfe37f86c09e3b37a473b4e8f877a3a3a781c11b0a5d3bee33286a30dc138a618c87f51c513a2e1348e8a9ddb046c6314e39834a38e41d24eeb9fa614d2774c5930dc13b9622286310d86200c3e786189dbf0c6435586fa983b181c30084371e451f0e3ec87c30f761a94283859318392e3e5c78f849cf71adc73d4df39be6)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1de8d5f199a185433f8d6c837b000c09f81f9120a02ec05c80630b1606f45a186b30d5e1ac41eb806d11d623cc1de8d211abe3334364860f1ad506f609f89050a860d740de43fb80c234cc2a38c1086bb24142c98543000604fc0fc80630d5e245c006870b06ba19141c98d4d1a66183c661435d8d6624142c988ad0a8602e40568061042a1d3c0fa814117f507e648288bd20a61ac41ae413f800604fc0fc858b120a3e9c1aec8b10b2622fa09fc1f90b16241434c868b0d1a0d7436187fd0ef21edc1fd84e522ba04fc2c684e91d52337c11788d70a921064302413f87f607e4482835d027e19bc27286990006018402f876711451c8e6f2890b0b9119be41e858f109504fe0fc83fb09ca1a64482835d0d86201c3cb86bd0006018c02f816903ea0f9417f8395027e04348798d7289cb1ae441c43fb86ba07e41fd857f0d321b0c3fe87b709ca3a1446e44e5801a162c345806110ae21542a988591bca106484243fb87f624140fa81f1105624140fc835d0d320fec0f884e506323f8c086872289cb24142c584e50b2621aa272c4e509d301842a988a087f70fec0fc44e58d7221621fdc699120a1b0c403879707ca20143ec85c901b201541ef82e1039a1314346858b0ffa1d0c1fd8577032e0034274886309463bfa1fdcf0110390d760fc88950b16241403085930aa622120fcc1f9120a000c34c868b017a02e402a86c30ffa1fec40287c71b621f641fd854310660d2c35b85b906ba208445a88bf1df6203c26088b70cc60bac337865508f2368c459848b115e17042e184e5037e3bba1aec34b0d321b0c403879700c6018402f884107be0f740f182ff16ae0d746678b5f0fbe306a420c06300c20edc1be836490671a6436187fb1b6220cc42088950fe221f2420c833120a1a6436188050fb240fc0fc80031081214e12a861a9083018402f821710a2063418c9050906707e4001869900c2017c43f88990ecf0c6410b8e311fc50fee34c86c30ff636c4001868b015a018400a83fb0ece1ad4419887f113222d445f83190aa63bec26088b70cc6195478683f9042e214c04d84cb1fc520ce1fd89050d321b0c40287d90ff636c481f88510fe221aa3b3c6990d861fec6d888b111421fc447943fb817a02e435c83fb0b7222220fcc90500061a6405e80b9015a018c02f821503f220cc0068841167e1ae445885b90ecd2cfe420890503f2000c419880f015a02e410a86bd00c60e5482088ff0d6a31ec0fa88b516ca330a47fc8b1077a2282420c1f9017220cc00180ad042a1a6448286c3100a1f6471a800d017a02e42a185b900c6017c4298767901e130417581f518ca323c59f8cc1099e2d943b34833920a000c34c88330d8620143ec903f10550fee35c88f283f3000c4828699117e40dc4254003920a000c1fd8c3303f2413c42088f311fe212c2878daf1dfa1fec0cb87bf1bea3a6c456516188f21952827c0bd000602e42dc8c33071a352a444c06319ca36145b288eb0d6e22847d2880e83f3000c6198889120a0fec34c81f9108223cc827884b1b5e20143ec8e3510d5413e59988ad063241447ae4841817a000c05c85b918660fec420880f114e3e96031806119ca0d3c6174d358ca2124a420cc3307f6018c0308d090e9b0edc40741f9817a000c05c85b91866222448283fb0e9a07e435b884116670f2c599484180c6018402f801f002a04d46728c2f16d236145f6816d16ca21020fcc8dd11da1af435d860907b21a6436185070ffa1fec402904f0f6e36c43df87d90f863e146f28e2f20de152c2e085c3023a101c0df84cf03f11d3669a88e283f3035c0fc874d089534d6742886a9667018c0308b3299d304747064cdf99be3e9429e4cdf801a10bc4614c27984e2162619c00319d1309e08e810d1eba235a444c3fb120a000c44280bd017201842dc88950b2622246138c33105e050469a837710f930ce0318cdf00c2309c4078d35069e0de443e4889920a000c44288950b2602f405c85b907f6018c672869900c62d9444486b710fa3fa42a28c330c5e18a433184c098670184619863d16392d9630a8b649fd3203c1a78fe91b5d242e20c88e789be11ba464c6990dca1b841a7861511561adc48a4839920a242c2c9858f11cd1d3e425859310750fee0018905001a0fec82987990e17230c2c988ca87f7000c1fd8377071a2124482800d11921a64031892b037a1aec31e86290cc61b8440b87d91c6a219a1fdc003120a02f405c85b91a9606f6495859311e101b645085931159000e001800d118a02f405c8fa70b6e10bc7b540038d621a64482806100be007c00a8fa70b16000c449806d037a20ba036c69900c2017c00f80150e15000e482806d07f6000a385cfab03c617c609b818c80073e9c2c5854307b21a64030805f003e00542f8870b032604d441c8fab001a2f545aa8c11023a000a385c38d108517c67d381e30b161a647d543fb920a01b47d3858b0d32018402f801f002a05a40dec1350d8617c459e406d817a02e47d385b70d6202b4030805f212e01b4424820f167901b67d3868f00c2017c0c6819107d60fcc1fd83a30ad61b72001c0cf037a07e43a7870b0e5601b40018146a2bf047429a515d8b163e9a8acc6b922b1456e2c590a8a2b30dcc81e416b82da05ac5a0515780c60184349868b06d53e767ce806ea2ab) (ReplayFast.packedGroup 6 0x3c126e9c089010e0ebc1d24d75824605440c845d58b0e10cc2ea8f349aaf0ebc67282ab2141339601681a32125337e2f48029055e0cbc7868e991bb2136c0d18490999f02240458e98970310e45c04ccd855e0ebc0fd8cb185b2037c04e4c8f8bda08e479a4c85873e1a5a632c3b5047a0b4a088c31d02220cd2629c4db05f91f6e74087da931729144c58adc9883038c021494f849e0a5a497c949129e04744974c338d42398c7544c27855e3e2a06dc47308ea036c257c4af1de5306e6428f6c97f71a847884bbb831a0a540c7498b8236267a06dc0e101b611d24c1c983131626625d2c5ef0cad1e8e6638c15069e34922b6c1cf0f45104e209856d092d2dde1558dd88147011c0514b658482426a5afc0e3041d2d5e2c384330a712d0e832802c967f0a6414d807707292cce26e84d91de12cae0ed8cb0923f015c48f499186360cd248fc05900ba2caa048c3db05c2024243fc87f1d0d245e28b83270346355a48ac58f20dd1536352854d0dc9242e2be81a4807f00fc89848fd9fb6160c475c04f0a7123666f285071bf91dc615f80cb1bb50c0e3b88302919303f40808576917f0dcc76848bd8d1a2642002c4cf00091c960df80d70e4922de1348298916b163c6d88e0121b21b823b9c5870a811d46343854e8cfb40442eb425d8cfa39bc33f409596de2eec0d48bc0806f00dc15f825d012907f60fe87510ee522ce5aa816f182122c65a6816f181122be37590029133009c0974893a20204ba444cf39025d221e26c9024860315740d242bb85760b74180487f9d120c02435c0af018213f20efcfdb0dd6160c0ca85db031a14ec1bc81df020e059a433c4d3210521660ef816480a30144214802c90af020403f8b7690ab0eac2004851894a13f2427c6eb0b06400a420c6b306fe415241ec5e70c6a18020b0c10302c120e60208de0906705940b180af003201e23b2c60d205a1d943c686328b83103485c44c789a2131c2e048298bce2e92410c05900b60d5a40ed029052d1fde39586f50a22447a3f9c48b1de905fe0bf87df81f6058a3e9c1dd02c91e9608d90428e031c046f247879f36181a3b3c6e71cfd1d3635886d28e5f36d4016812106851c8e1d683468e17043433c46f7823214d2337c6910aee15ec20a90b88c971364248437187620dc22f0c5e91749168e247857486e30dc4768454580a241c2274d1551c3d13960309093020600b2226c6a70fed112630a860d1a6d03ae0e7808701d6397a203c0571d250fee04482f301890fae264840908910f1e3288e9686f7190c785435d8c8617a4484425f8bd2195a128c57f0b4507e6661834f1a4107167e88f84837b03440374147876e454a09ec5ef1e1901563528dff1ce100c605e80b90b72241409e803100c2017c0c891450e9e352a018c13d017a02e42dc890500c601840de80310d36387c3fd8db100aa164c73890591b0a33946178bed1f4a0b9c2a28b6501e207240b68145043e097a02ac031037a04f405e80b90b72221402a88391eba235c6138c6280ab0034031806100be36146728c2f16d22fb4260880f16ca133c22680f1039205b43d28dd3028d00c60de813d017a02e42dc806100be00c444288f120a620e47ae88d7072620ec08d8bb3167a02e405680631076085408d83eb06f62f741288bca80632414031806100be01542c986a520a641646c28ce5185e2fb441480310a8a05b40788849031a078c0fc88e11eba23f42e187d50fa61f1c6d8821f1b461d8473884090dee07120fcc5450d4a164c2e187d50fa61edc6d8821f1bca39c420386f71db906f609e806100be22540de818d03c607e41c9892a83f3003446588f3120a017c6d787fd100a1edc3ec85c310723d7439188e2837b23cc48280b9015a018402f884b167a078c10a838f125636bc3fe88050f6e1f6481a88e31eba20e42e1413d8006007c00a813d112a06f409788f3021a2414031806110d60e4c495869f1fc636bc18b8319100e22b43cb837906de310445f41bd827a23cc05e80b90b7204fe1fd8d4a827b007c00a8137017a02e42dc8003027e20e4829813d110a23c40de88a103f20434717908d102507e60de8fa5114106f60318061037904f609f883920a602f405c85b903f20d7447e80bd017216e482c9053015a01846a5813d109230bc0a0816f11561fcc64c413d817a02e42dc8d4b0a1e24143529053021a04f445583191c1a1ddc6d88e010df61b846d185e10c96198c23c8655123d04f682980bd017216e4482818706f204f464c435d83f21a9408680b900c6018400f80151b0a339461785451fd204bc0d2816918a639443978e45101e172c6b941f98d4a414c0318893110e143c6728fe910fa213c48280b9003e069474d835c827f241405e80b90b72018c030801f002a04fc82988ed0d4a07e44498d8519ca30bc2a28fe910fa04bc4278b3306bb085c6ba887e83f33dac001890503f2414c2178cf083f31a9428b857f0aee065c086806300c2007c00a8d8519ca30bc2a28fe903f2236409781691fc6203c18e82e703923b743c383c683f3018c0308851037b0c9c3a6836e827f24147b5800d085e1c2a001c35d000604fc0de80bd0a8602e42dc9053125624140fc806300c236146728c2f1192205c3ec903f10cd0d76001813f03f206f482980bd017602e403188f10d721ad445589151256)) (q (ReplayFast.packedGroup 6 0x30be02f8c2e9ce70ed478848398b0e39ca0bec17d107141562f490848c571ad431543c789b60f1a33bc6bd0ced3c5e2bf8f1690af01f442b48fd8a2a23f2257c0e1095d41462c185409a2f136468b4ab18d3e3b9238cc0cb0e312aae2c091188cef1a6c33b4aa395462ac42c98aaa8447088c14f4ee181ba3bca749c12f0266013c7b5420184020ff2725c1891d252146026812e87df134c42843e987d20fbc36e4b638ca2392a39cc68d0e7124fe49f8b631ae134462c284f1085a12d2394cee10e5125964b281eb03ea27024b2cd1112c9413e3c183528edf05043b74e798b16140a5d6ce791b5d2eae2828bab1759410632090d684d707d42e1422d84d608b2368c6e70da125c63218970a04f179c79a5011885a2c563218b149f73190c5d94f9f84823e5e79a869116ad394e1c98ddc9c7b160c2eb4e1b82322e5a0fec0d503f92d8e5b18d8298eb0ecc1868e3c8e4f19f427e85d68e0f386c6d283a0889f04740d842559622199458b41ff98ea2d3a0a4c581090e109c25d402f80fa015c0649078801f0324017806b0e0e1c9c3cf807d00ae072c26681ff0a8e394c007814904aa113a30dc5e30cca186a7b0c65b0caa3d5617b867e9ea70df41b981329e83179c7cb4ed18aae03ec87e4e5b828216ca600c2b304592d1662e8c0102de2d12715c2971c370be4136437586ea3b4270ac5831f45383e70a83529bd70f2c6bcc3271e65202e28e8f2a82ef016402b81768e2b206437241fd83fa1c52166c5e91e8e3b74405822500920b346f54bdd8dd61b9c1ca4bb3885a181a221cbdd179e2ecc5918bc108862f2a64cc0dd01411a0634086c2985f038c7cf4c2984c638ca606c3af055e337c7154b699e3609243024b65876a092488540cf81fa033a2d9c11702e616cc7064b5f84921b6c8088f61068d2c3632d82d909b6409a4bbcae3161925ce15783af05b1105620a849482070f2c74d810306ee0da24b8d14d1f423c6c7fa90b092df1acc369496d9d52383c65c494b82a60c9c6144931876a36d41a343b187623d4a45fc6d7097920de0f4901c8edf1b140b9873510091d8e34d8b0089e70ed47aa44a9876a08f445f43fb80520074097437186e2046408d89b486e3275408b8a36841727cc08b8a4481d713c46e340cf839e0692020c041019e45141b2820b0082033c075914485e716345794041808203f406781a5039e22ca175caf721aa2c020dfcb050b1e2c4a067c0cf01fa0d945d681a5039e0eac1fe84010dae09bc1b8812f11d604ca020c04101d603f4375812f034a0ec40e78400819f0d9406781bf04171bac1d5827907fd06fe06780eb86ca1dbc0e78b5e819f2d9423c836500c62eb425481bf0a7a033c37583ab1f163d0c20082f301d611cc110897712e225bc4b689311296166c08e8e1a819f06fc2548b650696082c4c182eb07f606e40e78b69185e35e45f68d97193203c4067876285d712fc26d84d308da088441b8b69185e35a46cc8bed1b2203c40e482eb01a6396a1fdc36500c63e2c17983fb0626100c1fe8ef701d6069425e80290921082e0ed84f2837f12a45b2820b037d12a61938f4e841709341b28063175a1bac33c84a90b0a3d042ef81db09b2082c1fd8f8a89530934812888708ea03047a08de3121506fe1268b65032e11e41a584a9204a221c23a8221097e25dc4b88973106e25bc4c190dd17da3ee473a8d9116d230bc0df82eb01a63bf2254c24d08322d940cb8479175a12a429d8475044225c4606896c96cb0c9c5b24bad8d1a1a541b44b65992a0da41b2868d04f6100c1fe81cf034a0eac07e83ff0dd614ec64a8f4f0b620d94031827b04ea0a0413383fd06e2073c6ea81331dee45144c18bed175a2d944964b63927e11845b148b3916631ea81bc319229140b628a8b56a02310a421c853722153fa621587729e4b1a2c7924fe38a1e43827d2c48f0ca93e6e673834f18613e6620c84e88f4b0c643d287fd1b5d3e460f085b89eff0abc32d4f478916196a788c247025a0d1a6f5c09b016203846f582b486cf1a4c34583669e0b09044144e8781fa0692048c1ad01213926118867f09b6196a391c3210e450ae610d82b8828b05147248e8693473a9c6eb85008eb3086401989a304661d6438740119c9e1e7c07a80111f213b762f486049d4f13f42c285009cd3125c24985810aed2d8681782b48c47188c89449fba05e08a41d440e981d23a9a3b7c27907f90b763b7823285730b7415c49a788223e624d1c0d300dd219e307825888271364209475f8c2a133c734875f0896004407a4621894a219a0fec3db037e07f230fc6210c3d24fe49f8b6108b635da49fc45308ae2d9a111c223054124ee1d78edc925b24b449d89a70236268a49dc117023227ea496c93f125a047449d4efd81e2396a77ac047026d3bbe0278136829b05340854edd9bb207641d04e9783ea200270dc5091c361582749c0e7229d3a267bf854888bf117c6c14e818a2a3e5a73fc243105139be14284748997022c0448087074a0ea436d86950af5025626580949cc7161c21991409cbf10bc76a4e518b063d1a722c08501121b6416c4e358756448a313c68f0d26189a63acc7502de302a718c6b3217938be19391229bff022404383271bb121de04480870c5e21dc48486931bb137f62be857a9beb022c044865a9bc31b5c73f4ddb8766) (ReplayFast.packedGroup 6 0x18c0308c05184a183c618423f86323aca10bcd6f19a608563078d6483ff1a7400680bd015a017c462864308e611d420c842f085a237427f86c30ffa1edc2a48de511ee23b42d28fa683ef036c42141cb80c6017c82e8b4681b700041be800d118a036c0e58001051623740f3c05f1fd5072e000806300c2017c00f801503960e1c321829b054e2c5421785f08397000405c80ad030e084c72880db11b904fe216905481b700041c388a701b604fc35081cb0c5e1b043fe87791c1a22320e5c529002a007c09b805f00c2063423a84730fd210642a9870111d9062e031805f04820a6a09fc863023a223206dc92107260002001c12b0005003e121829c80030b9442180db163e018c030800120a604fc000800f00be018458f819322aa078c08688b90316228462588f28317160c72f400f963e455409585831cbe2212000c13f0316000446b8bb1001d04fe09f805f00c22c7c0c981e31172062c000806303ce220c4718c11113e0d941db83ad13a618bc0e541e7827e018458f915500c604ac44a8c1120a621f209fc05f00c22c7c0c98331047e04fc02f87e9085e11ba0c5c06100be064c10b81ff0002238458f892b1822428c455400183fe000449040db842e3972000c2e510860004482852922aa04340c58b97001f45548b3805f00c2064c00780db0aa6079a06dc0db03cf23fc47940db876e16940678730801f078c1728b1f1172018c030805f03ce302c68e8cbd169e07dc31780db08ea2e4c3f4800f1a4507de4e98bfb1159079e05d80b907ad072e02f8dc108e9062e02f80610326078c45c806306ca2ec41db8f1311d900068b482e50002062c0f18e5d00c2018c1b283b722ae1ce4417911b10763434425418b8b7a02e4056818b042a31ea0c5c06100c600041b283b70b7a45a445c81cb031640f434c81e71f55062e7898884800316f4000818b039645748b681e785ca22e4031806100be085c5fc8c7718ba2cd483a8cc0839701842a991550b1604347f0418b8002062c2de88b905ca02e4056806300c2017c40d821510622fe463b8c5d166a1a846d5834f1f56201c26681cb0f2e304c1f14001831622e48b482e503c607dc0f38e5d105e20c46d587fd0ff61edc6d88781000204347a1400185ca20c458f8451117202ec05c805f0a5e1a1c42583d70fe232e42cb83bd1bce2d3c17480011a39062e8b482e500c2017c6d785070ffa1edc297810d11ce078c0c58f43105d239e6d787fd0f6e379420c88050fb22c7c02f88e70b9145a6172916b22d145b68ae8faaa2d704348aa8842a2d30cc4294801f002a459c09a8bd4a2cf018411f50a380c60184829c739085e3dda608c8b9017602e41a583bd07ae34820fcc1f918210b96030805f05ca22ca823c06300c21ce42ad42e582d20b925a2c06100be451258fcb45163d397603090a2968b02e4056820d00c2018c72e8365076e078c45c81ff19e200345d88b449cbb078c0ff8cf1001a22e444d800d19de232a5a2cf1311852c7e030805f032622cc852474f80c2017c0c58b1f214907fe82381fe8e53003472e41ffa186191445c80bb017202b4031806100be0f5c6ee874d120a414c03687290e9e08540fa8b4503fe0d3c5fc47298e9a02e4056805f0e512ec60318bb09f53018c7d45165885e41526b4cd691831458e15983a6a2bb1a7c35088a0a2ab017c030819083e707cc66080d102f1176621985870bb13dce31f842f0d9a1b5c7b950418d624102840d081182d454e8a981ab03522efa8a9cb6f034e2e1a5b8c08716e1453e1d782da88bf115422f4d7b9af6361c2298d9281af036406b4b7d80fa020c5be40d781ae31b28a6c3af074144e635c85570c261a545a140cd819a035c5c451319b5214fa5a1caed168535a66b485471abd44a630d853c881700a4205511f8a4a148c016500ba01627ba67bc081010633da88cc5df03aa175a65bccb71ec1442e7bf84db1e190d261da834882db05b40174d3589b634d23d4c1a30a4a042a064c0890f510016064800494a7294c539844514d1441605780c10a0143ce2c7858d155143861d583a09b6736ac6d98cb8941f16bc09c49ff8a3a15524fcca0f127a27fc4fc8e5b134943761b88937023a25323d0d08f1ed912e6662913884ab095458d43eb88fe1e841f5425f855e097a0f2c4b903ca12d286cc51b025d383e70783de9fa33f447e741838306084286bc1e9132942fe0ab837d1e9d42f61f28cc10f22410e3419042a173403c56d50b18bce1812846c9c31462045c4b345ab8b56441216ac08505a9274e1ef89d31ced421632e8a34a10707a44f947af91fa3f6c09780fb0f5d008e011812ea0f302646e3423f802a007c02f823e9fbb1d8c7164cb78cea3bc211fc137032108d611a823f0059086e10d8219196d3bbe6f18eee9f7b14547ee4f298a2a3dda3d7c6b91f7919f633e87ae9e33078c7944bfd87be1e443c987790ffe3c62105c20b133d2f0e5e1816b17f9416e349832b217d2a461bf8eb693cb17a44c9c6411211000e001905a92cb259454889e503d2264a832c99512ce07c449b483f961220fc4f942fb9b4a09b417d825ea0b31a3c2ab43379fa20cda788c50f0b36152a774c5931fa52c0e5718b028c37048c094802c89931a8c30d41038656040a15dc6a51dd1032e06582ba83bf08240ef447f899211fa4b7c38112dd))) (q (q (ReplayFast.packedGroup 6 0x21dc31786070c0210e430448dd96aa2f540b88c7a91af10cc7b88b5691a3109c2ff454b8c0e109c17244778b2640fa223c0b30182084a01fcff1007e11da203c1e919810f060f48daf100e1e5c1ef83c1077e201439a87fb0f7e1ff43bc869d022e4524088817903e635cc4c8868700663e7420384470b3e152a2a6c5930a0e15347c08f83021a04ec72648cb8afa1b720bdc17b06c9232605790ca918b145c34b48c383161a2245ccf59102522ce20c8de491630f4c1ea80c4854f229c15341df825a077a456c587115614ec29c84250c3522ae2c385190316186c21a8540914f23ac29d43d18d36163c6f4430b864e0f2c64f8e9a83bf0494016401586ee21dc317820900ee064c0a9801503be382a00ac3d106160052451c18b1143186c33c48558796215244fc32b226d0dbe0b0836e91370f2c1bb8e8a866f141c08e83370a5d22561f1882c911b164c26045a18a3e168200ac20900292226551858f0b362a9202ac14100a922162c18dd691071bac7f348818ce619d4062487d992a0dba2d9c1e90b651c2e282870a8f8b1f142b3486383d6396a425c18b0a7521264648e92894302c476c4307860e0c3c062449f8162370a106c0b30182083224dc49f0942127424d8b94894334a42508b98893f2e6c69d849f1a55210e4588c7090770a7414c804501ca01e22e9c3130ba5037e06f80a08003000489840c98002032241ac00116e120c60009138905f000488f482d80022d0a415c0012251206e0009080846b000411a461b8002186a25cc00109711e8600087a08fd3000482d479980022d923a7c00116bd1ce600089308e6300045b445a180021682397c0011cc11ca600089a68a8b00042a247018002355a344c001222118a60008ce48c13000478d45f18002305a2e9c0011d3d014600080508b470004850431180020c422cbc0010e5d13d6000897089d700048384443800243221e7c001079d0fde0008db487e7000427a43e3800233121d8c00109d50e16000908e86a3000484942e580023072153c0011a1d09760008ff48477000477b41ff80023a820fbc0011d45079e000823a818b000406241df800236e2016c0010059062e0008da8828b05841b4413786420e1c7bc41358b1a2eb206dc2af1f5e3dfa05ec3871ba102e605c839d0fe502e62458f470cb217bc34440639e561a4403140ad821a1c8a031c58109163d1c1ce857880c3000488f85a30059017e504893d13f207a44d2403180023ad200fc00121cd00561c683fc801f00040428ef5005a36a4006c4250f09000e06881448003430c00187990001000e0018843000200341c1806100be22cc001801f002a00340008383168a04c405c80ad03be083a006c00d0cbe198448c88d10bd242ac861400d802a007c001812f001a0004186800f105900161748004801f0004030805f228a0fdc59e4003817a000c007800d00020a1c031813511ba04ac0184063801a003c14380bd0006248431780630ffa1edc00080db021a04d61d8803081b73e1447640bd854e036a031ce770d7e1a7c47940038002018402f80030412427a001c001071a2414490800f0c5e018400180631cba154c0f18e7880c7456434d86a11159000e0019166801f003c000801f002a0e348aa813703ce430a007c00100c6017c1c2800e812b1bac1048400801b0974006800100c6017c1c6829e801b0974031805f053e09740ff81f7001a0254056805f08e602f421684fe812b017c05c80ad00c2007c00a84f103ce04d40c5809f05ca174c59e882b12160252172d005002a007c09a80010dd6018c030805f0dba0fcc1f3844283ff0974031805f03fe0a7a153c38d000109760068001017a02b432185011d4e22ba0fbc05f00020e0c031825c83bf1bac2c18f38801b003402f81cb8c8611d20a3ccc30c2a353a006c14703960a9c6788fdb00be00040ef858305ca00040318061001a429458e88c303ee226c1e58d0883ef1a7c0fb42e5a1d60002153c1470396160c00086eb003e00542ef82091111072e0e581ff83fe33c20e5c14703960a9c00190490e9d0a9e0e580011e8a00c20e5ccf1054e0034086806300be0a7c14b862f045e072c44d8dab0ffa1de466a824316390a9e0a3800d006202e4056806100be04ac10788b31069051e67881ff028e018c02f909704bb090c14b42158d2a41620ffc001001a0e341bb8383214a226c44086a103ef40dc474414780c2017c0c881468397000403180611a12411c1db915b1195051e031806100be451441a829f052e17f449f400380060d4206dc00100c2017c1048192817715fc7ab406d9bda1a3433c40218aba1242005c08300fe2fd2000c00d03960004462863d122100060fb80630c52036c45c80bd017602e4030825d1dc61adc35a83d70002212449588ab11e20ef40a08c188003036c0008ee30176018c31480bd04ba1adc1ca86b50d1a249c05d80b907ae018c31486631172017c01084c11b66051c2c5806d114211d4482859b09e2228c005857d16c615d20fbc1cb1221051e03186290cc6003445c8db318fa051c44d41cb83fe072c1bf80008397072c17281ff0176182405e867f00023ea41c480bb01720f5c30480bd0cfe22e4493888d114e1a8c18c83bd1c1e183410a41cb85ca02ec30480bd0cfe07dc153816f039507fe0ff892085cb07fc3948920854f) (ReplayFast.packedGroup 6 0xb4a0cec3af005200642d18351055206740624247848e049c3914159865e14840ac819d02151b7e34e88f68c631a5419290fc83c307840ee8552807f1c5c01f43e790ee18bc36f83e7154a1a8458e8ae7121216d434985eb083213cc08681df17b62a821f3c3e70dbe005443b862f0c6229e45768ae7121216d434985eb083213cc6d5810d03be1ff48438ad891ef1a7c3508a6a8dbf0f9c31788f71686090436f8606968724841f3863111ee18bc57682410c0e10cc2a648f787ce18bc58e8b4311ee2a841208607083227245528319163d2d160a8861285af0b5c1694b43963a0f9c00a862f0c62290453c8ad904820c64303841913da2c7e08e8eea963b2484576c63107ce13fa552c01514ad079e28d81e6947319844a2476d8bce44ca270cdab100e1e5c40287d90d4238440f883b9077633042e484e709c21db250fd029053528268878b5308ba34c24fcc61b1e7505360ce814c87cf3c141f346178d861ff43db87790bce17fc30b8419045e1e221f3c3e7045e00546d38df320ce29f24ecc5491479269e3bb87811bcd25c61de8db3101e19b46d588070f2e36cc2688cef21ca07043d349318d420c647f2490581660c52446c02d0c122bb236fc433111a15368098b0e863f148447540158c5e005418f842f0f0e15342178ec30dbd0c7e2a680150c5e0c7c73d88f6863f090c7cb831e91ef28cc3188a408f0f090c482454d8c5e15342f489091d860054219842f0f0e18c4479ca110fd3198454e47878c5e15342f4890910ee3b0c00a912f1f4223dc21990168a9b153400a87e9085e2c5431790fb14422ecc2ec822f1f81153600a854d08661e1c446c631111915363f480150a9a18c455c8aa7157e199447947e9802a1fa42178eb911c72c5451047e98f0e18c43f48ab8911b25c455c47e9802a40b44b847879262005458788e30a9b15344988b130d3618bc4f681170f0d15364988331002a21dc31787e90a9a10bc41589a1133a266c4c48665111a26544d2cf770c0e1464488c51b123120ae21790de8a9b0cc449887e90a9a24c4118801510ee0df4415863115722a9c55f8665122210e4214888d1a722acc3078cc904c6228a488c82b0c622afc55c8665154e0054479c877120a091411b818b111a3ddc559482b92620054587882b11c710cc809482b9262241412084fe8fd3005435c85150fd210bc7a6882b11c6155a3f4c0151f7e15364cd863112e9005631787e91d863c2c12185e9121200544fe8931148218c42a68a328fd31fa41b988db848637423f4c015126229043188a3314861b7c21690848dbf290c58a83c08a9b10b4260c66114690f0632f89fc85cb048430440158c5e005476185e9121224c41728ad9142a18c4550842d0cc22b02172c0150c5e17a44848ec305ca130431883c10c5e3b0c2f489090a9a10b41338f991d8515363178ec3083213a455344c1802a24c43178ec308322c4c17284e915d50f0655f8a25085a19845684267942e1984561401584ce24c4118801506620b9456c8adf11b6237c56d8c2115a618c463e84c1076e162c2a68a89078227522a6c16906ee04cc1b886de84cf3bb400ac93105ca18bc133801515b218c455089a52171005600a8af3174e27d200ac9110a9a18bc4d2863121f621dc51084f50482242439488f306fa01dc00a814f05fe44ac0c983b703c61fa46608a96934b404421684f108e201dc254454d8c622a9c2a68ab892e3197454e454d8c5e197c2a68a1092232bac31784ff0a9b09047cc860684cf24c4172826715ae2b7c56d8c211221099e498862f0a9a25c4133863109520904394454d96262c643188abf20fe19748088ad084cf0df4172893121f621dc3178971134a01dc1338a2109ea053c2a68909076e44aa2a6c7e915de153458347e98cca31f21b5c82f0ae9099e03b837d21f621dc3178bb3085a3e843f484f5045e17fc0a786910d1644ec1b5826708e20ec40ec8fc1021526963188ab3154e2ae4332888c92e30b9487d862f161e2bac582859309fe19741208acb0c0e2ecc20c8ab71b9a116446c49318c5e39ea495c269207124464468ad290632ecc85c4729933a25d432e8bb312f90b9639482e51b4e1ca441882e5048218ae8568eed0953267432f894485cb18bc1728bb30e5218ac2548a208c5718bc1728bb30e5218ac473c8e7146918ae172862f17661ca441890b918c6046c4be865d13390b9639488310c5621dc31789110d2217ac475860912320b9418f862f0c0e08c4027892b12ea2a845198abf1572046c6118bf0925718c4520892795b23a144f649118c5e242449387298d7221dc3178f0b1d8623c47d083270e5120c60ab88771222091411b8830924f18ac27f863112432ae432f8a109223055c31786130c0118ae31785e704d218ac88489109233091411b802c922321dc31788291f42091401649058c5e181a47fc5eb0bda077a27fcb0f0cbe287a1f6c0b1018613fa1f3c5e71fb10d861f383ec86b30d641b0819091ef179c21c88c28f33077c3cc48f380ee0df415048f18bd244223d4c5490a6a379408687a914723a144ec415382a60f541b248ed9c6e14b218fc62f1f4221dc1b9831f048616d430083450bd6077c8a548eb8d7244fa474c1f12219239e32e8a4291c703ec097804d11c10b5e74182d6905718bc89788770bfe1a442f6882a91c3)) (q (ReplayFast.packedGroup 6 0xd1c0868f848b6b22cc2da4325820e017c3218324820f1bdc28381070bca18f43508617129917960ce899b129a0c640dd41078d7a0e54326819d0d5a05040ce85e5020e30522f2d0e90bca05943e981d10526263237bc64d00be26046d587fb0f02050451b8f3d15bd193652886bd033a193473f83950ded1936545805f1496067435f864d0ff61efc40187cf0df625744b189590a0e0d362f181bb088a18741a686f88df7017c525819d0d7e1fec3fe864d0f7e1edc0a08a89016e1be437d89be82eb05d429846fb888a2a0a33dcc3102ca05fc41981d117de2dac0b88c9a8cd3179441990e88c9b294437d864d0c86090c5d987868c9b067402f86bd072a190c0838c150c9a2a1c4af8931145d19360a08966820f058c0b28f8f0fa6216408280270052041c05f80c116c239a433d864c8bcb43a40b287df03a2237202fc05f033a190c21784730c0e0a246a644078bc619a442943e783160aac81941f384861c8a087c2d305b6369440e405f80be294437d86df033a1afc0f9887b0d7a0e5402f89bd0ffa043c32e8779145629e42f18a010b0e10cc6e587f5062e0c6c4ab86df033a1afc4038797100a1cd43fe87790e8607a441b811707ca0edc19c817905fe00dc1178065035e0a5c0cb89fa821f1af41ca86df033a1afc402873510061f3c3fe8779148629dc4aa8a4f14da295408b914903d2111419c840702f21a1430e822f05fe01944a7405f83e621ec37d86df033a1afc3fe8779021e0f9c32e805f0bca197c4fb45e59be62e44314822f021a17544ad405f90f6043c35e839500be084463d81f121ad017e37d86df033a1afc3fe877903e621ec1f385e50cbe017a2f2c583021e07cc43d86fb0dbe067435f87fd0ef20f9c0ce86bf0cba179427f85e3129a2c7449945e58d7e1fec3df87fd0ef23f7c0f485e50866290451d844502821dbc086854f0a0a16622f2c7fd0ef23f7c51a43e7948617946f98b91045e04342ea86610f31043e43d86bd072a043c1088c7b0cce4192087c5830df61b7c0ce86bf0ff621ec1f3810f0bc624d421989b512671ff43bc87fb1b963b7a087c9131366276c4998df3021e2e4249ac1f314410f9e1f389c691ff3cd473188fe90f707cc121887b14423cd447fc8ff0ba90f9e3df8781138224d44f589dd088a0f9c1de89f083e71af41208341072a07cc1088f9718f6259483290850cce07a432e86291491199e4e181f513cd07ce1a086fb0dbe067435f88050e6a1fec3df89a912e226e42f18a5714a228ac4de8a6f12ae22a42228ee5106e07a48a48117164e199c74a866902e607cc3c5902293731af41ca82411452254c4dc8a4d022e07a432e914902f242f452d831700ca0bfc1d78c8f0e0e0a5a4b8c583033a1afc3fd87810ffa1de44e7831910422c340dd89711fbe19746e58b1d886625f24b8c2b7138621944b889f4961b266c31489ec939f0adc4478a31111625c452349a9948625ee53e899d0c5227ba3ccc97b0c52273a1a0c241076a1f8c4d48ae7085210e43cc83f706820a441558c6495cf0ed47fc87310c0a1a4c73949a98fc644bc573860708721e62238c64308e10976321825c829b0cbc0a649438d4a3c42468c6371c85036e1d780da90ff18fc79248398bd62342418c07f16f91fde28c883881f303e43fb482585be1dc23b6cb0d0cad18a635090368997132c314475d81a221fa272d09109c91d3e3f1874e8e631f8c39847019ba61c022d1d0910b451d4631c876c821f00e43c083191042043a37dce7f0d7a0e540ce86f78c723532356c63d1a9917964a189a8880f290c5c88a4f12aa101c4dd4597812e2092288c3bd106d0f9e0a087510d59007e1c383f7003d0d5e120830d0541043e087878102821ab41ab821905ce09643ae86f30bca144437d4345861a288200fc597004e007a0cec62f10ee0f9c37b83450339208e36c82d28f0f1974542472982563f6a238c4f108e10d16121825d070e0d1409084f48c0719946d94325848620c2191c823148509763498323064a097430146f7833a0f9c317824317661ca437b900a8e53005457646f787ce067412187870dee1ca23c3c42f0f0d1bde31783e7176636ac3fe87b7163a42e420c86f68e530f9c0ce862f048611443944b4382821be259fc6c319821ff417f87431d7a0b6a502c6eb1cf911c62168f1e833b0f9c0ce8a05167e10bc3178587097a11c480886fc967f0f9c502842f163b238c1f34a0587ce18bc5028b1d1b4e2eca58eca0511cd06ce0cb81b2940b0f9c58e901114092c7600a8aed172242e408e900a95db297c32e8a7c954b141c4ef4a05802a2a920ceca050c5e235c1f38a050c5e2ecc0ce80151b4e2a96535904b15b529ae535865f135529ae856865f023a2e445034a05833a288247bc11d1f091c5e2778a64841308245024589935628345128f7b143506761f3819d162a12bc48144f7a1da14b2277ce85137906760ce901107cd06760ce83e706a310bc58a419d833a0ebc78283e7002a1af43178241121232ac1a884d51b7e3ed20cec3e70b1213bc27b862f12121a4c58a8f05095e2b9c43b825d0832090400a83af033a0b641548ecd0e2d1ea6561865d15dd1c5e84e86c30ffa1edc3d490b88b1318bc1f38b151e0a108c218824115ce1af400a88770dda0fb41368b3f1f6a03041eb87010b123c521a8cb3f1b4a) (ReplayFast.packedGroup 6 0x1b0440387970ff61e046d887fd0ef2237c56f8a37077a43944e98cb91e7a19b408882598cd60e620f3c10700be04d40f383af003f1f8c123812702421cc4213801e848f09241a382470d2642ba123c2490fc60d1c39c86931719079e01d8135033a40b41a04135944200ec02f81e70d4206741d786c10ffa1edc09a87290fc609241aa865d21722b1c19082470e460b9461e41358d42067436087fd0ef200ec0f381350d42067436087fd0ef209647ed41358cba04d484243559ba22ca42d285530fde1c8a12cc10d1c1a42120f3c7871b56201c3cb865d1592274470883bd15a104ae09581b388661dca01dc05f007602f612180bc8287109c21b802c826b42e467489d0822710bc746853c807704d41e0803b036604d402f81431e0a067451b8471022504d60d9803b0286079c0ce805f186608bc09a834d215a20a47428258869b10b427880eb0dfa11ba09ac1351d0a11c478282598d421b043fd87bf10061f3c4ef89c9069a27b209acf0504b1044e35086c10ff61efc40187cf147628cc1a68a408077050c0f3819d03660d541e08499056e1a8436088050fb21ff43db8743111626d451f8a3b146e223c0f8903f1f0a379480e8cc10b9204d426285950076044c1dc80d901521c4c39e819b1dfd0d560d9814303ce067453586a10d821ff43fd8743021e0adc3508781063220847829011124e178c76f83551d0a2a921aac9d515ae138455041b38286421432e90b91d0a27420a1c05f02860d2484241438d42067436087fd0ef230cc706822f021a17540a184f30bc620a42a641438d42079c0ce86c10ffa1de4706810d186608bc2ea819d18661a8436087fd0ef2383401c87fb0f020c6441088070f2e20143ec87430cbe19743d489d11592050c81f8c031c2207c42c585910b1a0ee42e48ac701b2094438981b282870eec0a1835489e738343858e2887cf398c64788ac8693398c2198b57212a22aa191c3af0645079e0838a8b07ce1a840ce86bf0ffa017c0f387b715123e14086834883cf017c09581e6864b10cc05d41e789e6197c1928871086623fc3fb81e70b3113ce3a787e304922b9c279912508720fda1a4c38706910f9e0ce834114621a8435f87fd0ef23834754810d045e17543c3434194621a8436087fd0ef2270c6748a8886470cb415583a712763a1a12ec5172226094212dc18b0d2a0f9c155824f19b2453211ec427155507ce2f38e80821f241c7808864815b07a4333405f80be29f402f906700be0ebc056823d14a219744ab89bd21f2297c0f488ff167e046453240ad833a017c05683af056e1af41ca82411e0a097408782ff1a9a3284149827b16aa330c019821904661d4c727825b0b961a7437f40ad94a2017e02f80ad033a26744f78511163102b654b805f8d4206740f98e7f0d7e1fec4038db10f2e017c056865f064641fa056c10700bf017c0f98e7f033a1a8435f87fd0f6e0d042da84ff0486181405682588b6b0d0402f819d0d4207cc35f87fd0f6e090c54480ad0c0a13fe34886930d163b4427940ad883214d408680ad09e50d061a081f2864b197c50541f380be0c940ce86a10d7e1ff43bc81f3033a1a8435f87fd0ef2197c32e84ff13f90c96192819d0d421afc3fe877904820ebc2f286a10c0638344da85b51299180e86e8371130117960ce86a10d7e0c9402f8f050ff636c43fe877902ea197427fce0d021a3a444e8811712f90c960ce86a10d7e1ff43bc8a31211a3832191c7f11b66180c67790e50cd619b40e08913121e1e9a12ccadf0c062b620f9c65f215a12a486d89fc82eb0c8c65c8a4682cb08c46a741078cbe2832056c68f0c61017e02f80ad020e298c4aa8a6d1c3626ea083c0ad15de05940838e7f015a017c856899d0a0e067436f86bf100a1cd43fd87bf0ffa1edc0a086f904b22ae40ba810d03e5096631e8a2082cb02b4577805f015a041c73f819d0dbe1afc1218adb0ffa1edc192899d0a0e0adc0ce86bf0ff61efc19881410df219a433d8291052a09fc6328165165a2ffc6048c0501a200cc16f821f0ff21d4c3aa8e4f0e120964222806e864b22cc58a4107815a290c02f810714c63bb44aa4107833a02b436287fd0ef2290c02f897f1c1902b60ce83251cfe1b7c35f87fd0f6e02b4083805f14ae299453784ff12a602dc4de44ff8bc63a945584325815a017c5378a65137a185c5d389488607369414b40ad820e0c0c1928e7f015a13fc490434d8a0e1a841a644ff9b561fec3df865f09fe12a450b8445168502b619283030c9a36ac1da82430ffa1edc35080ad0bca2622056c0ad1f090c96181805f0d7a0e5409990dd17a90c0e02f8107033a0c945698981028219a433d828b052a0a4413f90ad06620adc632830302cb058c0b28f8f0fa6041401380bf16c10c0e5ff8c09180a2cb416f87f901a21d5c181432580be041c35e8395130219a45694107864a041c80c863d8c86090c5d946179c3626f2192c6bd072a067412ec6431a99041e083825d0cba197c4bc901112810976083805f064a2b4c3218243176628846d587fd0f6e1f8c58a825d0832434427945e593be04642dac1e9167d0c960838dab0ffa1de419290db14750c96083805f15a5041e6d587fd0f6e017c08383251302190c2da4325820e39fc1928e1b13da041c1d683250a0e041c6d587fd0f6e06740dd83170486))))) (q (q (q (ReplayFast.packedGroup 6 0x43bc3fe87b708321aec412869690f71b143aac7fd0f6e1d52439cad915a6111455048258a0a1d5629687f88cf327448af8a3486831fe433083408123049400f8f0b1dba17a466786bd1e6a10a421c8ff10cd61aec33c882510e632845ce810d1eba16440598717088e1d546908c7b01223402412c39504fe20946008f5d005a16440a88447177519e600f85e91e6a3b7421c866b0d1a19e40868873900243bc3fe8779213a04944398a5f1c1a28d2439c3250cc23fb44fe466b8d2e231433585910566030c1cc4825872a09fc600861a81eb086441280f4906f11e441b48719356286c50688e91421210e4fe89ab1086281a429c3250cc227f44d588439fbe251241bc6631e5d20ce43e902e903b2afc5858fd315a1205637588ca900318bc785819c88ff15f42bb440992760692009c409002611fa3fccac10cc228523fac4f91a850c96503866114bd00ee192803a8fdf18bc761819c8fc71c9c51147d38cc225f23d5cac9158e368c56141c3838618123d3c4370c091e6617f8e468f0f10bc45242ad855a1ab23a7c1e9011e2e220b1c16316791c9e3308ace848733340238972824b090c09247239ab6011c3ad809b096a02cc6564411947225f20e1c41103851bee39380c10cf9138627083a28cdb0e0c04480311f4a00b2092c1251ba114d626e8f6086e71d6c25a412586e604921d6c1e903610e26336838903ea27a21c4c9690cda27121c3c0bf056a0762092ce7f11b60e241a18125003e2a6458d8a7f077a0e1c4cf8255197220643cb908307bd0c8600f914683c32aec54f847b155d04c680f848b1ec1049637d85e904860d0c46d8389070e0eb419087230f0e04c44cf8a9914fe2c6c4f9804f021a10640f48ff310021e4433187b71e5e13ac092853515b904c6121872306860eb42f483210f0e3c2c3178ccf0df61d3c46d8387213a1b043fe87b7026207844d0804f13ea1e6441b41e18686236c1c386fb04860eb42f483210f0e0e243a78723009e0c841d68f0b0c5e333c3d38723009e0c841d68ccf0bd2198c79784eb081a03f488083a303c21aea098c04f199e04c40868419024a14d454447a79b6e1e661db83a301fa04c6016842902611e1e60082b304c20f5a3c2c04f008e03aa3b9cf0707ad1dbe076875487af0e841eb81d9874207641d34669857e288a18ac0ed05de42ec18a41718cd224e20b5c17102d62c923abc04500f11d5617683148e9f090c2f04739888e3132398cdbd09751ca62d285508e2f030c69e471395be308456d470b8c1a182c66546fb84863b7237cc0b1016619fa37bc28d17ed081e35386e3209e20520c9c073040e064a22fcd7b08be35dc22c8d708d5b32c416943038b8e0c0a33dc8cf10e519b60f581e9152919ae3488df5031519a64cb81f112d119362c28fa28c7b030c48240e581ca0b6a0f0c1e10f4118c68448229053d185e12a8d528b6b16c42da417b82f60ff2307cdf5105917d613a8d4c8bcb09546cc45db80ea0a7a2e5d0a70aed16d66a585a195c625dc581858d15e902ae2448e98810b021404580aa8333342c6048cbb108606620b8cbc302e205bc5da45958bea16840164591a04a3d8229ec5ef1d011446309860482d705ac59744ff9ad63e6c88e44f39d360f2c270c16106c913162d884c513063642262c4c513290fde3c28e63031505d60ba8ab883cf0fdc0f344c589c625f2238c58709750eee76e84eb1d310ee669987ab16a90e6672486568707195c32c808b00610d5664d8b6b02de30c2175c2eb168d0d1e67e8cfb08ae2d2a1a1c24307063742098c029003a04c21a0cde5142d0bce49e866112d50bae66b845719b90b1e16390b685cb222455190f31569096e71583fe84b313542ed4137941204da123c43309f104de5ac8d4708b634da09ac135026d079e0ef834282430484696417598462afa0b2c4e3159d04de5728b0b0b360baa09ad0d505e60baa095cd391992183c6aa412784aa0592090cb5508ae34ca089c643085e2692070c60907c6400201dc03b0ba902f687185dc8077398c2198587224a356c0248001191e026c05980e1092e37c200fc01f007629f202fce630baa3cd409181290c1100ee00f819d00be00ec05e906702560ed4123810d0242049c39884190d8a1ff43db853514c902f600f8a2b003e1c5c00f906700be0f9c01dd019003f017c05e803b003e1a840ce8a430632044c61986c11c5a08bc3fe810d0baa1de48568ce913dd044e510803b80be04dc01d801f0d42017c0ce8a4306320f9c71689ef023a2b6a01dc05f026e1a840ce86c10ffa1de400f8a43022600ec350819d0d821ff43bc801f1486383408685830cf2150421c819d186608bc35086c106321fec3c0891d04b500ee0ce801f14861a8436087fd0ef200ec089c17519d242e201dc01f007606745218c33045e1a8436087fd0ef238340868113026905d600f89ee826b2b344f78b070d42067436088050fb207c48868ab8822317542198c8f0496000201dca97003f017c01d81e7003e04d48168169017a067485686a10d821ff43bc811119d20f02088c54304b226d200fc13500be0ebc00f819d00be05a401d81e7026a40b435086c10ff636c4088854304b23c140ba42598d421b0440387970ff61e046d887fd0ef23834674811510ca27d41de90e513a632e479e866d04b104462a189d50d42) (q (ReplayFast.packedGroup 6 0x2a143308a0c868b098c60042bd958a2ba45468aa911d22782025c12510020af476e869500950af685c88e70122402a025c04b144106061be8d4c80973b7420c8801009600cc1938edd0bd2106440086b90d2e141443d404b8cee1afc3fe87b70dfd00fe0c08787057a06040258033024a20041a283770c860a8401f85c721350db635c84e0857b00cc1bc81810096190c03b8357144100fe3218377053200fc11482bc86c71454475843908520382074c37901d10d6637583770796376a101c45b0eb10606101830d03010d0619383ab07963e2c11484e0857b04cc67c8cb3175e2fbc15e892c860b37f42e08576840700cc10183050c7222da116c32904590a5e28a8f3b114e23ac09742038406012c1ec803303020adc1d982db0b8e0ddc27c823107963a6c1fe8ee101ba073c1078169127e05d468d8d6d16da32d4170875c81d303a414b430586ee00ca14dc3ab2055080e14d804b0066181c30286930d1617b410142f382ae184a101c6eb07560f2c0818203102a20cc13f83fe85371bac019829b0301080e19383ab115e3a6c1c3890a8303012c51040e986f20ff40c08d088097178407480330bd2012c76e842908723c2c2c88203018609ec1cc83ab07960acc2728d08840700cc2f4804b1dba10a4667843907c6400433b880104061afc40287d901d216440598377085e3bcc5e8830508f23cbc33182f3026a2072182c6770d7e1ff43e38305115a1eaa182c6770d7e1fec6d8830503c60ff41db81350dc90c1633b86bf0ffa1f1c09a87ab0a06198450d42f3826a1432074c03300963b74214843905b9012e76e837b1052080c7858033024a200477782f300960a4c13d830d0bd20bb41bb8ccf064e0eac1e58e9b05e2138468481970cee065407486bf03c612343fd8f2f1b62198c18289e713ea0aec4ef43058d7e1ff43a181b183621fe408e80d285e720a41bd8edd1bc617a42c880c105e5012e76e837b1bc642cc414830500962f42182cedd06f6378c859803306ee3c2c1828281008a13ac1e58d090e3a0ff2182c37b00663b742f48829060a049477783770832200414b83411d3605848a28410868306441ac83630d2e19dc28287550d7d0c1619382f085e7069474d42dd87560f2c7c582b30995080e427820285370ddc1d982db1dc21012101cedd00660dec1bb8de30dd622bc74d88550406242a130d07d160d080609280d282cf197458c416393b228da069c4c113f9024608e8fd5103e1afa019c09107b204940b182b717a231d4782830d0b8e369414b829b071a190c0b38133040213e43018b2317d22f2c5e78bc901a600cc10c82df05ba0c12100c1670122058c5e885c7061a3c1463a8da5052e0e341d981251002205430190f90d7e1ff43bc87b7038e383419a8c5114c9071e51b8fcf1479059e048816317a2171c1868f0518ea369414d8643052e04944008885038e0e340b3838d21f225ec80c865d063227448a4897c838f02440b182af18e9059e4da8a35147e28cc4a686c509c607ac1b641639442049476e81631e1618e420c880121de1ff43db87f9115622920b1c1631e1618e40b381c70bd2024476e84390852333c092880121de1ff43fd87791b6215fc1d58385180227e401684cb10a639641db8f3715a1071e2f48da505f609841cc41c389ba3cba0b3c1631dba10a421c85e91e1618e42c880c30732333c0488167071a369428a832505660e1430d802d02a2042c1ce81f882cf3c2c31c880121de1ff43bc812510861f4c4298325146a18a44e841639dba0dec7858639199e024409286bd0d761b7c0b1866b21663bbc6f18167071a162414980451dae20bc1dd839b073e080420185ca82cf20040928edd08323c2c31c86bd0d7619ac1a090ee82c71af436f8f0b0c721aec2f48edd06f6106404881251002164406180c1073236943948eef1bc6070c0b390ef07361ff43db8163071a07e427b8a6482c7378c05984f91baa071c0b184c505e51ca635e86390d7619ae2f48ccf085210e41c2866a8dbf024436f83ab10291b7e76e84190e523c2c31c86df10021afc3fe87b711b61fe2394c84f01211bfe3fc8de50e510d0637f86df0d7e1ff43db872906820c9451a87f90f4a1f4a37fc7fd0ef2210a048c01f1dba1bfc04885e90eda1f6e2458f7e8edb0ebc157876c8cdb1f6c760409d8d2a3b72025c04b013a1be433646ff803e3b740488695999a012c4b946799942330c6a1875916a9024600f8f0b0c7202422f8c6b50be116260ca819103a2059a048c125003e3b7420c85e91002232c04888250dfd024640090ef100a1f643fe87b7024a007c76e841911961bfc04885890ff23794394869510e2198433c472986822b0a34ac68f0d2a1ca2438c8711425236e2a4887c9197024400f8edd199e10a421c838491672b44456c661144916261bd801e8123007c76e84190bd2049440080910dfe1624412c5811111162640090ef100e1e5c0488125104a1fe41928589115719844e88e8514691bfe87787fd0f6e1bfc2a489e322be28f237fd0ef0ffa1de484e8adf142a299451b8a89077a3aa416086fe9113122c8368f610df2135c0f248258122049400f8edd0bd2200487787fb0f021ff43db8419104a1fe42a4832510fa16942a9813b11121984452c9fd22be26aa444cad1150a3cf451a487d958e198450c48258d7a) (ReplayFast.packedGroup 6 0x107e1bf841e88970c9c55f8fb705e22a84556811b0e61107e55f8a57083e112c553844d14220e4c4ba864113ca0e3c3b3817515063a5c55944558cc6097c0ba444d889a0e4c4ba444d88962a9c20f8a57024a28cc18c844d15420adc7eb8aad124219842f48131153911362258aa7205a1fa2225c41f157e295c0928a33072625d40a08641071e2a0c79e844d0e0608bc40c8f0b02ea32e220fc6af0c6a295c36686af024a28cc55f86e90dce20f45418ab3045e434c226858b0b26163c09d8aa713fe2ab216ec7790f6e0b721abc12514650b7619a86871e050936443824d0bad0b46125870081e303c416840ad8cce07ac0568a9282c3058422a8463167109a62c087db1111098e79886931efd06f61c68f7c82871bac6dd40538286014a008c7fd0ff61f1c6d8804a800f3c2c761864719023cbc63b84cf18fe001c59a827318ba0a1463586710fda1d7c228845918f2039c1f740078c161174319860b099e1f843c6879f0e22112c003801118ba09cc1378b35037a31aa0e9c99912a20ef44b041d1969233cc22b8cec82c3320c22e8b368227074c817405780ae01745a840d183a20582065ca1309c6286a051c4d70cfd01be1bb803509e500ce7dc8032806b09a401a828104e63c2c0378fb9006609a47118377024d01be14082731e160ddc8148903068100d62da879d02660ddc321835708a209a413183d90a52044c21790550c620b7400a87ad16b233ac697826f006a3414068806f0e121c3c3cd8775083e032c24c80a317410b7671182dc8f3b16d4099837704d21ea400a879c8f5b00cc3d5c4330c0d1e7633a879c8f53213c71183770cea05943fa4617802a35322dac3770b6a185a3d2c5d5006516d642782691c460ddc33a8f5d0b6a00543cec5f50065185e3018bd4899b08c42d881350c2d05b66928d0516b234dc6a88ba1182a2f6417084cd039a05b23c3c6411c6115362d8854c845b0aac1164785a2a630e48a98b7f1771014e02986048eb7109c21b85f9112915362d0854c8eab1a445c0818a8e633d7c7098fce86571ae41954729905e3cfa2ddc5831146062c2148538881313c42c28e3d0812446427685ba8e3b01c40168839084e17061468604886309541188bf085bb1c7483b90550862108c16e85b10b811c76217905520ed1bfe2f483988093012481045c1931604cc2e046df9ea23cba356c3631ed51aae02f836a8bcb121c2f244178bd210cc2c3805f212a09140c58001082e186a344c2690bce18e452e4675801a3e5c4888b568cdf17a4836466b8c7e25ba083c107152d17ce35986351255051619381450745014e029860887c7109c21b83e28bcb148c55585811ffe15d22f0cdf9036d177e39884f886833b2c35c834086570cac89e45c18b422fb22c4ca1d128e07ac4d6416182c2172a2a6c2310bc913b6059848509da0792260cfe90f0a130228cc8b90575140e1938f0889ef01243ad44e18df23b120b2cb0902ca2af21b9c58706e611c226ecf2b20da3d1c3f988c903b60322177c07305dd069e0d38760898b325484f80cf03210ca61948c28868b0c9c1a24425913e00b220bc4250912105a16ac3cb0f39022604482d4898338ec86c8fe8896f14d432a44a396b219b45d0449182be155223bc2b30059104e6b1861519a110262788585085638f47bb90510bbe104c71f84b6809724540258ff681b7122c7bf80db0d22018a1e7c2af1e12442c7c983ce880f26d451e8a37147e3f3c7e381a71ebd1016157813d0cea0f5a1fbc4791fed0e7e196839e877717bc344439f8bee30021cdc43307ed09762bf825c870f1aac203422d8be608b2006c519001903e643f8f7280b3016407c400f808e003a05cc64310550186043806080c702e403142438afe21247ae401d855e333434a82430032007405d83870d26102479843879efe442c248437b93a202445604379965616e2043c087011615e21b5c0331e0a0daa1b7ce070a2e1a221b5c0330bc22882182c68b113e182212cc4eb06d5059e193836f0745027612c85de8097198c8b0403f8cc22b1a019c09d009600cc21788e280670c1401f809d1002012c0198ad10a9a288435e86ed0d8a1fec6d881670afe3c520b3cacd0cca2b2448a8ac680670c14019803f013a200436288050fb2012c1bc8fbf0cba059c3d48ab91dd22c1a1bcc6c5100a1f6432e8ab9160e2594886430580960c142178e8d1eed0c161828ad1060a0494019804b057a02742a68acd0bc619943d48ab115390c1604e8167024a00cc025803f013a200436287fd0ff61efc3a182bd0b0628842a6865d15722a5c4f787a9088a250c57e83050c0a4134337837b021a065c1d6899c860b145c1d78583087210a418286ad073a1c0215ecfbf0f5d02761bc80330bd2012c6678edd085210e41f190010cee200401f86c1100a1f6440187ad085e106404e82bd15a22afc5898d9f161502761bc80330bd2012c6678edd085210e41f19001100200fc217809d0cee1b0440287d904ce21c43308ac9150a11dc4e84379813a22cc04e837886f70df469943799002049401f804b1dba10bc01985e9199e10a421c83e3200219dc47982670b060d1401688a30d821fec3df88030f5a1ff43a1837906f628d45658445128625f44e88ac7229239642c58b2686f7034c80a84191b3a19844a289ab03d2045c25181b686f3))) (q (q (ReplayFast.packedGroup 6 0x17a43208f05024a3afc029c133131610c2009c241075e3f3475f86dd034a17e42f685e90d161a4c34890111e0a049415b801312060c3463a809909620aa4304810b020609b412d838d0266180c5e58bc916462fa45f084610eb1004e00983af04823f3475f81a50bd617b42f48693003e014c16d809902eb0c7c304405384820ebc7e6812505260a4413d832b1c6600b4099809900a5004e1208f971e0a40440d285f90bd2004c11881750766240c36e8dbb0b0212c42d88d951afa36246cc845305c905d6118801f1a9e04941be8f530c062fc2009cf05202206942fc85e902ea004c14982910241004e120914f0482022478281a50bd2404438981750bf21a2c34986910c5e049424c80990c1203bc085893f0962129c36e83b3059e007c67b81d10d8a04843fe827f06fa3d4c3db82eb0c063f3c02d821d17922f9c5f28be1007a004a085c29520520a0444f801f0766376c0de888318ea0e740c28dc9021506961208605034a0ebc0d8405d80ba020c00941ff890a3ab479741f797922fa45f28b2304062f2a0f2cb73148906c636e84b305b506961d782410c0a1b74256827b0522090414982b7077219e20c8c1f10f2e1d2c1f28799187505b617682d682a71d143a48df70f2a0b0419c40df8e0a345c32c40d1864e42fa067c1171fbe07ac2f040c99d12450a050c0050535025675d8880809315c432540418036226201ac55d0b6100be26c85dc800b0c9c1d583cb1c6a04941bb8035000a025403786b91db60c2a002c327006a0ddc44d8f8b0562309c74d83cb000a0ff4201804100920dac00a802f0caa17d41b3402f86d600541bb83fd1932073c0f181250cc6028c37c867f0192083c25f8169216a19dc36087fb1b6202840678d1f19fe2e6c6a381cd05c20a340178b52819f037c36087fd0e86065c45980cf01a1037e24d85fd1a8212745d040d1836227342c989ca819f3c5c09a40a19a8a34fc5cf86e1093a2b42024c3cb06ee00141fe8c270806010471187e2808300d41bb83271c6a226c7c582b1184e012432a868b00820c2c0ff870d01ba0792024c0a30df20792002ce23184e3a6c1e5800500921f8c0508c951a1209ec1378f0a809300d444d85591e5d00160248313006a0ddc1d583271c6a226c7c582b1184e3a6c1e58015019e2cac2ac81f701a215ac0f280df06d609bc1428287198e04dc5ac8d551a6e00145d040d1992a3d3c2d840cf802a0ddc74d83cb1aa20a1c13d836b06ca028464a4049806a0ddc1d58e9b0796162c024826f050e0d9445e8c950aea1b5c2008617019d01262c58377184e3a6c1e58049039e15b40b480cf002a0dac24c80a1192a0694684801904f609e48108ca517420b1425140a1806a0ddc44d80a0819f0c9c1e58e9b0ada42d42c5803506ee226c6138e230b421f8c050c581008209a2024c58b062600d41bb83ab11363e2c1588c270796388c20086d70082195405181e506d61f8a020c6910d1615d41854035809200d4020803506ee0c9c71a8e9b0796054a020c27b1e1500d60248e9b064e38d402086eb07f20ddc0928f8b0562309c1e58e2307fa03446848f4f006a081441a8485091a02841b585a11946340c3348b9e80933a6c1938e3500821bac1fc8377024a3e2c1588c270796388c0c883fd009203446848f4f04ea09cc01a8205106a121424680cf02da00543f140d180821bac36b8f8b0ca60c9c1588e9b192a0bc42b9848d01a2081441a419186ee0c9c71a8e9b079609bc0a9c2d506ca054c64a848d0ba501061e583ab06ee100474d83ff064e38d40e785d3091a033c64a8d09008209e40c84337896e15d216ac3cb07560c9c1b682d486073c1463a8903061a090418142c185820f9202ac05513910a76151864e80ab0d5c02a8abd053a0dac54e86610482284214ec055157a0cdc550809100aa2af419b8015053a295a19bc055157a10cc3f784330b0e015455e83371dba08bc8168541154e043434f8d60866f231c49082ef991e1d545ab429d9542047402a8b9115790a662f48b8d075e036c1578f0d1efe02ac2d1838518a63cc41e7893b080a36b41dd40558f0e01520a2c6e905dd015652b814505fe015454181251466107c14c829d05df190436a429d8b162afc3738ab30b26163c5538aad0d6214742a84299957e0ef418c841f06a6434c127822f0c820a6202ac05512ea19041c8414594ae0494519831900aa25d40a286e90f662a9c14e8a1105de08bc8018661153a161c4e4833715410bbe14e86411e16248214ec24114ae051420f883d08aa097c118830d1a0d097e2f482af1dba1db47a38694828b04945198319157e1a9c54183bd1d1e41141ee822f0cc61e4c3c18f3d1bce04ec1278765028a097c41e8174828b01544ba841f0c820a7414c82ef0f4501561ab8abf08c62acc02a8e23150607d40a283b71c2e1e3c6d88e71154e112c2f385e9156e05d47d6414588c62acc0b480551c462a0c0fa8331083e231c0a28aa1023604cc1088bbc828b1acc19383691ffa1b640a283a302ba056c35681a480ab118c559841f157e295c2798055077a2a0c7e28aa710c6272202ac319157e01545538fc51d6e145454186d70a7604347c644f394ae2afc2318ab3083e2a8408d8dfb154e1ac42678fc315050d4e353835322063862267c319077a3e32231c41f0c823772226c1f521fd) (ReplayFast.packedGroup 6 0x133a1cac61516f50e4641e8912871f19047294389828a248a011c125111d005e00b802286430ebc79488fd205a10a41908cdf055b333c11a82ad00590c86023902d06410d8e6c78baf093a364a14dc33905d90386016838516ed011e1b183af0a2a0904070843911fa0e2436e853f008e0a6a1c4c363071e1b5c2c38181228d03861d782411f9a0c9c80085eb063e03821b1c389064e0ebc80085fb1f9a0d8a072d02901ca01e21c7c3270bd240021c4ced50dae2a420b8c38902e10a5e0998537052d0dd667e8d1d07b631da1b9c08f019d05161c78144820b145487e81050aad04664978119136e046c4d74105820a14847a585f90d2d0db66c18d950c2a338a1b4c46700a90d9e110805480770f9c2c3800d007610cc0948f6b01350d5e09282ec86a70a2c76143458a2a3b421a0d165003d05b62f486570dfe1be40b64329809a0ca20d3c1a721990cae09283948367049435e85bd03661bb432f894d128a0ebc32e897d1d7e24dc7428980836706cc195865f12ae191c0ce8e770ff61f1c4a283b3064e3a6c1a08197131e22d43b0858f1e4e39944c485051e810d0642382cf201906ce092832b129a1de4706865d021a180c0d9897c86571a6c323819d18890ca6080854084930ed4124837485a33e5c1b5404f809e04bc2fc910082c3058416843139fa2383209ccccf02710c460028340861b161427643098bee0d12019c829006504467318110860b398c33a42ef86fa0ca2176c1311489096628f8556810f021c12c419183221ef2175cde11e75083e1b5914683f708bc08688290f490606120801306d5052600a8e7681d322c428140dd8ade3212044c30d011207ec1d983d91c463a6c44d83cb06ee0ffc1fe8bd10dd603740e7820f1bd603a40a4836b033a0ddc74d8181059e0a04262414982d207ec11882b704aa13346538d071a4e068c170875d16b601c414086090c0104e609c825e817b10ac75c84f11eee052445f85171cae38fc05e42d597de34645b58baf1ad60b5464d41118b0e044216bc57d1f450b560d6873685a332446438457168106de7dd81b6859b3cd41b542c589320daa14dcbd10dd90a162178284850f145c2bb80bb1e5a33d2142c6371d8509ee21785831ca20134080426f8a2e103a11ed1210c0106660cc8b4c84471a8c822421d8bd618120f7c3af05b6208c04c82ab0059075e0928a2a838f075c7ff419588d2088a0a4cf6f0811046608c8117144d01262058048826304c40a48a4302c7090412f4131826209bc0ca80150fde43e420c8e3702c506560a48a4304de04c436287fd100e1edc3cb8163038e106408686031d863b740f78a3101a6291c13d8a3b043a0edc1ef81e305160a340ca421d94620a2c69083bd1af228aa0f7c1ef0dd60eac6dd80d283df052452185e904de28dc0988a3d147e08741438a46829305241378647033a1b1440287d90ffa1f1c3db8131080e291a0a4c647033a09bc51b8131147a14240a4801f064e0f041d78a470d3639dc7f18f271476162c4da8bf3197e25320a4c3ab0dd636ec84241398bd23dfc11c824b19be123c016413182060a141b5410384de040c51f81390cde198c2f48a371122291c1668419086e109c28c8a3b0a3a04c435a881a820704e47ad8a3b1b5e1fec6d8866f0cc61604523906f0b16040a09cc19d1486160424c826f146e222c4478891136a0a6c4578a3f148e39dc3fd865f1b6227f41678a2b03de28ec09c81a1141d04e680f83ab0b0222bc11e82c5029204e406283110b16025c70c82db076e0b420f7ce77100a1f643fd8db11ce2164c7128f490f860f0c1e28f1d098e07ba162c3ab05520f341d2423d8b02400c45781a3047a0aa418483cd1046438411a8693084e121c86085e4847b068c1d58581115e0b140a48701046a0fa41ce82d282931604213823d090e17940a483b11dce422a167c581115e0c9c74d8f8b0796068c0d082ab058a1c0444684270bc90b16125809917a10a6e52185810d7a224400f83c11e2a1bb4523829b03420f54818429b875e0c9c14d914d05560aa41f9823d09960ac621b907885370c9c0ce8a430b020edc1e990a9183e0fcc2c585e71f2a08f472c8b8d105e08d411642878a120042142c24101a509be13780d304de042a04dcd5b013636041b9426f88661fbc523902d21f628ec21986c104f6290c13783c084f71fec6d887fd0f8e0b3451e859b0a1e415c41b856084df2244177425b89be08f210ec6c51b56005451542058b161552101c15f10b243142bb412b9986112409541f78aba125a0e8c019065e3cc404d41bd881a011423483f483631a3c36841a58632269c7064101826604bc080853882ab1a8c82f410b84820daa081ce59059a17a47a382b3086e0182029c8391232152a009c3af0482004c30384370f56404409282b70dba165c0d884ad00a604cc03c860317aa09dc0fb40ad815a4192029c2410026181c36e84b3036216047e68dbb00a610dc484868b09320adc08586cf0205042e0b48f0b1002007c1be830504f2128a081c2411e163c142a5810b1211014e1d9830d0361004e1208f05024a19040d285e90026040c1d989030dba36ec75f8fcd01321604304854d168a014a085cb450a99040e78a8581075e36ec12081031e0a190400981a50bf217a4349854d024e14441be81551835040e1d78013034a)) (q (ReplayFast.packedGroup 6 0x3bec44d8afa8617040c35c837706150f3605387d486070e341814103828a2bfc1e08a7113c6040c0fdc801045e37ca081c31903f6040c56a43c1824a28f205ec0bd1fd10ece2fb802705660cb41d98f471c050eee0bc80a70e650ee60f480b720363fca0fdcc3303f642621dac2df050d0a5614482950c010b3e12282ce87670cb48b1407f845e049403f80d287633b4c6d08ad2872b0a6409c4391824a04c21c5c28b02410e266c78d970abe31521bdc6bd0c560bb21afc0910a92278a19fc5c11d850cee8398ec2865f197c4f742e59ad22bac10bc2e5042d021e72c80868653002c8774113875e127c22388350426044c1ea83a284bb32e43f884d1077a0c643cb877f0e060f741ef8ea91bce03540e0825c85cb1c2c20942dd88520872167c7a706d50b2e330837a845b1d5411c822c857b16146eb4287848611f2001c0031df90a0e001872480b3000c02c425d800641a212dc0031f650936001871e8487000c379422b80061bba054c003015107ce0018e6a83c3000c37a41c5800639b20b7c6371cf5028e37c82310146135c1f78cb6829309b46d2822b08d5050e38b8f90823316fc52941118b1e166c534410f9d0a2b52081c11d1fb904061208032814f046c16e40839bbe124a040c1250c0501fe6f9832480fb04645ea407b838a0ce2037c5ef1e8d013678482af076e0f8438a401785120cfc7648017009a04cc46b85ff1ed611cc76184150512119c30982e50b62365c6c6819d03c1013619f813305120a2c00b842f086613e41b34017867e04cc03d804d086617ec03e8016809b0cfc09985830651005e19f813304f6160c026812f01fa010400b818b06760fec21985fb00de356419586fb09721b641d1406f809a0cfc09785fb02660fec13d8289051610cc880807b00de03f403f822110d612bc6df85cf09aa13f435d8e9d0df2005412e8657059600145118acf13e6267c3a78a9880ff0cfc099827b00a901ee19f81330b060134020801707f6179c46188af065501be19f81330512160c0208017009a062c764833b00de3e54195807b06c20cf413884fe80df013419f812f026609ec2c181010bf6440446b82890082005c0c58ec907f601f4037832b09720d7c1418241144213fc03f820d0486164203fc5cf06cd01be03786ba80fb013419f81330b06040409780fd057a2ca41958bdd1bae356412684b7144101ee1958bdd07e1008e7618a20801310cc30385ff1d8620e414387228007043c00187fd0012002e00a86c4801322a400187fd1b56043a001c02303e61f1c3bc807f01060444001800b00f608bc19c8333021a1a1c05d80090cc2159c466400980fe020c004407b80060522005c0030222043c1b58779045e3aa41d88eab021e00542fe807d175d000e0f9843303e61de4001822f067204343fb807b0b0e244429f400383e6040c00184351db900262b38874800707cc006877903e6044412d85d500f6040c04082b3005a0c6400480a700fe020c08680fd01f60ce40a18e3f0dfa3b3c1678c3700162cc4621816f00050b3e081810f0ca60b320a1c07b02060acc01680fd0c36050c1ec810f0d7a01fc03e883116f21944329832b1706230c880891306be0e545ba4081821e040c03d85d501020b3c42b80fd00620b32040c10300f601fc0418081187e196c07e8030859f040c2558edc84b707cc3bc8335021a1752088c1030ef207cc12f822f06720ccc0868317022204e609c8c0c83e7237c092807f0e8601f4197888e82930dac08741039236043c0a183d9003e040c3f387ff059d040e12d810f02860f6400f838912261adc03f80831252179c0a487fd0f8e0c9c7ca810311f23be42b488df03e623ba081c10f0a3a2314477886511be04945d381028713020c0408bd71251050e087838911521a840a186c28713050c08782cf829224a20a1c8bb024a1ff43e387790e86050c087807f00fa223c16788a8865f3c3c43242cf9d523834117810d06d617544328f0f11bd050e002888f1236197c43c8143045e219403f807d1e1e0ce446f810d0222096a0a1c3ab021e01ec03f808306d6050c4838929059e0e42160c23102db0abc14c816c83630904044410f871222ec0d8810f10f106c6092888f0362241c49187871152219478087490f2a1d146fb81f105823aa20d8c92303620e3c42241b180462194491807f00fa07a408b81af0e8a37dc7ef90f71151043e0878923071201fc041807d065e0ecc480886d118224341dc88e51df214243e687c50e9607a478781b5109a225c08683b5071606c47c343b992460cbc1d9890d0dce0ee21d9c32f120e248c4f2810f11f2248c37383b30fd61f2c03f80831df2237c1dcc5831e290ece48d808301022f5c7828912865f21941c4810f124601fc041807d065e24044608f0103e21d043e28e010a12143c2b288e511ea162c61543919e4223e2197c07f01060cbc78087411c023c8408788f8865f0e2445d410f9252043c09c80db021f043c48d825b8cba234a087c3891176248c2c083af1f46043c29285230721043e1d9810f124616041d78fa307120cbc0d18b2b1eda0c7c2e5410f8766162c4918581075e3e8c4328907021e0e440f8874b0fba096c2e243b3924616041d78fa31cb215d42438391924601ec04180811236043c3a387d117ae08d41c843b190de198444e43a58236) (ReplayFast.packedGroup 6 0xdac005822f04961ff440287c70fb202fc08689ef022e26742dd8b07034e00dc2bf8917224a00b205fc62d001502f66ff8327045a3e5205cc22f0321026e005801e801f24fc237805480133dbc21580091fd202f47bb800d075e03ac191851b001e04b42c3914103be0ecc191809a80133dbc75c85b1024a00242158b148013161c05c864300121762054c327027102566a68095051a007a04ac055003e35342fe8120810f37cc532407f8236410c6b9407d8832017203cc241003d01be00f8241060a01fc00f406389f224fc02a405d81ee152202cc26900de41b4159882f0c3d00e62f48f0b00ba0daa00fc0551002007c2f482cd0d7a0494176803921f21b043fd87810632208440388050fb236c43fe909906e2180c3db85e9059a3b7420c8f0b06d6200402c89d506be017631c826880b3200484c85e9059a3c2c0488adf00b22a2431c85e9059a2b7c08687c71dba0dac134803700c62b5c2c282bd061a082450281bd1ec100e653280911379007e1688125100220a401c86bd0652200c3e78713213a08c400f82ed15b62b644ea8adf14ca18a42f184c913021864127838d028d00e6414880106d61264092909d0d7e200c3e787fd0fca1af4176809113de26f44f689f510c20c6461990990bc60e1c33284c9037600e408a86190432142c28481e100ba1dac32f82a50c9d01de2c0803680eb1a0c34d86a1066628b202ccb911be600e418c86a110421e5c6778db3077a203c7e5825d21ca379c26882e30382184412980d503e6016471440638b1e450c48a83d11ebe3f4c1e283c3098e139c14180a90f621cf40798f210ac619242898480809b16144574007806e018c761800708461b642f4823d1e1601dc32b822509963b0c00384231e1617a403b8657044a19542468ccf05ea013436c86d7047a021c1c28b2b018a01d41e583e905f6176a03ac6d7044a021c17a86d91656031437685cd00ea11d203bc6d70bd208f466780771f4220bc629833680ef3b0c00384230db217a411e8fa10995001e7d0807704de001c36b85e9047a3b0c2758336800f01dc1378ec30dae009c6f180070aea0a9c2bb4007804e015403b86d91e16001c17d827311e204dc6df81c6800f333c2f4823d00523b0c03b8de300fa009c36b80070ab21be433f829f00f202fc2dd89f90b71001e03e8ec300ee378c014802704de17a4026823d199e001c36c81e70b4a22847ae889302561aec30b8b10800f333c7858ec31bc6015436b84f9012a04dc0958c41000e27b44cd81eb16090256014802713f2186c0a685b880fb12340e140778bd208f47858ccf091619bc7a38225105e14d47954063806e01dc78585e9047a1b64031807d225e0dbc7d08ccf12321b6436b8ccf0bd20e142f88e5903462ccc08140638bd208f466788391f42132c417806280fb015436c86d70bd208f47618ccf04de3d9421d8f2f1d3215d42bd8e4103b632141ce88810d6a18940898f8f044204940398cdb03f201f203bc0370db21b5c2f4823d1d86333c211816f09ea01dc46886271de2123408740778bd2333c785823d050a3dd40b78fa1121213d441786d90dae19cc09886970b2a188c09a80771f6a39ba03bc1250bb60a7c04a8077033e080c0999134826b205409a85db012a169c0cf847e826b1dbc73741318bd2333c761823d08460e12089cdbf1021043e72c81a302070de459588150f4101363a6863b0db20b5c2f48ccf047a3e8441786d71d860cdc24784eb0dd21b6436b84cb1cb23c8c0a1403f877a1ddc3bc8db10f221fc478c83de806f013457f803f071e00da06fc58508662d5c7cb85410a362142026c3c1009a2b5474289e2806f00dc4c7404d809a3e7c026803f006e0dac125823911f616ec4c7404d90fa00dc1a4898e806f00fc0928169006e015402680df098209ec1b540df809a0f047768ad480d318fc3598dec806f00dc026c04d15fd00de4f183c1022e1d8c08781e91ae62ff466086c30c52452411782e10ffa1fec402831b063a0b143a187bf0e6a05dc0bc8173006e019c03481c9035e066c39d873f0e7a1cac0f0878b0152052c21e83c90b3e2c9a026c9e3021e00fc1e090f7160240ec538403f95ee049451e8b01009a037c4f1803f02061904547831903e20ef43bd822f1e162bf2087c103151d037e4f1804d024a28f40818a8f01be0ef458040df83e20f7c32e8791158e1de47ef8ce9131e0d2456a404d809a29c201fc03f0206013400f8afe807f04944f1804d14e22bfc09888fb0d420c64742816322922b5450c898f082e00fa026c04d021e2bfc1bf86410e9901360268103151e2bdc4f181f1021e2bfc580813515c21a942e18f830fae41ec1db87c10bd23c8c1bf8baa809b043c57f804d10820152026c10f15fe17cc0878aff06fe114415b8103151e2bdc4f181f10d662c041938afb009a2bf411886651902084424f84470e72044c0b4894b047635240398ba309c619b45ad404d96022bec35183af02062a3c57b89e3064e140c157804d07a60f5406f8e39180e04d2087c9e30d7a04940878dff064e0e5408186ed075e0bb47428afd15aa3afc835410f824a28f4580810313c6043c57b800b100a1f6483d8a8f0bd207c47db8f4915c1040e081800520f6040c1ac8af70206001418583d915f90c2e18585bd02690f66081814515fe002c3fd8db11602)))) (q (q (q (ReplayFast.packedGroup 6 0x9140c5801f00ae13e402a80cb1d560054014912f1a8e0df416482950972084416a405780161ff43bc803d00220494019836b0cf6034c1178237048a0ce42dd8945022e26aa01ec033021500e628b803680670c14008402b864e1a5a014c3ab0022007c0378e2f06ee06c400283cb1f163a6c19383111e6608a43558365046e0b1c0a78c9500a205ec05d401f802200240809165144100460088241005200ac0c08e450db2049400f81331e0a097c160871317e100ae00f80808053004408080550052090404d88030f9e1ff43db877906d6200478282b70722046c048807f1f9e00dc06d833513221a1c18e8531007a106c11987530456096c434885f09922172014c0110482200400f83911302024449b401f802209040c0807906d6391400f82ef05e624243ad8b5c803f0044120801f10020e4404889df00220904080818101361ff43db801f00aa01e47228de508322d7484a8607043a1a2c02d401f802201e4120825f00d10046008834b003e08bc6f98390802300ac4008245046e08bc0148015033a17a443b839100662b5c5338a030d3600e419986870d861fec00886611b6200dc3948a58807300ac00a8a670efe201c70f403380561fbc20c80330efa1dfc3dd88070d0100ce0158801045e1fbc20c80150722049403a83330d0e23b2015c02b00ae002c3fe8033045e00e43bc8139072100ce02c836b0c0a1a2c0198029010a0874303909500aa04941bd805b86fa048403882810849016601c882900b200a400587fd0f6e0e4420c906309d2016c575805d06fa08c46a7866515dd01764c281b3130d016e1b580390832017401b858100161ff43db852d0a0a44541f1843702ea0bc202bc029005600e400587fd0f6e17a46678057005600e400587fd0f6e1de41c8822f00b6018482a405b845e00ac01c800b0ffa1edc3bc839100b6018620c878880b70e44015803900b21a6c11780551ae6047c08a800b0ffa01fc2f487b70ef21fec761833f06760a2c13a8cc30f12016c295841b043e090c1438709014a0b7c0358b4a80b300e400587fd0f6e1de41c8907f0bd2016411783330d0e14b420c90551d860cfc1c5805480b341fc66785e9005200e400587fd0f6e015e1b58edd08320f8c02e8131026900e656f800b0ff61efc85687f90bd2333c09f8689059e0154078822f1dba3c2c18483e30c1e04dc02c8036805729942778390805300e41c8814b1cee1ff43bc802906963aa4117801e805300e40a58e770ffa1de40a38087072205340148037005601f476e402b805617a41678ccf045e08dc1998339062e0c6c18e811f105a099c2f4813f00aa017420d84191d860cfc19d828b04ea0d1c02b83b5198500ae00f8325027e017404a841906a500a60a681470bd20b3c667857d02aa162c0148167003e396448c4029805600a40304167828e17a41678ccf08861a24134826682ab053401c814b1cee1ff43bc81470bd20b3c667808707221434331906d222e0dac1178339023a26f422189de829b021c1c88039029639dc3fe87b711ee1fec3df81470bd226f44d582cb0d1204fc13489ed00aa441c01b414b810e0e4400a84ef03f60e4209cc339023a04e20a3c19d010e0e440488139865e26aa01cd07f0722021c01c822f1cce27d201cc8011dba00e420c805d006d021e56f90ad199e03c4117836b010e3b741f185e9059e0c2441688290272015470f87fb0f7e09a401b813795b2441c56940f1810e04e402a8e1f0ffa1de42f482cf199e0e4434d81251ae60ccc3428687062e0c6c09b882d0d122b4c56c837101e1021e1c8801f045e021a09cc13f0ff1007e019801e826f0acc8964079820201e209ac5490a5a00dc28284dc82630bc401b412d901600da078c00b0ff61efc40187cf002a0d2c2228e270c3218742a782e904ae1cb4078412b88e2377c25e40018b0e450400041138b0e4022087c575006d040e128803681ef117c02a40f3883a015205fc50f057639d440981970f8e0fdc13140bd83d2045c0db40899f76054c61d4069817e0c9c04480bd08a201a456b8f0515b2178c0798add033a002c34e87fd10061fec56f87130fca1f3c6d88db71c4a186448a83b70cba0fac14e914c81e70224782806915ae09247118a890cd608c438980f680d301a4782808915b20c9c56e819d00161ff456f87130fca36dc1db90b9229a3444151847917ad02f605f8089075e015409281b1151202f47828ad90bc603cc56e819d00161ff456f87130e8636dc55883b715a6275481880d1032e260430183ac81e7193480740bd811206c405e8f0515ae2a2409282310e2603cc07bc98103ea03aa079c381208221cc69c40eb8266180c5e240bd95ae0ebc56e800b1e0a1fec56f87130dda42e46d889151c1200da044c24101120b746ff80bd01aa1d5402383af06a203ac17f878701e603dc14882c904ee1eb43458b1115322c6c12a815502cd03de1a880eb1bfe011c05e80d50eaa0b743c380f301ee01540908433041d03de1498279051e20ec30340eb86a20ebc16d80eb01ee19041bf82a081ef37fc06a875516ae083a079c0550d56017c450837d15e22c440b284f91fdd03ae814805f0b8d02fe56d80bf01ab0aac89640bf9bfe1d545ab80bd008e0ebc05f80f91c2a2c3c5778055088a2b3427c826106fe34c205fc04715de37fc58b812505da) (ReplayFast.packedGroup 6 0x26c01e831300bd019e03b81550969018e1ab8331008e034c35c80a100b60d5c031807100ba01ac033800b03d2054c05e4067864e055c1be81931e9e22c42d48cbe80c701740358059010a022202fc0870bd204b40aa8077028e05247588e99096e1ad406e4049825a05542c586de808f06cc08280491fb63a4427c809100be011c79d8f4b026210e421480671e161804031802902de2d146c5860908f601d2033c0491d2209040d74063808e017c3008b4511c1011e02f8105036601247ed8e91012213e402380630656019c8148289051e240c303875701c601a45b78bc7179a2efc15f80a480d30414023806306560d0c03f40678366011c082806306560d0c02f80491fb63a4404884f900fe2c845f5817917c5018e0d9810500923f6c748809109f23d0c03f8bd280bf012479d804900be17f47a5405f80be0124748810500c1017e033805f00c604140d98049024a3a447ed804700960bb40348bd100b501a602c808f06e6002c1c6806880cf041402e406380923d2c08280491d223fc400e801480bf04140d980490db60b747ed8e91012213e402380671e9610e402e805f0b8e3fc4770818d02a206f202fc05f00c6011c08280491fb606cc748809109f2019c0988b9b17a606b463c81cf104e0c040398d7480c70a448a7810500923a44043405f809204147ed81b31d22024427c81310f0a111c02f818302e2154a02fcb9b188e06ac5e94049a05a04140438241205a012202ac04b00b2033c02e40498092017c10a4049820a01540248321010d0126082805f00aa011c0d984f90122019c0318ed50852048c09480151f7a184c0238ccf005a154c25b81a1073e0acc0248147023e0ea2033c32b0422036c63c4055820a015400580470606021a02ac04d020a06cc05a810500be05a41a1851500c6229c09780ff01de0fec00a81b309f204140488caf185a184c785853d06c20cf414a827f0196154c48f84b71ace2d9c6c1836d1a2a338c170806700aa34d410d834f050d02d627c80911a85017e07d8063008e14540be83af05ba06ec219805f1dba057c4068ec7016a030473484ba837705f41d781ae82fb04140be8433087203ec21481bb037b0ab400a41bb820a05f4219808682fb3b54031c1bb0a6e161c2c181b3024a05f403141bb8376161c0d741bb8c2614dc5ae41b7804e0cb4113822503b20c020d9c351001206be082808682e307540b841058d62011c82081af020a0baa0d7d0410d620d14023c787205a011c04341a981961aa40bb88d880d3024427c8b9a807701ac02b86470a520174034804b2076002c01d8014834f3b7416c82d3061e3bca0d0c02d05660e0c32d84db004104f67008db10bde0164037819f08f2195433182bb00ad02fe02c813d017e015a026c04d0342068e0a28163006506860a28086830306046458c9702f22cea0c0c1a1030206445a041a1967205ec64840c78c5e005c0d086af1bda031a0d0c433002e3c14043419f80b2368c03741998262043a0b2d0f50e2e140200bc017018f10bc1234017885e18bc00b8e53002e18bc6ee876700da37b4359817f1c96031c4cd8aeb02ca050453c4165984a05e459640c7802e05143178ddd00da37b43598def0dce160c219886b018e173c33e40c78dce027472584fd0df2031c305817916d9031e4c988090c5e1d9c0bf8e4b024a1b9c2de809d09fa031c07686f921ea18bc7b1827110a2085c07e8c4f191a2ea40cc81a903f9005e00b843300c22214330805a802f18bc06588d700c206840cf8125085210e42c1887706563e840c5802d10960a5c00b80fd00de3c2c0bb80290c4235fc23d8164834310e443b862f1f4216ea0cfc7211a9a2d540bc8d32833b13542204055887e01520cdc45300a9064622c80548303116c02a406780ce01520bdc46500a905e622e805482ef111402a41758aba149a0b8c55d0b6d05be2ae8494806f15dc01b41678af200da0b2c57b006d0586241803682ab122c01b414f834200da0a6c48f006d052e2438036829316b401b41478b5e00da09cc5a5006d04de0d18036826b149401b41318afe00da093c57d006d048628e8036823f0be40a440e99bfe03a2041c4d3010504762f4833e822f38d41e74115999e0a62015c5e70d6e00aa085c11d1c3904067ff82e481ef058402a408b88da03da000c3af0766022c04c84ab005a000407e81d0817f198c05f40f1846a0c1c0f7400b8016267a06dc00b02e1034e00581e48197002c58840bb8016049a052c00b0b11026e0058b72812b002c393409180160592043c00b0fc50216005883e8103002c4c5407f8016082a03ec00b04a901e60058dce80eb002c46a407180162492037c00b15e101ae0058a9880c3002c567405d801627ca02dc00b144501660058b0880af002c58d404b801629fa01ec00b15b900ce15e80148053002c58b401f801641da00ac00b228d0046213821c801700cc00a866113a20dac1228237045e005400f800b0ff636c43fe87c70ef200f4008805706720ccc014810d0d0e19847ae80371166233c51085bb0bd2012c5644057807a0802014c36b045e005400f800b0ffa1de419c81170fa5007e0148011068201ba00ac011003e01bc008830500ae007c02a836b09f200542fe828b0ded0056092803d01a6002c3fe877906d608bc19c810d002228842f482370cf6)) (q (ReplayFast.packedGroup 6 0x3e8200dc01b004a009c01882b30731034e2c6859b16150346008836680e301c4040402f805e0592067c02f218d032e017814280031e1c00040c5805e1ce2060c993000102fe3a68000817700bc0e940b9805e1dca05ac02f09c102be0178106815b00bc38b40ab805e0c52054c02f07ad0296017820c814300bc24f406d80da000204dc0f90001026601780ac812f433c00040959bda0002049c7670001024601790f4811f4184000408d805e3db2044cc350001021e6ee8000810b1b5400040818d9a000203fc6cb000101f6373800080f71b2400040798d8e000203ac6b3000101ce358800080e31abc000406f805e2a2a035c02f151101a601789b080cf00bc1094063805e259a030c02f14a1017e369800080bb00bc54d405b805e18f202cc3930001015e017821080ab00043228e0a809b18ec0004033818202cc06184d50065012e31780c706cd00f60178a3080570494015403b824a28da015c02f0c0600aa01cc72101ce177a019c72f001500be0a280008057049410880ad02662ef2014c11b0775007e5758a730b2629ea00ec0150fbe431429d40158b0e160c00280010022005407c8366802b000436b80110d9a1a2c14a86d4802319040004005800203e427c40018002004401480868003013400f8005008e0eac01780150012000400e800b119237146f8401d800a409c0db800504960e6a000c005003e005409282ed008e11e400087f702960434813822f00560ce2000c005003e00bc00a858700123f2400083ab003a00cc0b09027000a06dc0c58b56806700142c380091f9200741c28ebf008e07dc1bc8103029e04dc078401d8b0e10d404c812a800300242f782af22163dfc08b80ab1f260e1400089a30225005600a802f003e333c2f78f7f000a0074023806f017e053466f8234805f007c0028751010d00ae3bb8e01033d007e014801f002900a61828004803f00148b28005060a032c0028047009a13e40488d8302ee01ba007c3670bfa003a005c0390331001600580870022002c00a80050016018401e804b003e03cc1a182ed06322c7c02e401f80160d7400a401988f2303c0aa400b8032002c0084019803e0062005c019003e04540d88f05057a04941768903011a0154005838d0175006601580190052197c01e806f00b6016402e8079005e01ac09282ed01a63e1405c807a805f00f4014865f00b606c4025812505da034c5c7402b803200a432f805b0066004200cc5e9022a00f4037850700321614017803b0c0a015c2cd802b0cc61c6c40987c70ac211e425d84f7096900ae08a803d00de006401780570b361a942f483970caa11e41d887c90f961f0440b86e5076e017c36c86eb00d61fc402583270746018c01580cb069a05dc4a14063821205d202fc03d00de00643e487b90b0a141c297900701a500ee08a803d00de006401784191bca1ed4700803b08f2357402b403b80de106401e8de50f6a36c408a8019005e3cbc331871b00ad00be2c285e9199e055401780571e5e196c20c8427086e1a943318de50f6a36c4370858b021e04d423b401980de00f408a8059003205547978663005e106428c8056805f05542f480770c0a019c27b84ba80330164037858d007a04fc00c8419023a3124065800f02ee44140ce8d8480330164037858d1bca1ed409e81a880031224000401186ae00ec01e805f064e018c198801500ba026c035805700d240c48a682a900e200640378011010a042c02c40118a0e00443de852e802300542c2819700ba0ebc71783310e961dfc2278f0f0536078c046822f005e12ec00880c103ee053a00cc06b00ba03541d78e2f064e01cc2f3823100fa034400581e901d6161400c4073971a20b2038d031032e0cc406a83af1c5e0d2c0148419084e10dc01684e510b603bc08481370056449c065823100fa1ed43de86a3176e2f7c73a8db10e9607241df8f89089e07b40e2406980c6015c035809b00ba005401e805f01aa0ebc7178327076e0f541e9806907ba0f7c17f81e3010a07a42c2800b005e10dc216807100de0bcc416407188320edc28386a50a66024c3da822f1b620b4c16d86e5073a3d9c2c5859b02cd00be1f985851b8e12d404b802f018901a602b83310f221e3c3bc87b71b620a6c19a8e21045e1a0c20c86e3216201f202fc33100bd018e19881150152017e02f803c8077058c01d802880bf015c03882ed075e017c01482af022a05b45d281a700d6198c117896d0095017e29482ed0c8e026c0258b8f00de011c176809b00d6015c0258f05077a1a9c706807d1951006600f804700be0494040813305da0ebc0348bd5065601c419386dd00ea00640ad835b0a06453400a82ab055201fc4464019864e1ae4005801f075e018c12c8fcf0f7a1dfc19c822f0112006429080e500e6156a044c0710602376479880e10552005403fc3f3056101d619386b900e2007c05780c10b5605741ea815901d21a4428f913b002a0b240f7406980be011c0928081026601a41958bd480e7174459e4069803e0ebc717831f09e9018e09081390ab5017e0d1801f80c60d5c023809b00ba012c02f805b003e01ac70687790f221df43a487770f0236c42a180bd012a015c62581a5077a1a9c3f88cb91e7a01240f683dd0b3a0ba41618fb10369017e1d5805f0dd636ec043405f803e0d5c031804b008e) (ReplayFast.packedGroup 5 0x20c1f6801a8057005c0058131003e034429c8005894a001200bc011002e00cc0e58366802f011c46485b9002e026c00884fb06cd005e0128011001244140108016804b007c00a8539005614ea00fc011001a023a00ed151001b026c36b807d004200348148039001a00c402686d9004240a416d800100a2022c3ab804501620244012912f1e160ad42d1400d801a01f4010801f00a2005e04c8180801b005c010801f00a201f40278265001a026407b400d80fa1b5c27c8fc9001a011c8828fff00a210d406384a5005a212c00580fd0711005e02380010042007400f805100fa0d9c26f802f220a13e47ff8369002e12941aa800b071235ac0cb80bb19c2262200fc021003d019e0fa83cd0b85017e4a68a3b077226d2001ce4b0005016e0bf800280b309f400140558312000a028c07f0005013e03c8002809b0a3c00140318512000a015c09b0866000c0c28125030e0294757836700f6013a013c23f15c9008602c8002803f01f402b400f80ee04d40874007802a14ea001c0010022017c001804d010e1a2c06085ff1eea009c02a809b0055000e00880851f420134000805f0d1e1b6438380bf010e00841d18f8f0006016c8828b2b039e007a001c011017e000402f868f010a1b6401083a31f1e00c41d0804d22463e84383868b0bfe106411e80c10c021a6404382f7014602d437c8f5504620f1c7b4800f21e2001c001818f01fa014438e809f00ce0dd4037806b01a62362001c169010a001c25f8d43017e3e3c02f868b047a1b5c810818503fe019c0fc8d8519ba30946898be5039a0b9c06c800280cf350c05f8087032207e46cb83630222298202dc01100be1a2c300808700b6031403380e3001d016e00880bf0002017c34780850db200841d18f8f1f420134383868b0bfe0304300808d018602cc02d80b921e219540c780fd0a89023600880bf0002017c34780850db200841d18f8f1f420134383868b0182021c2dc801f01562be4280401f817e021c6a1801f032207e408c401f817e021c6c481f91b0e361466e860d003d0086008805f0d1e021436c80bf000200840ee8f8f01190086008808500be1a2c30080bf009a021c000802f001e17fc048875702d2350c06080ad05fa032c36c868f1f421c1c11e868d0dae028401b83a7011a3fec61781b90caa10342a28021095603bc0548d891b0e361466e860d037d02a60c884c319ce30c40668d9b1b2e0ba42a3824c8143448c092839d015202840c780fd00a2216a018c011010a013405f8fa10002017c34786d90e0e1a2c2ff8087074600c47c78d430146441408040319ad606446af402787da033c0ca40258022))) (q (q (ReplayFast.packedGroup 4 0xc641898eb31dd601bc20c808900460124057400580060014003800b099e2b5c0498ad28017000c0028ade800f000c70687770f02050479e85b313ad0016706877d0f763f3c81a8007000a01f4093803f15e5001e70687771b621df43ec87bb1f9e3c0c282878102d20d2c039809301021b5c00380090b1609ac585400980e6124401b400780e63cf43f8813b0409001601383a515e5000e006801100e2026c00680030b06009404e801d000e13f40768004800f000c010812501bd001600880250006025403a804700da016c00e801f1eee031c0108721013604942c18041001a027427e84a1012209b427f4003803e00140018055000d000e004809b000a000c026800a8007007c00180e70e42166427d400b8132001404d80312052009400a801718b231bc6458b8700b2002a00bc005013600c4814802503222e1462b8c6d01ae0afc02c8c5f0ed20b7c10c82b90e3239546348c890de2324a00ac005013600c48148009004a004464b8c9118e6316c5c5819b190e1d5c02c80b118ce03d433f8c9c8017318416f82190ee2219a004c09b000a0044059802100861d5c30340058042011c0928009003e0054453853b006a33d400a809b0012007c008853906ce012c00283888013007c0088131002e040c005802b001211cc21082a708ea) (ReplayFast.packedGroup 3 0x240b4805702662f02004c1f503d601a2003c001000a024c0b48003024a00ec0eb8a4700be00f2002c007000a00040304007800a001c005807d001a0024002800114de00540b1801315d9005650389bd016e381405e400d800a0032003c005001a00240038005089a0004537400d800600045324009800e00140068015000607d40b4800114ca019c398858b00110056001800d03ea024c002833102d2000453280a700521ccc3ea806502e617240998057027605ec0b5400d81260014005c00114e9001e002800115010016002805d0006001403580070eee436a004c121012e1b5c0044007800636c4353800500d6)) (q (ReplayFast.packedGroup 2 0x255c3018b8e800f00040018009000a265442389811342001c092894d12ae0ef42548f0b045e434c2c584111d86106402980c90032003a004c005134204944a680070002255c782816304820c641de899b1cca2674111820705fe4034127914f2022287a003c063000b04940018371000e000c0028125147e) (ReplayFast.packedGroup 0 0x880210002000c0038093000a26244c08125129a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26176 : (runProg 6 (evenMask 217) (s26176,get4 s26176 0) p26176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z790,Z5211,Z790,Z790⟩,⟨Z1655,(R Z7217 u28 28),Z1655,Z1655⟩,(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4266,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1894,(R Z7452 u28 28),Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),(R Z4647 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2081 u120 120),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3337⟩,⟨⟨Z577,(R (R Z4865 u56 56) u120 120),Z577,Z577⟩,⟨Z1430,(R (R Z6928 u44 44) u108 108),Z1430,Z1430⟩,⟨(R u126 Z2382 126),(R Z7821 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3923,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z827 1),(R (R Z5307 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,(R Z7272 u99 99),Z1740,Z1740⟩,Z2644⟩,⟨⟨(R Z297 u78 78),Z4334,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1022 84),(R (R Z5669 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1937,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨Z469,(R (R Z4722 u56 56) u120 120),Z469,Z469⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6743,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2125 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6999 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2423,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5409 u56 56) u120 120),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1770,(R Z7346 u99 99),Z1770,Z1770⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u71 Z331 71),(R Z4467 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1089 54),(R (R Z5714 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1981 7),(R Z7592 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z503,Z4775,Z503,Z503⟩,⟨(R Z1336 u122 122),Z6791,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7757 u28 28),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),(R Z4987 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,(R (R Z7078 u44 44) u108 108),Z1563,Z1563⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4109 u56 56) u78 78) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),(R Z5463 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1831,Z7418,Z1831,Z1831⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R (R Z5793 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R Z7616 u99 99),Z2035,Z2035⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z541,Z4831,Z541,Z541⟩,⟨Z1381,(R (R Z6859 u44 44) u108 108),Z1381,Z1381⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7779 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u71 Z751 71),(R (R Z5028 u78 78) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z7148 u44 44) u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2507,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z803,Z5235,Z803,Z803⟩,⟨(R u1 Z1672 1),(R (R Z7244 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1903,(R Z7468 u99 99),Z1903,Z1903⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R (R Z5850 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z7698 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨Z586,(R (R Z4873 u56 56) u120 120),Z586,Z586⟩,⟨(R u84 Z1435 84),(R (R Z6942 u44 44) u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2396 u78 78),(R (R (R Z7829 u44 44) u99 99) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z5322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1746 114),(R Z7276 u99 99),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2662 u99 99)⟩,⟨⟨(R u7 Z317 7),(R (R Z4359 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1051 93),(R Z5679 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1955,(R Z7547 u99 99),Z1955,Z1955⟩,(R u57 Z3032 57)⟩,⟨⟨Z481,(R (R (R Z4727 u56 56) u120 120) u127 127),Z481,Z481⟩,⟨(R u121 Z1276 121),(R Z6754 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z7742 u28 28),Z2136,Z2136⟩,Z3424⟩,⟨⟨Z654,(R Z4933 u78 78),Z654,Z654⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7018 u44 44) u99 99) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2432,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z908 114),Z5432,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1787,(R Z7370 u99 99),Z1787,Z1787⟩,(R u54 Z2722 54)⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R (R Z5735 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z7596 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3106⟩,⟨⟨Z518,Z4784,Z518,Z518⟩,⟨(R Z1340 u122 122),(R (R Z6825 u44 44) u108 108),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2209,(R Z7762 u28 28),Z2209,Z2209⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u29 29),(R (R Z7091 u44 44) u108 108),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3737⟩⟩,⟨⟨⟨Z159,(R (R Z4117 u78 78) u127 127),Z159,Z159⟩,⟨(R u84 Z952 84),Z5474,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,(R Z7427 u99 99),Z1857,Z1857⟩,Z2838⟩,⟨⟨(R u71 Z368 71),Z4594,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5801 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z7636 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3303 126)⟩,⟨⟨Z546,Z4836,Z546,Z546⟩,⟨Z1390,(R (R Z6878 u44 44) u108 108),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R (R Z7791 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩,⟨⟨Z770,(R Z5040 u78 78),Z770,Z770⟩,⟨Z1634,(R (R Z7163 u44 44) u108 108),Z1634,Z1634⟩,(R u121 (R u114 Z2538 114) 121),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u78 78),(R (R Z5255 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1695 65),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2626⟩,⟨⟨Z268,(R (R Z4304 u56 56) u120 120),Z268,Z268⟩,⟨(R u84 Z1014 84),Z5634,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1919,(R Z7472 u99 99),Z1919,Z1919⟩,(R u121 Z2961 121)⟩,⟨⟨Z446,(R (R Z4698 u56 56) u120 120),Z446,Z446⟩,⟨Z1222,(R (R Z5866 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z7713 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3359⟩,⟨⟨(R Z596 u108 108),(R Z4882 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1439,(R Z6985 u99 99),Z1439,Z1439⟩,⟨Z2406,(R (R Z7843 u44 44) u108 108),Z2406,Z2406⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R (R Z5349 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u114 Z1754 114),(R (R Z7288 u44 44) u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2674⟩,⟨⟨(R u71 Z321 71),Z4434,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1064 93),(R Z5686 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1965,(R (R Z7561 u44 44) u108 108),Z1965,Z1965⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z488 u78 78),(R Z4739 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1288,Z6773,Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7749 u28 28) u99 99),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3430⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4939 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R Z7043 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2448 u127 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4062 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R (R Z5440 u56 56) u120 120),Z928,Z928⟩,⟨Z1818,(R Z7381 u99 99),Z1818,Z1818⟩,Z2761⟩,⟨⟨(R u7 Z340 7),(R (R Z4542 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z7603,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z523,Z4806,Z523,Z523⟩,⟨Z1361,(R (R Z6841 u28 28) u99 99),Z1361,Z1361⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7766 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3472⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R Z7128 u28 28),Z1584,Z1584⟩,Z2490,Z3757⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4204,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z998 84),(R (R Z5485 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1867 u99 99),(R (R Z7440 u44 44) u108 108),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u1 Z389 1),Z4614,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5814 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R Z7668 u99 99),Z2067,Z2067⟩,Z3318⟩,⟨⟨Z557,Z4841,Z557,Z557⟩,⟨Z1421,(R Z6910 u99 99),Z1421,Z1421⟩,⟨Z2336,(R (R (R Z7799 u44 44) u99 99) u108 108),Z2336,Z2336⟩,Z3547⟩,⟨⟨Z774,(R (R Z5053 u78 78) u127 127),Z774,Z774⟩,⟨Z1643,(R (R Z7169 u44 44) u108 108),Z1643,Z1643⟩,(R u121 Z2547 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5289 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z7261 u44 44) u108 108),Z1712,Z1712⟩,Z2634⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u84 Z1018 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1924,(R (R Z7483 u44 44) u108 108),Z1924,Z1924⟩,Z3018⟩,⟨⟨Z453,(R (R Z4710 u56 56) u120 120),Z453,Z453⟩,⟨(R u57 Z1239 57),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R (R Z7728 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨(R Z620 u29 29),(R Z4888 u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1481 93),(R Z6995 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2412,(R (R Z7850 u44 44) u108 108),Z2412,Z2412⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z897 114),Z5382,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1758 114),Z7302,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u71 Z327 71),(R (R Z4458 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,(R (R Z5702 u56 56) u120 120),Z1077,Z1077⟩,⟨(R Z1974 u118 118),(R Z7581 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z492 u78 78),(R Z4749 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6786 u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7753 u28 28) u99 99),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3443⟩,⟨⟨Z705,(R Z4961 u78 78),Z705,Z705⟩,⟨Z1558,Z7063,Z1558,Z1558⟩,(R Z2452 u127 127),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5454,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1824,Z7406,Z1824,Z1824⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4570,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u118 118),(R (R Z5780 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7612 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z532,Z4826,Z532,Z532⟩,⟨Z1369,(R Z6846 u28 28),Z1369,Z1369⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z7772 u44 44) u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3495⟩,⟨⟨(R u71 Z745 71),(R Z5021 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z7135 u28 28),Z1606,Z1606⟩,(R Z2502 u108 108),Z3762⟩⟩,⟨⟨⟨Z189,(R (R Z4243 u56 56) u120 120),Z189,Z189⟩,⟨(R u84 Z1002 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z7448 u28 28),Z1871,Z1871⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u1 Z402 1),(R (R Z4639 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),Z5821,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),(R (R Z7683 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3326⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4850,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1426,(R Z6922 u28 28),Z1426,Z1426⟩,⟨(R Z2345 u125 125),(R (R Z7812 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3564⟩,⟨⟨Z779,Z5196,Z779,Z779⟩,⟨Z1650,(R Z7192 u28 28),Z1650,Z1650⟩,(R u114 Z2589 114),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z5212,Z794,Z794⟩,⟨Z1657,(R Z7220 u99 99),Z1657,Z1657⟩,(R (R u114 Z2610 114) u122 122)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4274,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5595 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R Z7461 u99 99),Z1899,Z1899⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5837 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2082 u120 120),(R Z7694 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3339⟩,⟨⟨Z578,Z4868,Z578,Z578⟩,⟨(R u84 Z1431 84),Z6931,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),(R (R (R Z7823 u44 44) u99 99) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z5310 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1741 114),(R Z7273 u99 99),(R u114 Z1741 114),(R u114 Z1741 114)⟩,Z2652⟩,⟨⟨(R Z298 u78 78),Z4338,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1023,Z5672,Z1023,Z1023⟩,⟨(R u54 Z1940 54),(R Z7528 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3029 57)⟩,⟨⟨Z470,(R (R Z4723 u56 56) u120 120),Z470,Z470⟩,⟨(R u121 Z1270 121),(R (R Z6744 u44 44) u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),(R Z7738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u93 Z644 93),(R Z4921 u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7000 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2426,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4038 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5412 u56 56) u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1771,Z7347,Z1771,Z1771⟩,(R u114 (R u84 Z2708 84) 114)⟩,⟨⟨(R u71 Z332 71),Z4478,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1092 54),(R (R Z5722 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1984 7),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨(R Z1337 u122 122),(R (R Z6802 u44 44) u108 108),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2189,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2189,Z2189⟩,Z3452⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,Z7080,Z1571,Z1571⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5469,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1834,(R (R Z7419 u44 44) u108 108),Z1834,Z1834⟩,Z2825⟩,⟨⟨(R u71 Z365 71),(R Z4586 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5794,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R (R Z7623 u44 44) u108 108),Z2041,Z2041⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨Z1387,(R (R (R Z6865 u44 44) u99 99) u108 108),Z1387,Z1387⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7780 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3505⟩,⟨⟨Z758,(R (R (R Z5033 u56 56) u78 78) u120 120),Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7153 u99 99),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2518 57),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,Z5236,Z804,Z804⟩,⟨Z1680,(R Z7248 u28 28),Z1680,Z1680⟩,Z2619⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4301 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1011 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1905,(R Z7469 u99 99),Z1905,Z1905⟩,(R u121 Z2955 121)⟩,⟨⟨Z436,(R Z4670 u127 127),Z436,Z436⟩,⟨(R u84 Z1213 84),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),(R (R Z7701 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353⟩,⟨⟨Z593,(R Z4875 u127 127),Z593,Z593⟩,⟨Z1436,Z6944,Z1436,Z1436⟩,⟨Z2401,Z7835,Z2401,Z2401⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5324 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,(R (R Z7279 u44 44) u108 108),Z1749,Z1749⟩,(R Z2663 u99 99)⟩,⟨⟨(R u71 Z318 71),Z4362,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1054 93),Z5680,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1957,(R (R (R Z7548 u44 44) u99 99) u108 108),Z1957,Z1957⟩,(R u57 Z3033 57)⟩,⟨⟨Z482,(R Z4730 u127 127),Z482,Z482⟩,⟨(R u121 Z1277 121),(R Z6757 u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R Z7743 u28 28),Z2145,Z2145⟩,Z3425⟩,⟨⟨Z657,(R (R (R Z4934 u56 56) u78 78) u120 120),Z657,Z657⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7020 u99 99),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2434,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 Z909 114),Z5434,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1788,(R Z7377 u99 99),Z1788,Z1788⟩,Z2731⟩,⟨⟨(R u7 Z337 7),(R Z4510 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,(R (R Z5744 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R Z7598 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3115⟩,⟨⟨Z519,Z4787,Z519,Z519⟩,⟨Z1341,(R Z6829 u28 28),Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z5003 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1580 93),(R (R Z7103 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2482,Z3739⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4118 u78 78) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,Z5476,Z958,Z958⟩,⟨Z1860,(R Z7434 u28 28),Z1860,Z1860⟩,Z2839⟩,⟨⟨(R u71 Z369 71),Z4602,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R Z5808 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R Z7650 u28 28),Z2057,Z2057⟩,(R u126 Z3306 126)⟩,⟨⟨Z547,Z4838,Z547,Z547⟩,⟨Z1391,(R (R Z6879 u44 44) u108 108),Z1391,Z1391⟩,⟨Z2325,(R (R Z7792 u44 44) u108 108),Z2325,Z2325⟩,Z3521⟩,⟨⟨Z771,(R Z5047 u78 78),Z771,Z771⟩,⟨Z1638,Z7165,Z1638,Z1638⟩,(R u121 (R u114 Z2541 114) 121),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u78 78),(R (R Z5265 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1703 65),(R Z7254 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2629⟩,⟨⟨Z269,Z4306,Z269,Z269⟩,⟨(R u84 Z1015 84),(R (R Z5635 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1920,(R Z7473 u99 99),Z1920,Z1920⟩,(R u121 Z2962 121)⟩,⟨⟨Z447,(R (R Z4699 u56 56) u120 120),Z447,Z447⟩,⟨(R u84 Z1225 84),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2100 57),(R (R (R Z7714 u44 44) u99 99) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨(R Z597 u108 108),Z4885,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),(R Z6992 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2407,(R (R Z7844 u44 44) u108 108),Z2407,Z2407⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5360 u56 56) u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u114 Z1755 114),Z7290,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R (R Z2689 u20 20) u50 50) u56 56)⟩,⟨⟨(R u71 Z322 71),Z4438,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1067 93),(R (R Z5690 u56 56) u120 120),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1968,(R (R Z7562 u44 44) u108 108),Z1968,Z1968⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z489 u78 78),(R Z4746 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6775 u44 44) u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3433⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4947 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z7049 u44 44) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2449,Z3689⟩⟩,⟨⟨⟨Z87,(R Z4070 u78 78),Z87,Z87⟩,⟨Z932,Z5447,Z932,Z932⟩,⟨Z1819,(R (R Z7392 u44 44) u108 108),Z1819,Z1819⟩,Z2764⟩,⟨⟨(R u7 Z341 7),(R (R Z4543 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u118 118),(R (R Z5758 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2007 71),Z7604,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z525,Z4808,Z525,Z525⟩,⟨(R Z1363 u28 28),(R Z6843 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7767 u28 28),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3488⟩,⟨⟨(R u71 Z739 71),(R Z5017 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1590 93),(R Z7132 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2495,Z3758⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4212,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z5489,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z7442,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,Z2863⟩,⟨⟨(R u1 Z392 1),(R Z4618 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R (R (R Z7669 u44 44) u99 99) u108 108),Z2069,Z2069⟩,Z3319⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4842,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R (R Z6913 u44 44) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,(R Z7800 u99 99),Z2339,Z2339⟩,Z3548⟩,⟨⟨Z775,(R (R (R Z5054 u56 56) u78 78) u120 120),Z775,Z775⟩,⟨Z1644,(R Z7181 u99 99),Z1644,Z1644⟩,(R u121 Z2548 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z5295 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1714,Z7262,Z1714,Z1714⟩,Z2635⟩,⟨⟨(R Z294 u78 78),Z4322,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1019 84),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,(R (R Z7484 u44 44) u108 108),Z1925,Z1925⟩,(R u57 Z3019 57)⟩,⟨⟨Z456,(R (R Z4711 u56 56) u120 120),Z456,Z456⟩,⟨(R u57 Z1244 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z7729 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R Z625 u29 29),(R (R Z4895 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),(R Z6996 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2413,(R (R Z7851 u44 44) u108 108),Z2413,Z2413⟩,Z3627⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z899 114),(R (R Z5387 u56 56) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1760,(R (R Z7303 u44 44) u108 108),Z1760,Z1760⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z328 71),(R (R Z4459 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5703,Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R (R Z7584 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z3069 u127 127)⟩,⟨⟨Z493,Z4768,Z493,Z493⟩,⟨Z1322,Z6788,Z1322,Z1322⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7754 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3445⟩,⟨⟨(R u7 Z707 7),(R Z4962 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R (R Z7064 u44 44) u108 108),Z1559,Z1559⟩,(R Z2453 u127 127),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z5459,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1825,Z7409,Z1825,Z1825⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z4577 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u118 118),(R (R Z5783 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),(R Z7613 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z535,Z4827,Z535,Z535⟩,⟨Z1373,(R Z6847 u28 28),Z1373,Z1373⟩,⟨(R Z2241 u99 99),(R Z7776 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3498⟩,⟨⟨(R u71 Z746 71),(R Z5024 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z7136 u28 28),Z1614,Z1614⟩,(R Z2503 u108 108),Z3763⟩⟩,⟨⟨⟨Z194,(R (R Z4244 u56 56) u120 120),Z194,Z194⟩,⟨(R u84 Z1003 84),(R Z5502 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1879,(R (R (R Z7449 u28 28) u44 44) u108 108),Z1879,Z1879⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z4640 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5829 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z7689 u28 28),Z2078,Z2078⟩,Z3327⟩,⟨⟨Z573,Z4855,Z573,Z573⟩,⟨Z1427,(R Z6925 u99 99),Z1427,Z1427⟩,⟨(R Z2346 u125 125),(R (R Z7813 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3566⟩,⟨⟨Z780,Z5198,Z780,Z780⟩,⟨Z1651,(R (R Z7198 u44 44) u108 108),Z1651,Z1651⟩,(R u114 Z2596 114),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z801,Z5218,Z801,Z801⟩,⟨Z1658,(R (R Z7223 u44 44) u108 108),Z1658,Z1658⟩,(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4278,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1900,(R (R Z7464 u44 44) u108 108),Z1900,Z1900⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4662 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5844 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,(R Z7695 u28 28),Z2083,Z2083⟩,Z3341⟩,⟨⟨Z583,Z4869,Z583,Z583⟩,⟨Z1432,(R Z6939 u99 99),Z1432,Z1432⟩,⟨(R u126 Z2388 126),(R (R (R Z7827 u44 44) u99 99) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R (R Z7274 u44 44) u99 99) u108 108),Z1743,Z1743⟩,Z2657⟩,⟨⟨(R u7 Z305 7),Z4342,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1044 u29 29),Z5673,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1951,(R Z7529 u28 28),Z1951,Z1951⟩,(R u57 Z3030 57)⟩,⟨⟨Z476,(R (R Z4724 u56 56) u120 120),Z476,Z476⟩,⟨(R u121 Z1271 121),Z6746,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),(R Z7739 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R Z647 u78 78),(R Z4925 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7002 u99 99),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2428,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4039 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5415 u56 56) u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1773,(R (R Z7355 u28 28) u99 99),Z1773,Z1773⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 Z333 71),(R (R Z4502 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1095 54),(R Z5724 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1986 7),(R Z7594 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z514,(R (R Z4781 u56 56) u120 120),Z514,Z514⟩,⟨(R Z1338 u122 122),(R Z6808 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2204,(R Z7760 u28 28),Z2204,Z2204⟩,Z3454⟩,⟨⟨(R u7 Z719 7),(R Z4989 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1572,Z7081,Z1572,Z1572⟩,(R (R Z2478 u46 46) u64 64),Z3733⟩⟩,⟨⟨⟨Z141,(R (R (R Z4111 u56 56) u78 78) u120 120),Z141,Z141⟩,⟨(R u84 Z947 84),(R (R Z5470 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1837,Z7420,Z1837,Z1837⟩,Z2836⟩,⟨⟨(R u71 Z366 71),(R Z4587 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R Z5799 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2045,(R (R Z7627 u44 44) u108 108),Z2045,Z2045⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z544,Z4834,Z544,Z544⟩,⟨Z1388,(R (R Z6870 u44 44) u108 108),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7781 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3506⟩,⟨⟨Z761,(R Z5038 u78 78),Z761,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z7154 u44 44) u99 99) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2524 57),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z805 u78 78),(R (R Z5244 u56 56) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z7250 u28 28) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620⟩,⟨⟨Z247,(R (R Z4302 u56 56) u120 120),Z247,Z247⟩,⟨(R u84 Z1012 84),(R Z5624 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1911,(R (R (R Z7470 u44 44) u99 99) u108 108),Z1911,Z1911⟩,(R u121 Z2956 121)⟩,⟨⟨Z440,(R Z4671 u127 127),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5852 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2093 57),(R Z7705 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3355⟩,⟨⟨(R Z594 u108 108),Z4876,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),(R Z6964 u99 99),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2402,(R (R Z7837 u44 44) u108 108),Z2402,Z2402⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3982,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5326 u127 127),Z859,Z859⟩,⟨(R u114 Z1750 114),(R (R Z7283 u44 44) u108 108),(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R Z2664 u99 99)⟩,⟨⟨(R u71 Z319 71),(R Z4366 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1056,(R (R Z5684 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1961,(R Z7550 u99 99),Z1961,Z1961⟩,(R u57 Z3034 57)⟩,⟨⟨Z486,(R Z4734 u78 78),Z486,Z486⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z6760 u44 44) u108 108),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z663,(R Z4935 u78 78),Z663,Z663⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7031 u44 44) u108 108),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2438,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4047 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z910 114),Z5438,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1790,(R Z7378 u99 99),Z1790,Z1790⟩,Z2735⟩,⟨⟨(R u7 Z338 7),Z4523,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R Z5747 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z7601 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z520,(R (R Z4796 u56 56) u120 120),Z520,Z520⟩,⟨Z1355,(R (R Z6835 u44 44) u108 108),Z1355,Z1355⟩,⟨(R Z2212 u44 44),(R (R (R Z7764 u28 28) u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z5005 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1581 93),Z7123,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2488,Z3741⟩⟩,⟨⟨⟨Z163,(R (R Z4119 u78 78) u127 127),Z163,Z163⟩,⟨Z969,Z5477,Z969,Z969⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z7437 u99 99),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2840⟩,⟨⟨(R u71 Z370 71),(R (R Z4610 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5810 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z7663 u44 44) u108 108),Z2058,Z2058⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z548,Z4839,Z548,Z548⟩,⟨Z1392,(R (R Z6880 u44 44) u108 108),Z1392,Z1392⟩,⟨Z2332,(R (R Z7793 u44 44) u108 108),Z2332,Z2332⟩,Z3545⟩,⟨⟨Z772,(R (R (R Z5048 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨Z1639,(R (R Z7167 u44 44) u108 108),Z1639,Z1639⟩,(R u121 (R u114 Z2542 114) 121),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R (R Z5274 u56 56) u120 120),Z809,Z809⟩,⟨(R u65 Z1704 65),(R Z7255 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632⟩,⟨⟨Z270,(R Z4310 u127 127),Z270,Z270⟩,⟨(R u84 Z1016 84),Z5636,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1922,(R (R Z7479 u44 44) u108 108),Z1922,Z1922⟩,(R u121 Z2963 121)⟩,⟨⟨Z450,Z4702,Z450,Z450⟩,⟨(R Z1232 u120 120),(R Z5868 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2112 121),(R (R Z7723 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩,⟨⟨(R Z598 u108 108),(R (R Z4886 u56 56) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,(R Z6993 u28 28),Z1443,Z1443⟩,⟨Z2408,(R (R Z7845 u44 44) u108 108),Z2408,Z2408⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z5370 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z7300 u99 99),Z1756,Z1756⟩,(R u114 Z2694 114)⟩,⟨⟨(R u71 Z324 71),Z4450,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1072,(R Z5692 u127 127),Z1072,Z1072⟩,⟨(R Z1971 u118 118),(R (R Z7563 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨Z490,(R Z4747 u78 78),Z490,Z490⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6783 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7751 u28 28) u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4949 u56 56) u78 78) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z7051,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2450 u127 127),Z3707⟩⟩,⟨⟨⟨Z88,(R Z4074 u78 78),Z88,Z88⟩,⟨Z935,Z5450,Z935,Z935⟩,⟨Z1821,(R (R Z7393 u44 44) u108 108),Z1821,Z1821⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4548,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7605 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨Z526,Z4809,Z526,Z526⟩,⟨(R Z1364 u28 28),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2238 u108 108),(R Z7768 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1591 93),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2500,Z3759⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4223,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1000 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z7444 u28 28),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2864⟩,⟨⟨(R u1 Z398 1),(R Z4619 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5816 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z7671 u99 99),Z2071,Z2071⟩,Z3321⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4846 u56 56) u120 120),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1424,Z6919,Z1424,Z1424⟩,⟨(R Z2342 u125 125),(R Z7801 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨Z777,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z777,Z777⟩,⟨Z1646,Z7182,Z1646,Z1646⟩,(R u121 Z2550 121),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3899 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z7265 u99 99),Z1723,Z1723⟩,Z2637⟩,⟨⟨(R Z295 u78 78),Z4327,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1020 84),(R (R Z5660 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1928,Z7488,Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨Z459,(R (R Z4712 u56 56) u120 120),Z459,Z459⟩,⟨(R u57 Z1245 57),(R (R Z6727 u44 44) u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨(R u93 Z637 93),(R (R Z4898 u56 56) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1487 93),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2415,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R (R Z5394 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R Z7325 u99 99),Z1767,Z1767⟩,(R u84 Z2702 84)⟩,⟨⟨(R u71 Z329 71),Z4462,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R (R Z5705 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1976 u118 118),(R Z7588 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3071⟩,⟨⟨Z496,Z4772,Z496,Z496⟩,⟨Z1326,(R (R Z6789 u44 44) u108 108),Z1326,Z1326⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3446⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z7072 u28 28),Z1560,Z1560⟩,Z2454,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4101 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5460,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,(R Z7413 u28 28),Z1828,Z1828⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z362 71),(R (R Z4578 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z7614 u44 44) u99 99) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z538,Z4828,Z538,Z538⟩,⟨Z1374,(R (R Z6852 u44 44) u108 108),Z1374,Z1374⟩,⟨Z2295,(R Z7777 u99 99),Z2295,Z2295⟩,Z3500⟩,⟨⟨(R u71 Z748 71),(R Z5025 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7141 u44 44) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2505 u108 108),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5503 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1883,(R Z7450 u28 28),Z1883,Z1883⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4642,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5832 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),(R (R Z7690 u28 28) u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3328⟩,⟨⟨Z574,(R (R Z4856 u56 56) u120 120),Z574,Z574⟩,⟨(R u84 Z1428 84),Z6926,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2377 126),(R (R Z7814 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨Z782,(R (R Z5205 u56 56) u120 120),Z782,Z782⟩,⟨Z1653,Z7200,Z1653,Z1653⟩,(R u114 Z2602 114),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,(R (R Z5219 u56 56) u120 120),Z802,Z802⟩,⟨(R u1 Z1663 1),(R Z7241 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4282,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z5608,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1902,Z7466,Z1902,Z1902⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4663 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R (R Z5847 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R Z7696 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨Z584,Z4872,Z584,Z584⟩,⟨(R u84 Z1434 84),Z6941,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2391 126),(R (R (R Z7828 u44 44) u99 99) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3963 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5317,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1744 114),(R Z7275 u99 99),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2660 u99 99)⟩,⟨⟨(R u7 Z308 7),(R (R Z4358 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u29 29),(R (R Z5677 u56 56) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1954,(R Z7530 u28 28),Z1954,Z1954⟩,(R u57 Z3031 57)⟩,⟨⟨Z480,(R (R (R Z4726 u56 56) u120 120) u127 127),Z480,Z480⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6751,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2131,(R Z7740 u28 28),Z2131,Z2131⟩,Z3422⟩,⟨⟨Z653,(R Z4927 u78 78),Z653,Z653⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7017 u99 99),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2431,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4040 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R (R (R Z5416 u56 56) u120 120) u127 127),Z907,Z907⟩,⟨Z1779,(R Z7357 u28 28),Z1779,Z1779⟩,Z2719⟩,⟨⟨Z334,(R (R Z4504 u56 56) u120 120),Z334,Z334⟩,⟨Z1103,(R (R Z5729 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z7595 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3104⟩,⟨⟨Z515,Z4782,Z515,Z515⟩,⟨(R Z1339 u122 122),(R (R Z6814 u44 44) u108 108),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2207,(R Z7761 u28 28),Z2207,Z2207⟩,Z3455⟩,⟨⟨(R u7 Z720 7),(R Z4998 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),Z7090,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R Z2479 u44 44) u64 64),Z3735⟩⟩,⟨⟨⟨Z156,(R Z4114 u78 78),Z156,Z156⟩,⟨(R u84 Z948 84),(R Z5472 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1839 u44 44),Z7421,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2837⟩,⟨⟨(R u71 Z367 71),Z4590,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5800,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,(R (R Z7628 u44 44) u108 108),Z2048,Z2048⟩,(R u126 Z3302 126)⟩,⟨⟨Z545,(R (R Z4835 u56 56) u120 120),Z545,Z545⟩,⟨Z1389,(R (R Z6874 u44 44) u108 108),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7787 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z768,(R (R (R Z5039 u56 56) u78 78) u120 120),Z768,Z768⟩,⟨Z1633,(R (R Z7159 u44 44) u108 108),Z1633,Z1633⟩,(R u121 (R u114 Z2535 114) 121),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u78 78),Z5249,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1694 65),(R Z7252 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2623⟩,⟨⟨Z267,(R (R Z4303 u56 56) u120 120),Z267,Z267⟩,⟨(R u84 Z1013 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1914,(R Z7471 u99 99),Z1914,Z1914⟩,(R u121 Z2957 121)⟩,⟨⟨Z443,(R (R Z4697 u56 56) u120 120),Z443,Z443⟩,⟨(R u84 Z1220 84),(R (R Z5863 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R (R Z7708 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R Z595 u108 108),(R (R Z4880 u56 56) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),(R Z6975 u99 99),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2404,(R (R Z7838 u44 44) u108 108),Z2404,Z2404⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5343,Z864,Z864⟩,⟨(R u114 Z1752 114),(R (R Z7287 u44 44) u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2666⟩,⟨⟨(R u71 Z320 71),Z4426,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1058 93),Z5685,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1963,(R (R Z7557 u44 44) u108 108),Z1963,Z1963⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z487 u78 78),(R Z4736 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6762,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7746 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3428⟩,⟨⟨(R Z673 u30 30),(R Z4937 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7032 u44 44) u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2440,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5439,Z917,Z917⟩,⟨Z1791,(R (R (R Z7379 u44 44) u99 99) u108 108),Z1791,Z1791⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z339 7),Z4540,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1110,(R (R Z5750 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1996 7),Z7602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3119 u122 122)⟩,⟨⟨Z522,Z4803,Z522,Z522⟩,⟨Z1358,(R Z6839 u28 28),Z1358,Z1358⟩,⟨(R Z2213 u44 44),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3471⟩,⟨⟨(R u71 Z733 71),(R Z5008 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1582 93),(R (R Z7124 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2489,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4195,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5478 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z7439,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2842⟩,⟨⟨Z387,(R (R Z4611 u56 56) u120 120),Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5811 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z7667 u99 99),Z2061,Z2061⟩,Z3317⟩,⟨⟨Z551,Z4840,Z551,Z551⟩,⟨Z1393,(R (R Z6897 u44 44) u108 108),Z1393,Z1393⟩,⟨Z2334,Z7796,Z2334,Z2334⟩,Z3546⟩,⟨⟨Z773,(R (R (R Z5051 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1641,(R (R Z7168 u44 44) u108 108),Z1641,Z1641⟩,(R u121 Z2544 121),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u78 78),(R (R Z5282 u56 56) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1706 u99 99),(R Z7258 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2633⟩,⟨⟨Z289,(R Z4311 u127 127),Z289,Z289⟩,⟨(R u84 Z1017 84),(R (R Z5647 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1923,Z7481,Z1923,Z1923⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z452,(R Z4706 u127 127),Z452,Z452⟩,⟨Z1235,(R (R Z5869 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z7727 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩,⟨⟨Z599,Z4887,Z599,Z599⟩,⟨(R u93 Z1476 93),(R (R Z6994 u28 28) u99 99),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2409,(R (R Z7849 u44 44) u108 108),Z2409,Z2409⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4003,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5379 u56 56) u120 120),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u114 Z1757 114),Z7301,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 Z2695 114)⟩,⟨⟨(R u71 Z326 71),Z4454,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,(R (R Z5699 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z1973 u118 118),(R (R Z7574 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4748 u56 56) u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6785,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2180,(R (R Z7752 u28 28) u99 99),Z2180,Z2180⟩,Z3441⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4956 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z7052,Z1553,Z1553⟩,(R Z2451 u127 127),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4082 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5451 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z7404 u99 99),Z1822,Z1822⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4554,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u118 118),(R (R Z5771 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R (R Z7608 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z529,(R (R Z4810 u56 56) u120 120),Z529,Z529⟩,⟨(R Z1365 u28 28),(R Z6845 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7769 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3491⟩,⟨⟨(R u71 Z742 71),(R (R Z5020 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z7134 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2501 u108 108),Z3760⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4240,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1001 84),Z5499,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1870 u108 108),(R (R Z7446 u28 28) u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u1 Z401 1),(R (R Z4638 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R (R Z5820 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z7674 u44 44) u108 108),Z2074,Z2074⟩,Z3323⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4848 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z6920,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u125 125),(R (R Z7808 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3563⟩,⟨⟨Z778,Z5195,Z778,Z778⟩,⟨Z1649,(R (R Z7184 u44 44) u108 108),Z1649,Z1649⟩,(R u121 Z2551 121),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z5304 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1738 u50 50),(R (R Z7268 u44 44) u108 108),(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z2640⟩,⟨⟨Z296,Z4330,Z296,Z296⟩,⟨(R u84 Z1021 84),Z5661,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1931,(R Z7494 u99 99),Z1931,Z1931⟩,(R u57 Z3021 57)⟩,⟨⟨Z460,Z4714,Z460,Z460⟩,⟨(R u121 Z1265 121),(R Z6738 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z7736 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨Z638,(R (R Z4901 u56 56) u120 120),Z638,Z638⟩,⟨(R u93 Z1490 93),(R Z6998 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2418,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R (R Z5400 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1768,Z7337,Z1768,Z1768⟩,(R u114 Z2706 114)⟩,⟨⟨(R u71 Z330 71),(R Z4466 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1088,Z1088⟩,⟨Z1977,(R (R Z7590 u28 28) u99 99),Z1977,Z1977⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z499,Z4774,Z499,Z499⟩,⟨Z1328,Z6790,Z1328,Z1328⟩,⟨(R Z2187 u122 122),(R Z7756 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3447⟩,⟨⟨(R u7 Z713 7),(R Z4986 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,Z7077,Z1562,Z1562⟩,Z2463,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4105 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z5461 u56 56) u120 120),Z943,Z943⟩,⟨Z1830,(R Z7416 u99 99),Z1830,Z1830⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z363 71),(R (R Z4579 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z7615 u99 99),Z2030,Z2030⟩,Z3231⟩,⟨⟨Z540,Z4829,Z540,Z540⟩,⟨Z1376,Z6853,Z1376,Z1376⟩,⟨Z2310,(R (R (R Z7778 u44 44) u99 99) u108 108),Z2310,Z2310⟩,Z3501⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7144,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2506 u108 108),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4262,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1005 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1893,(R Z7451 u28 28),Z1893,Z1893⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u65 Z421 65),(R Z4646 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5835 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R Z7692 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3333⟩,⟨⟨Z575,Z4864,Z575,Z575⟩,⟨(R u84 Z1429 84),Z6927,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),(R (R (R Z7819 u44 44) u99 99) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨Z783,Z5210,Z783,Z783⟩,⟨Z1654,(R (R Z7211 u44 44) u108 108),Z1654,Z1654⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26176 ok26176)
