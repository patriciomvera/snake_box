import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s17626 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 108863463161904) (lf 1204357) (lf 1204357)) (lf 991285) (lf 7449698347) (lf 9150503889449974857772)) (node (lf 10537312389) (lf 14564237449) (lf 9224480056518695862450) (lf 125358687682646)) (node (lf 1318945) (lf 9076798002144061571222) (lf 3440941) (lf 16845684886)) (node (lf 103915460010125) (lf 1843297) (lf 3506557) (lf 972854492306014220))) (node (node (lf 13221798021) (lf 12684992669) (lf 16175177933) (lf 9150404814656219037748)) (node (lf 963870386419851410) (lf 51132727140427) (lf 974903) (lf 8412724216084984234060)) (node (lf 15235113123) (lf 1777879) (lf 3490133) (lf 16845684816)) (node (lf 16040583343) (lf 827491) (lf 8855247889082935050268) (lf 108864403062846))) (node (node (lf 1302673) (lf 15235375299) (lf 131407076245678) (lf 8855464075059188760628)) (node (lf 1269787) (lf 1071978770998051014) (lf 140754200461528) (lf 9150621005030519259220)) (node (lf 1026915284114751620) (lf 1558297154291318810) (lf 3457381) (lf 76974941405196)) (node (lf 12282388643) (lf 1099008066820260036) (lf 8486421093999130017820) (lf 792721500716531744))) (node (node (lf 12013707411) (lf 117111747289221) (lf 811091) (lf 8855392018564662329398)) (node (lf 88521223348365) (lf 102762974726248130400632900) (lf 7986864191) (lf 138000118751274)) (node (lf 11544125602) (lf 14832804045) (lf 3359091) (lf 118756383457368)) (node (lf 1098981675319459988) (lf 1108012517094375590) (lf 8855247897879028072492) (lf 972874287676063792)))) (node (node (node (node (lf 1597587) (lf 8781623053369664536624) (lf 1597587) (lf 1597587)) (lf 4228210715) (lf 1941613) (lf 8486529189186280128556)) (node (lf 14295408773) (lf 118760544960648) (lf 958517) (lf 136354475212896)) (node (lf 10805813393) (lf 1777753) (lf 3424567) (lf 138002266505290)) (node (lf 8707709976289488486540) (lf 12986944728738600517712) (lf 3408255) (lf 108861584113684))) (node (node (lf 1155085) (lf 12819284142) (lf 15906480301) (lf 123157382692916)) (node (lf 10805764233) (lf 1062970472097464516) (lf 16712130743) (lf 8855464088253328293964)) (node (lf 6778363941) (lf 1777877) (lf 3359067) (lf 1130507971483648042)) (node (lf 132503030833297) (lf 15369789603) (lf 8264961085922410414108) (lf 13288783976))) (node (node (lf 1695903) (lf 14295802051) (lf 62129454063665) (lf 117659958689846)) (node (lf 10604478619) (lf 5839167571) (lf 2105595) (lf 8855446079352376918102)) (node (lf 127005875298467) (lf 761941) (lf 3424615) (lf 999889286357303332)) (node (lf 3557187605) (lf 1099008066820014244) (lf 8412670146501176623132) (lf 972865487422292000))) (node (node (lf 14161207443) (lf 13893165251) (lf 2056437) (lf 123158993305676)) (node (lf 8117414155484147122316) (lf 117112149942421) (lf 17249018097) (lf 138000118906922)) (node (lf 33538393350187) (lf 1826911) (lf 3506547) (lf 747687707492515852)) (node (lf 100617327796375) (lf 66527500755045) (lf 8412535047308448284716) (lf 111063963320394)))) (node (node (node (node (lf 10000343173) (lf 13288407120) (lf 10000343173) (lf 10000343173)) (lf 499765) (lf 892973) (lf 9150620983040286703660)) (node (lf 117110136348821) (lf 630859) (lf 2007221) (lf 131956831289446)) (node (lf 11208532131) (lf 66526963769429) (lf 3506491) (lf 138001998102554)) (node (lf 11879702695) (lf 1153045214564942040) (lf 6641602571436743295004) (lf 96768164544560))) (node (node (lf 95118293049477) (lf 13356277955) (lf 7584211047) (lf 136351522422836)) (node (lf 14563942549) (lf 8707854107422429315212) (lf 2039929) (lf 8412679184486756958292)) (node (lf 125905692565667) (lf 16711950553) (lf 3490139) (lf 1071953476190060592)) (node (lf 131953275027600) (lf 59930430972003) (lf 117658213859356) (lf 118757322981464))) (node (node (lf 10805715085) (lf 125908377182403) (lf 140753663541484) (lf 131953610063926)) (node (lf 18143888236557) (lf 14295916739) (lf 2105581) (lf 9150666042126304673878)) (node (lf 126456052375714) (lf 6510321741) (lf 3441003) (lf 11141185640)) (node (lf 93091568025196665124454420) (lf 131407143526567) (lf 8412724189696705167388) (lf 7010528450110397169700))) (node (node (lf 1220629) (lf 15503843527) (lf 2023635) (lf 136353133035596)) (node (lf 12819112095) (lf 9003002017000365523092) (lf 3449251) (lf 138003205914712)) (node (lf 33538393350181) (lf 778327) (lf 3449251) (lf 738667311682322444)) (node (lf 1107989974220161190) (lf 8121032807) (lf 117659287601196) (lf 7969786166841337839658)))) (node (node (node (node (lf 11074117765) (lf 999917871512141912) (lf 11074117765) (lf 11074117765)) (lf 4094074909) (lf 7315693645) (lf 7896026217641687826484)) (node (lf 14429642899) (lf 13826097355) (lf 8121147479) (lf 8486457149184428113996)) (node (lf 11476983971) (lf 15101272279) (lf 3342673) (lf 138000521805872)) (node (lf 12819226795) (lf 1153045214564909216) (lf 7527082315773431414812) (lf 93468555345962))) (node (node (lf 918820095555379332) (lf 13624729795) (lf 131957436235982) (lf 8265096207105371308084)) (node (lf 118757994446996) (lf 16040714443) (lf 13872496543863466164312) (lf 8486511196778003169364)) (node (lf 125905692565637) (lf 6375956507) (lf 3514795) (lf 16845946984)) (node (lf 450611) (lf 107598678076771388835266596) (lf 136349911810076) (lf 7453250302382673575962))) (node (node (lf 11879587985) (lf 15369674949) (lf 140753663541424) (lf 8412634131997808754742)) (node (lf 85837127663781805736230924) (lf 963886882651390098) (lf 1941725) (lf 8855473108646722584676)) (node (lf 860209) (lf 6241755165) (lf 3441009) (lf 96766150901808)) (node (lf 1098981675319574692) (lf 135805189808295) (lf 9150620974244193681436) (lf 7969786163542802956324))) (node (node (lf 14295408787) (lf 1035945575865442498) (lf 2056371) (lf 126458065109076)) (node (lf 14966579355) (lf 1540295949653041234) (lf 3490077) (lf 1130500272888872972)) (node (lf 97318390292645) (lf 123160269340830) (lf 3391869) (lf 7969786150348663422988)) (node (lf 9076653868811560468630) (lf 8121098345) (lf 136350985551916) (lf 7231979457584931782704))))) (node (node (node (node (node (lf 1335429) (lf 1071965574777389104) (lf 1335429) (lf 1335429)) (lf 4228358171) (lf 1630363545496207434) (lf 8486457131592242069548)) (node (lf 12147990677) (lf 14497136836) (lf 991349) (lf 131955757547606)) (node (lf 19328139297) (lf 9076770979996205891734) (lf 3457325) (lf 138000119021610)) (node (lf 6936768500368374268044) (lf 53332690051161) (lf 3539325) (lf 855775198598119444))) (node (node (lf 7231862348606289805445) (lf 103915929829532) (lf 16175177901) (lf 112162266251316)) (node (lf 10805764245) (lf 42336231399437) (lf 7986798679) (lf 8486511192379956658252)) (node (lf 8338730055520019054755) (lf 15101272277) (lf 3539285) (lf 138003608813662)) (node (lf 1450033) (lf 843875) (lf 100066027552796) (lf 104463671820350))) (node (node (lf 1433745) (lf 1613893) (lf 62129856913489) (lf 8855473082258443518004)) (node (lf 237595) (lf 62128917192781) (lf 893021) (lf 9150666041026793046100)) (node (lf 1026919682161262724) (lf 1558296054108602394) (lf 3506533) (lf 11141300360)) (node (lf 12282388627) (lf 1099008066820260004) (lf 8855355975473992138780) (lf 8781442900588476366880))) (node (node (lf 14161191059) (lf 125907840311429) (lf 811059) (lf 8412724203990356328502)) (node (lf 103914654638221) (lf 102762974726248130400632852) (lf 210014640652382) (lf 137998105640972)) (node (lf 11678343330) (lf 14832803997) (lf 3391859) (lf 738672811656380428)) (node (lf 1499191) (lf 1108016365720617126) (lf 100067101294636) (lf 96768164167728)))) (node (node (node (node (lf 1597603) (lf 999895881279586352) (lf 1597603) (lf 1597603)) (lf 1414164371881738282) (lf 925805) (lf 8855464070661142249516)) (node (lf 14295670933) (lf 14497136776) (lf 2040053) (lf 126459138850916)) (node (lf 15100813469) (lf 53332287348821) (lf 3359035) (lf 138004682424430)) (node (lf 8707709974640019669132) (lf 12986944728738600517664) (lf 3441023) (lf 84672462520346))) (node (node (lf 42334217805837) (lf 12819284126) (lf 1957999) (lf 125356405981236)) (node (lf 14563942551) (lf 990904631520952460) (lf 16577781975) (lf 9150611993433217990732)) (node (lf 6778429477) (lf 16711885013) (lf 3391835) (lf 138001998233642)) (node (lf 97318457409680) (lf 15504007363) (lf 8412535038512355262492) (lf 111060741390410))) (node (node (lf 1695919) (lf 15369543875) (lf 13577312605488510992464) (lf 123157516910646)) (node (lf 10470252690) (lf 696403) (lf 2056429) (lf 9150593984532266614870)) (node (lf 127005875364007) (lf 761933) (lf 3457383) (lf 96768164429872)) (node (lf 4094074917) (lf 13208400242012188368994) (lf 8486457122796149047324) (lf 792724804888559652))) (node (node (lf 12013756563) (lf 14430036163) (lf 2007219) (lf 125358016593996)) (node (lf 8117414157133615890572) (lf 9003002018649834406084) (lf 17249018081) (lf 138000521560112)) (node (lf 26941055131661) (lf 6510338135) (lf 3375481) (lf 6493992581253686394892)) (node (lf 105015642742935) (lf 7047274597) (lf 8855256905078282829868) (lf 118758396723288)))) (node (node (node (node (lf 11074084997) (lf 130855172161616) (lf 11074084997) (lf 11074084997)) (lf 499757) (lf 7584194661) (lf 9150666019036560490540)) (node (lf 117110136283269) (lf 113813212455107) (lf 2023543) (lf 136354877866086)) (node (lf 11476967587) (lf 123709622509781) (lf 3522875) (lf 1130514567479771162)) (node (lf 12819243183) (lf 1013431976714764448) (lf 94568469331996) (lf 122056931983454))) (node (node (lf 112711552835717) (lf 13624713411) (lf 909415) (lf 7822338320538517733428)) (node (lf 14563844233) (lf 1062970472097415308) (lf 8121147497) (lf 8486466160781729382484)) (node (lf 125906229436579) (lf 2040025) (lf 3408225) (lf 138001998397502)) (node (lf 131953275011216) (lf 107598678076773038304280644) (lf 123155772080156) (lf 130851950936168))) (node (node (lf 11879456909) (lf 14295867589) (lf 1153054011731837104) (lf 136351656640566)) (node (lf 18143888187405) (lf 14295916691) (lf 2105565) (lf 9150612004428334268512)) (node (lf 126456052433063) (lf 6510321693) (lf 3457387) (lf 972870987127914538)) (node (lf 103915996995749) (lf 127008828350631) (lf 8855446047466539712540) (lf 7969759141945038684196))) (node (node (lf 46732801187861) (lf 15503909063) (lf 2023603) (lf 117661971955796)) (node (lf 14966595743) (lf 9003002018649834291348) (lf 3482023) (lf 16845439080)) (node (lf 26941055082509) (lf 123710025162959) (lf 3506553) (lf 7969759128750899150860)) (node (lf 1107989974220161174) (lf 66528037642341) (lf 123156845821996) (lf 8191147095726255112234)))) (node (node (node (lf 13221601413) (lf 4094009373) (lf 7315693613) (lf 8412535051706494795828)) (node (lf 12282224791) (lf 13691871426) (lf 8121147447) (lf 8855392030659290234956)) (node (lf 12013854883) (lf 136904298930391) (lf 3375445) (lf 138001461329982)) (node (lf 16040452267) (lf 1153045214430691488) (lf 7822230220953321111580) (lf 93468555542570))) (node (node (lf 918828891648401540) (lf 14161600707) (lf 131957436235950) (lf 8855392017465150701620)) (node (lf 118757323341960) (lf 14966972615) (lf 1153058410315284696) (lf 8855446078252865290324)) (node (lf 125906229436549) (lf 5570650139) (lf 3375461) (lf 138003608305758)) (node (lf 12282405043) (lf 107598678076773038304034852) (lf 7822338307344378200092) (lf 8191147086930162090010))) (node (node (lf 792721505079361672) (lf 14295801989) (lf 140753663525040) (lf 8855355989767643299894)) (node (lf 88521223397517) (lf 48933972369477) (lf 1941693) (lf 9150621013826612281444)) (node (lf 368683) (lf 15101305045) (lf 3457393) (lf 972881982244192318)) (node (lf 1098981675319574676) (lf 1108016365720846534) (lf 9150666010240467468316) (lf 792723701350400036))) (node (node (lf 99516339626131) (lf 14564253893) (lf 1859795) (lf 131955623329876)) (node (lf 12819095703) (lf 122610110881991) (lf 3522845) (lf 137999045279770)) (node (lf 103915728511141) (lf 123160269275294) (lf 3416479) (lf 792710507210866700)) (node (lf 450613) (lf 7449976907) (lf 7822338316140471222316) (lf 8191210149419573297200))))) (node (node (node (node (node (lf 1597573) (lf 8191264192615101841456) (lf 1597573) (lf 1597573)) (lf 4228276267) (lf 1630363545496207402) (lf 8855392013067104190508)) (node (lf 14295474325) (lf 118760544960648) (lf 958565) (lf 136353804124246)) (node (lf 10805829789) (lf 9076798002144061472918) (lf 3522861) (lf 138000521674800)) (node (lf 8707709976289488486564) (lf 53332555800657) (lf 3359103) (lf 91269398069268))) (node (node (lf 1122437) (lf 1564735) (lf 15906676941) (lf 116560312827956)) (node (lf 10134659209) (lf 59928820162629) (lf 16712130791) (lf 8855446073854818779212)) (node (lf 1351717) (lf 15101272277) (lf 3359063) (lf 16845684840)) (node (lf 7583703085) (lf 15504023779) (lf 7527091322972686172188) (lf 13288783952))) (node (node (lf 1695889) (lf 55531042086981) (lf 62129856913457) (lf 112162400469046)) (node (lf 87421711769747) (lf 184725470445649) (lf 761917) (lf 8412724221582542372950)) (node (lf 1026919682631049348) (lf 1810525) (lf 3359079) (lf 972862191034892314)) (node (lf 1482805) (lf 1099004218327990436) (lf 9150503880653881835548) (lf 108862389420064))) (node (node (lf 10403111059) (lf 125908377182341) (lf 679987) (lf 116561923440716)) (node (lf 8117414157133615939732) (lf 102762974726246480931749908) (lf 210014640652350) (lf 16845553800)) (node (lf 1417261) (lf 14832738461) (lf 3424627) (lf 765694409420652556)) (node (lf 1396180759832092722) (lf 9076870067985174806694) (lf 7527091331768779194412) (lf 972881984257458238)))) (node (node (node (node (lf 106663500726404) (lf 8781650074967428808752) (lf 106663500726404) (lf 106663500726404)) (lf 1414164371881738266) (lf 893029) (lf 9150611975841031946284)) (node (lf 99516339626117) (lf 14497120392) (lf 2007269) (lf 131956697071716)) (node (lf 15100813457) (lf 66526426882133) (lf 3391803) (lf 137999850618906)) (node (lf 8707709976289488437388) (lf 12986944727638820388896) (lf 3506559) (lf 765702106673135652))) (node (node (lf 147337511141389) (lf 12819218590) (lf 7584211047) (lf 126455917625396)) (node (lf 14563860617) (lf 1062962225558880396) (lf 16577781943) (lf 9150621000632472748108)) (node (lf 55528894341157) (lf 16711950553) (lf 3440987) (lf 1130514568553513002)) (node (lf 131953275027628) (lf 15504007331) (lf 112160655638556) (lf 118757322850384))) (node (node (lf 113261375897744) (lf 117111747289283) (lf 13577312605488510992432) (lf 125356540198966)) (node (lf 10604470418) (lf 712787) (lf 2056413) (lf 9150611998930776129622)) (node (lf 100067236438178) (lf 761885) (lf 3359083) (lf 104464745824318)) (node (lf 4094074901) (lf 13208400242012188368994) (lf 8855392004271011168284) (lf 972868789983707172))) (node (node (lf 14161240211) (lf 15503777987) (lf 2056439) (lf 126457528238156)) (node (lf 10805829787) (lf 9003002018649834406036) (lf 17248952545) (lf 138002266390602)) (node (lf 33538124898341) (lf 794719) (lf 3408249) (lf 7010501415318493364236)) (node (lf 135801968320663) (lf 66528037642343) (lf 112161729380396) (lf 122056931606622)))) (node (node (node (node (lf 13221568645) (lf 118760544206936) (lf 13221568645) (lf 13221568645)) (lf 499741) (lf 7584194637) (lf 100067638165556)) (node (lf 7822230220957683957892) (lf 113263389532354) (lf 991351) (lf 136355548954736)) (node (lf 12013838499) (lf 14564384981) (lf 3350935) (lf 1130534358689366042)) (node (lf 16040468655) (lf 9445746397716005191840) (lf 8412490002516081475612) (lf 11141300328))) (node (node (lf 112711552966797) (lf 14161584323) (lf 132507192058063) (lf 8855355988668131672116)) (node (lf 87970997764232) (lf 13893198023) (lf 8121147481) (lf 8855401042256591503444)) (node (lf 99517413499013) (lf 6241738779) (lf 3440993) (lf 1130514569895690302)) (node (lf 1466419) (lf 107598678076773038304280612) (lf 125354795368476) (lf 972868789312618522))) (node (node (lf 10805715081) (lf 15369609413) (lf 132507124990128) (lf 7822338321638029361206)) (node (lf 51129505521677) (lf 14430134467) (lf 2105533) (lf 9150621011627589025888)) (node (lf 401445) (lf 6241820749) (lf 3375473) (lf 855780695350951984)) (node (lf 99517816152213) (lf 135805726941351) (lf 9150593952646429409308) (lf 765702103586127908))) (node (node (lf 10537312403) (lf 127008023044291) (lf 2056419) (lf 123159530176596)) (node (lf 10671579287) (lf 12618104422856315822162) (lf 3514795) (lf 137998776762380)) (node (lf 90673421238059478307651620) (lf 123710025162911) (lf 3219847) (lf 765688909446594572)) (node (lf 1107986125593821334) (lf 7584161893) (lf 125355869110316) (lf 792726999885283370)))) (node (node (node (lf 11074183301) (lf 12685058221) (lf 7315497005) (lf 8486322028001467220020)) (node (lf 14429905047) (lf 13826089154) (lf 974951) (lf 9150539935839179931724)) (node (lf 15235080355) (lf 15101272279) (lf 3391829) (lf 16845947046)) (node (lf 12819226791) (lf 1859683) (lf 8264952078723155656732) (lf 972874286602321968))) (node (node (lf 918828892453732493) (lf 15235342531) (lf 131957436039342) (lf 9150539922645040398388)) (node (lf 118757994446984) (lf 16040714439) (lf 140754200477940) (lf 9150593983432754987092)) (node (lf 810742502000967812) (lf 1558297154291384394) (lf 3391845) (lf 738667313829806092)) (node (lf 12148170915) (lf 125909316706469) (lf 8265060165114212745244) (lf 792718203792261146))) (node (node (lf 10134659219) (lf 15369543813) (lf 974947) (lf 8265096208204882935862)) (node (lf 103914654638235) (lf 48933972369429) (lf 1810621) (lf 9150666049822886068324)) (node (lf 95669055742114) (lf 15101305037) (lf 3482023) (lf 999906878543347780)) (node (lf 1098977826827436180) (lf 1108016365720846502) (lf 98967589650476) (lf 972867686445547556))) (node (node (lf 117108525670547) (lf 13356277897) (lf 1859763) (lf 136353669906516)) (node (lf 14966579351) (lf 122609976631495) (lf 3211553) (lf 137999447932960)) (node (lf 97318390243469) (lf 1008928926440472734) (lf 3441021) (lf 8781442889593360089100)) (node (lf 8120623157) (lf 7315677259) (lf 8412634126500250615852) (lf 855780693203468336))))) (node (node (node (node (node (lf 1335443) (lf 972874283515314224) (lf 1335443) (lf 1335443)) (lf 4228276251) (lf 1630362445313294378) (lf 9150539918246993887276)) (node (lf 12147925125) (lf 13289160840) (lf 958549) (lf 125359358771296)) (node (lf 15100813471) (lf 9076798001593970114710) (lf 3424565) (lf 16845947030)) (node (lf 8707655931444491223180) (lf 53332287299617) (lf 3383707) (lf 7010555462912068419604))) (node (node (lf 1187977) (lf 516151) (lf 15906676909) (lf 117659824472116)) (node (lf 14563860629) (lf 44535388872717) (lf 16712130775) (lf 9150593979034708475980)) (node (lf 3557138469) (lf 16711885013) (lf 3490135) (lf 138004682555502)) (node (lf 132503030849709) (lf 15369789635) (lf 7822239228152575868956) (lf 118760544583768))) (node (node (lf 1433759) (lf 13758931139) (lf 62129856716849) (lf 116560447045686)) (node (lf 86871888846994) (lf 1728595) (lf 1711431637323710524) (lf 8486511197877514797142)) (node (lf 100617059360931) (lf 794717) (lf 3408231) (lf 91270472073252)) (node (lf 3557187621) (lf 9003074083391570215076) (lf 8265096193911231774748) (lf 1071944679627030560))) (node (node (lf 12013723795) (lf 8412670172895966150788) (lf 13651122103079349665842) (lf 117661435084876)) (node (lf 8117414157133615939724) (lf 102762974726248130400518164) (lf 210014640521278) (lf 16845684872)) (node (lf 26941055131685) (lf 1008927826794610844) (lf 3473779) (lf 792716007184924684)) (node (lf 105015642841255) (lf 62129454243941) (lf 7822239236948668891180) (lf 104464745562174)))) (node (node (node (node (lf 9463472261) (lf 1071953475720249392) (lf 9463472261) (lf 9463472261)) (lf 1548349) (lf 893005) (lf 8855473077860397006892)) (node (lf 117108525670533) (lf 1663051) (lf 2007253) (lf 136354743648356)) (node (lf 1008894837821505680) (lf 66526963769431) (lf 3473723) (lf 1130496975293464602)) (node (lf 11879702699) (lf 141302345490593) (lf 2031736) (lf 792723704437407780))) (node (node (lf 95118293082253) (lf 105015575691422) (lf 925807) (lf 131953475846196)) (node (lf 10805747849) (lf 1062970472097464460) (lf 16577650871) (lf 9150666036628746534988)) (node (lf 99517413499043) (lf 1843417) (lf 3473755) (lf 1130534359763107882)) (node (lf 1080961229026328720) (lf 1876069) (lf 116558702215196) (lf 130851950936144))) (node (node (lf 9731940489) (lf 125907840311491) (lf 13577312605488510795824) (lf 126456051843126)) (node (lf 18143888236565) (lf 14430150867) (lf 2056381) (lf 9150621006130030886998)) (node (lf 126455515504802) (lf 6510321749) (lf 3391851) (lf 118758396985432)) (node (lf 3557072917) (lf 1612353544764842082) (lf 9150539909450900865052) (lf 91270471811108))) (node (node (lf 7748434236364146507923) (lf 14430101703) (lf 2023651) (lf 131955086458956)) (node (lf 10805829783) (lf 9002984002601856041108) (lf 141303889133792) (lf 16845439056)) (node (lf 24741897609229) (lf 6510338135) (lf 3424633) (lf 7969732107153134878732)) (node (lf 855784546461073558) (lf 7584161895) (lf 116559775957036) (lf 7010555475006696325162)))) (node (node (node (node (lf 10000375941) (lf 130855172161640) (lf 10000375941) (lf 10000375941)) (lf 4094074925) (lf 7584194605) (lf 7822239241346715402292)) (node (lf 12282159251) (lf 113263389532354) (lf 8121147495) (lf 8265096220299510841420)) (node (lf 15235063971) (lf 14564384981) (lf 3547567) (lf 138000119152682)) (node (lf 11745452199) (lf 1153045214564941984) (lf 98966515908636) (lf 792727002972291114))) (node (node (lf 774704907479523460) (lf 15235326147) (lf 132507192058031) (lf 7896161325630509187124)) (node (lf 972865490509791368) (lf 14966972619) (lf 8121032793) (lf 8412724220483030745172)) (node (lf 125906229502117) (lf 6376022091) (lf 3490145) (lf 1130534361105285182)) (node (lf 434227) (lf 107598678058756990325784612) (lf 131951865233436) (lf 91269800722458))) (node (node (lf 11879456905) (lf 13758931077) (lf 1153054011731837104) (lf 8265060179407863906358)) (node (lf 85837127663781805736280084) (lf 14430134419) (lf 2007229) (lf 9150666047623862812768)) (node (lf 860197) (lf 6241820701) (lf 3408241) (lf 972874285662797872)) (node (lf 103915996881045) (lf 131407143297191) (lf 9150611967044938924060) (lf 7010555471708161441828))) (node (node (lf 12147925139) (lf 127008023109831) (lf 2056403) (lf 125358553464916)) (node (lf 12819095707) (lf 12618104422856315822162) (lf 3195149) (lf 792710508083281932)) (node (lf 90673421238059478307602444) (lf 123160269340878) (lf 3375485) (lf 7010555458514021908492)) (node (lf 1107989974220062870) (lf 8121032805) (lf 131952938975276) (lf 8781505956480817807402)))) (node (node (node (lf 13221666949) (lf 12685058205) (lf 16175177957) (lf 8855256909476329340980)) (node (lf 118209782145171) (lf 44535388921925) (lf 974935) (lf 9150548943038434689100)) (node (lf 12013887651) (lf 16711885015) (lf 3424597) (lf 138002266636362)) (node (lf 16040452263) (lf 6913040483) (lf 8412526031313100505116) (lf 1071953478404653104))) (node (node (lf 918828892453707908) (lf 14161633475) (lf 1080995317645164718) (lf 8265105214304626065460)) (node (lf 118757994430600) (lf 16040845519) (lf 136905708437720) (lf 9150611997831264501844)) (node (lf 1026919682631049378) (lf 1558297154291384346) (lf 3424613) (lf 909804099670196236)) (node (lf 12148170899) (lf 130307497435301) (lf 8412634117704157593628) (lf 91270203375648))) (node (node (lf 10403094675) (lf 125908377247941) (lf 974931) (lf 8412670160794827784246)) (node (lf 121506840682651) (lf 48933972254741) (lf 9445858999802391134396) (lf 9150666050922397696102)) (node (lf 11678351531) (lf 15101304989) (lf 3506545) (lf 111059801866314)) (node (lf 9002857884217955877012) (lf 1071983720075411622) (lf 7527082324569524437036) (lf 972870989141180458))) (node (node (lf 117110136283283) (lf 14564253833) (lf 1728691) (lf 123159664394326)) (node (lf 14966841503) (lf 8191327264458147414166) (lf 3326241) (lf 137999716368420)) (node (lf 103915728511117) (lf 122609909481630) (lf 3473789) (lf 108861047242764)) (node (lf 991287) (lf 7449894987) (lf 8855355984270085161004) (lf 108863462965296))))))
set_option maxRecDepth 524288 in
private def p17626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e429b45318a7214c2290c5390a4113e629c84f88a9b15742a9454b8aba152a2a0c55d0a8113862c384e08a8b161c2a645198b0e151228ac5150a31131e2c184c68aef160426345758af2131a2b4c577098d159e2bf84c68ac315f426344678ad2119a281c56708cd13862b084668983122c26044bf891620f21e1c48d0785077624881dc83bf12440ef42ed891e0bb21e0c48d07810f2624683c8878b12341e243c7891a0f1a179c48f05e50bbe24782ee85d7123c17542f1891e0bc20edc49103b5078624881e083b312440ec44bd891612f225dc48b097d066e147819a88db129443343ff89de137a1fdc55d0a050cee10e842903090ce618f84a709750bee21482a8834703cc1bf419b822608a408981930de9044e08987130e12044c389870102261c4c459870702be1c0a089c1131166066c0d1815f0e21066e0cd8735022622cc39482fb08021cda17dc15f0e65066e08988b303360ce2101c1110281066e089819b1166082439786e10405081e13983028337044c459815f04121caa0afc2bd1185044e386871b0226081c26484cb08ae11e423687270e3207c40af84470e41057e11386508227081c17d819b022601242ba41138996133c0cd815f02c6044c0c686e7009e1c8a19cc2090e59081e386871f040e1c0219ac32f07350bee1048716840f081c07e8338840f1c3446a818f0e3a0bec3854203840e080c19d833509c20ffc1fd883291ab1c3438b82090e35234e02b804c8e47013415e871c8e171c7c19cc3390e451c0e381870a858309c4160470388021c0a468c1a90099233e00d8038919b014c465c1910099230e0cf88c29193006401f42fb899a132415d837f06f60bec1cd80590099225602281b08e6f225439b48c78336058a462c01b006d1c5602080470355068e0d187148ac715ec2b1846691870f5c22048c1832a11020b0c11302c105e60ca845082c305e40b048bf803a22f6088813c91770d1c166836b067d22e621a88b78992132c22848b5832206aa286c57b0a191bf6029817d0df922ce08c819702c522c60c8814c915f131c2b6857b0af113d627a8520915b0644443488f8b1214ae2bd852a8adf15c42b7473b91362272293c5270a72163228ec57b0a3915d626484cb0ae91c9624f836f09cd1c4e07a888e8e1f068411646ff8372089c106422b80a21bfa0d1c70f08021c4a068c1a3045603440ac87248457068411681a108da11dc02480fb01fe110411583d7060e17c41b881590e751bd623c846d0dea07d2455c2bf06f51bee02786fa91530104446457588b610f2285c5870a1513de2ba84f69067119c26388330ac1229e2c284e6914b120c4378585898e20cc2c248a3904a14ea449c467112614ea37ec019006d1bee00780368c1f10bc30746f581f608b2234c2b706fd08be0cc816281a308bc44e814501a208a40f5870281a308bc44e819d099e133423488a3045208b40f580f701ce1bd40b586fd0df603442c948a3833a1c16078822c88d308a40f58704845f08bc0ce889701f603c423448a1899613242294469822200640a7870508ea11b41ed846902b21bca234c4cb08ea11a4136827f04fa003405c83c100ee050a117c19d045e08b237fc0e1111908be11784cf099606744508185099a11d4236804101f603dc07886ff029e228c007803701ca01d4006826d07b508be0ce88a1112a225c11780fb0e05228e0aa86ea845f0674451822f03d61c140aa86fe9147002c02480fb053a100438448a18232058a44fc1990459227626784cb031206340cc889c91070104441489d8226058a44dc0f11133064c1164895912a03ec3854897833a08b244ac22d033a1c9a115c22b0451224e2c38560912306740fa454f8af6153a0a2c19902bd04fe09f80030289223e03280cc911b005c01b488b8082010c1174889833a221e088814c910b06742adc111029d13ce279855a9107010c1164881892a1394413c827097121fe002800b027921f62c584f189e215241e6487b85760dfa115c47908da07d2114c22b008e08a243cc1a1088201241164877891e094c1b082ea90eb046c08e848090e7122c19384ba89eb13d42b94871813a07d2437c49509cd21b610f808310d712440dd81da90d303fc116804b06f92186430838a90cf122c27484ba90cb045400648638942139a430c51d0af614ca42fc48f059e0c5c1b1808505d915962b284668a3f15c428f485d8916129425e45118a6214e428845298b0e14a242dc0590355216624584ba8a4b161c29245078ae2141a42bc19702b91556271844b0b0a161c2aa45358ade15c429a4855891a0f0426c82ea90a70ad411c829c898313ac2604849909212fa428c413109f12141dd884d898e14fc2b8857c822b045408b848090970adc14e4849894e0dda423c45108b60654422c2bf0099210e03182d890830d74157483f88de11ec180483d894a12fa41dc35d056520e624584c086f3011c087430580ee04bc00642ff860a11c417f437786f201241bb4837827604cc0064835867a131c29488338b0e15da418c56d0a7b15ec29e482f82ea20b626385030aba15fa415c35d09bd20a61a3833e904f15ac412c5870b09208e23d847107c20f6c410c19f02991ad635a86bb061a1b2235ac30f06221ad240fc2150b6d207616882d30019206e1a3836b059a0cf225cc4830971) (ReplayFast.packedGroup 6 0x177a4d9c42b08a126c62748450921f243c22849af8436177215cc2b9009926b6208840f0bf9171e33a83530b5d16f62de89ad0b760d442e349ad86a60d6434b45bd86aa0d3c1ab85bc9357006401c49a9869226a234ec5cf06b21a724d4c66506b216ba4c8c67d132218924d3c3f10c592696219862c934707fc30a49a18572115a4cfc9190781219e43382e6933b12ac1ed401585060054145499b857211024ccc3a1081a0ed642683b4932f068422b48a7873a0f0229ac49f06e2229a1c5c38b0a6a12e24cac0090539264e0028142932307f4323498f85aa00324c6c09d05fd262e03888ec93130414026470986ca15b428e870891cb090c4974893842223921dbc893076d261e12082330781261625681f092ff25fc318498385ae00324c0c2551239220621883ed110125fe10c85b892fb0e944bc497b893a10c42714979894a0f6a4bbc2190b6d190e21784330c8525d616b848092e713b4228497186e21b1a4b7c2d7013e1cda4b6c4ed072d15ce2908573123d25ae131896982720f1a4b3c255050d18f624184870c792596218859e92c7145c2b6891e92c308542d045518aa20ed24afc56d0971239610a85968eef02e414080b48c831034205864087cf0f9c47243cb893a0f2a3b6c7770ed9250e20689429247123c49141b3881606ca47dc19311f52576276845a8983108422d448b8982122a391c35b0e4524be1b2892e91eb103447a491b8816246a0d7c057035d238610f88e091d30f9c47448e7869e239a18dc4eb0635256e199883892b30c5417542ff86420bfa4abc19102a5038e02880e292ab04440a8495388260eca4a8c47d07c1253e23f81f4917b004c45e494d857e252e07f837a9293007404a4947842a16ba4a2c2150b61250e12288f492830d6c176493f80b20e4a457c4ad074a0f6a360c6c1048a1ab243dc2fd10f51606027858090af120411b8827875a00322cfc495104e138a2cac11910ad164610e88ae824f049c2c8812b0b29049e09381290b3d24f60d58423036110ee324864b0616191a21cc439009610ea472c39f11d210c4472493b88320eca49cc36105e1036e06d803891e70d2416582e08ebf23cc1c6474185b21202376c47b05e10f2e21883ca8337066c37642a38ebe0a8c3a049078692241a49bc3a1081a0ed249ac3a5078524ce23d846f06050f8e1cf83b287bf0f8c23783de92631254271492f885200d4159492d883e0f02495c2c905c123b611088ec915f109c09b88af03b124a61d283e0924f0014005881d05dd2496022804308810a56119829488b321d40a6445588aa134422c452f8a9a14ba491c2cf095e1202490c3a10765247e24a84b8923b0e941e0491b885a0e8c2014919849609740064917803600fa203c40f080d07de16181f6865b0cb442c431b86362152233c467122b1484170481b8522206a489c365055d244619482ec921f10ac272490d8956081a3ebc35b06261ca23bbc16f02ce1dda3b6c76d02d61f5a485c3a107692426148833c920f0b2c17144078742056c14884068a1f153428745858b0a1392090c213024113d627a82e2920b15242c5490389e6159a386c70d0ac1240643382e08deb120c37a48ff832e04640a7450b8322156a090c41102b615a4285820a823f047c09084808a6714ac299838a91fb127427248fb80b223e6078804c91ef0164079804c8eb31d640ac875091d3104c47448f587420ee2447c88f067d23ce29b857691e301ac06648ef804200322c6c3ab0a6312b424040f581ea019405041af832206ba0d9c5310b1a14bc2a6842f0806117427141ad8366010c0d647f782b610bc3fb48ed86ca00d407548eb904a138a198c331098123a61cf83b491cf0b2418582e291cb0f3428c853a91c70e2c29b858c91c3020c0ed48df86b60baa46ec4a911b713a425e48d980be031a46bc42f09c9235617588d188f60f022a8c5390aa1230e20f845a915f11f41e348678a4215da42ac4a710b1212628e853d076611841704845826e077a41ec09d0e6f12bc183473583761c7a399c4af03e51cbe12c82f28e5b01641c880f3108d1cae276839a8e530b3c176472783760772391c32305d51c8612f83c68e3f12bc04e81f28e3b12bc04e832106011c6e257809d062e0c0238cc25910a91c5e1d4800c8e23136c26a84508e1b147c171470b87520e9c006470986220b8412182b28e07069c468434386920d0a380c32307211bd645784b88dcf02440f0434385960d0a370c0010279161e26d84dd0551140e1e6854b0a05034e14c829d046620ea016c0d30059160e1af80ea8b03003c01c457f81ea01940634399865e0e4e1cc84d3072515f609f821f027e05040de81da8af7094c154423d847a08ec2404579843e07622bac1bb03b115c615d82788acb03ec026455d832a06aa0c3c0ff030d154e18a82cf10ed061e0d08844822b04540a04183830e136c0c14181803201440c080e381c600da11bc237046a12021c4c4e9107107de2bb8537071107be0f7847303ed0c1604383048917122c42443b7890a0eda1dcc4850771074624481d085cf121c17342e5890e0b92171c48705c50b8624382e0877712141dd43b3890a0eca1dac48507690ce624583388a9315c42b2453f8ae21522284c5710a1114e62b8853e8a2f15ec2ba45138a2e144a282c5170a0913ee28b84fa8a6f)) (q (ReplayFast.packedGroup 6 0x964213891c9177030c45d491186c6244217ac2c905e90b9e1ab82e689eb13d425c4aad895a2a2423e81f8949f0f5c52f4a4182860504513c21d10d50f9e24e83e6937b087c52749af881a29024b5c40d144d15ee1b0857a8b8f26f42e34219843226ba490c42912d51c862068920855b10943904131884e04c2155c2ad09b20aaa555c01310c92aa6139832105152a9e1a58560954b0c8c1ca48e38ada030c4714aa3864a25024d1c3ed134523060ca88f6914f230422841c98ac2147c17189010392090c453883290c70db44314aa1813e07d2534ca6114d12a7e04b81f4937702744dd847f0e65013e238847300dd00ee027803a953b0e9c12883c083fb07f431449c98692272254dc89b02252a6623e846f03e52a5e18e8932952b07c404d822c948b125452243d587aa1202549c2cb05c92a461b48394951f03fc1164a8d8e0a02d2545c23114c12a2625683e082630ea409883c2950f0ea43bc4a13895e284a0d3c18b031a069c0b14a6b827629aa542c2010c452a0e09e8a81822221c24d0c1bb0b1905d60ad81748dc70d241a5866481a31bac06886e292eb05144d047f1895625d23e9c4d501d51de620f83c28ee71354229476f8ede1fc43bc816f0fb11dbe3b7816702e61dca3b7c76f02d61f4a4c3c987052d0516025814494ff220c0c981aa8dd324942ae4145808a06aa068c14501a205ac37446e1800e1b8253ec29d022529ee23f81da89d70104275463d891218f2522c49f148929ae10f8a6a94f30274438873301df06740a740c5818a0394077806e94ef0db43254a6b906e29945354a75895a29842404a7385c20b24538c2010c4d29be100862494db07d4034848094d701ec0ed4a69895e25d2533c3c308fa0762532c1bd037e003244bc0ff112d29860e08a6094c7025c05b4a618386003252fc19f029d297643c811289c7138c24e869294b7089c3294a5993ee18a252bc4af05ae070c2404a5581d603a408280cc94a7026c05b4913806a244a528c09d03dd293e04181e0949b11fc0f8475982160e4a2c5c2270c8d1426284858a8e971d640ac874a949701840318480931304244c449f784021a224d1c4150de9146614989f70c610a4e10089a2842f085c28c40d39082034c149884a949303d405b40e186be094c43b82f305a2292426882b305520384425839294930d7c1cd839101c2212c1554a47815e0a12522c49d0d9d290e085839a94830e84201490f892a16244874a3f89da28d251ec4ad07b928ee197872a936726cc2b44a39865e0a3251bc49f0a4e138a447c49f06e20b3444784e289d701141bf432d895213ac1964a3586be042c19a46b1861e1ac2488c085122128ce2558481104f0eac413457b884215ea518c9d90019278612189e0945f093417845278a4e0bda516c465067d26e603889b882d310bc0b44a2b861226e612182f28e5310344184315862a1ca24ccc24313cd242e210845090e312bc438416d85aa16320b4c3f3083612140b485170ad226642ab8545089a059c513416982d2155c29e854f121605b45134831897220c448548e38a560cfa3afc8e309cd154627489b8894f0b0c3af4171824a07620b4c3a1089a05a40b88551144d0c7e253831e9453102c208840d0c150ee612183b8944f0e84202460f8866183a426c84d1241289625484ba9447094c4f3452f8a5e100a296c52d1401288611e8278943f12144cc4a1d86020c0c15d837a9437090c4964a19833e116250bc1ff0bc5157e2c4855e942b06942264a1385aa1202479c51f11e527fe1478243055123ce47982e2936714a419f48f380e2076a296c52d0a3e23ca2afc49f06de26ca29bc5370abd006e4ff801b01d128461aa86a4863f0c7c25d4a0f84aa0aa2506c5170b12138a4cec3a51339282e139828a941327a433e4a07874a0f124cec2731339281620f893494070d2434b45fb881e10442fd4a01859620a24ffc0e501d2014401d4697868e0d2c34b49fd88be2402298c48d074a14c24fdc24f078d276e4ed863093f308044fbc1fb0ca527d61d383c093e70e8c21684048b3f10bc2cf49f18ca2246c32749ef8936126432441f786a207da4f6c42f12612566167895893d7103c208840b0bfd27a612c89e68bd7104420585ea93cf0d8c04289e586520bca4f1c40f082217b24f0c2c705d507f634481fd0c95277e12c89d2930310944c049dd8696195a475c23f053923a619984be8a3304b442743cb873e23a429d85190795141e24e843106de23aa231c41f07910746283846303a1276e10b85f893b312b41d684808d970dc41b686ca93af0d1c1a6859c93ab20c425c45b3868e16ca4e8c35b13a11a86350868893a7107c48e49c5881a27124e8c4ed0e011a861a985b88b7f1a841a883530b7d273e4e7866906b216ca4e7c35106a616b2350c6a106b217424dfc4ad10ad261e20f89869363107c4d84915922a150a4d7c9af0b2d086610c89be937b0d5c4de49b39366138a4e6c419048a24024e5c433093a138a4e4c2cb1201271e1228848938b10442fa499b82f2266a4e1c35d07211c5e1b784e28b530d3c2d4426387920f0c131871682f305e422d48c19182116a4e0c4ad03e924062438900937f085c2c949bd869e16ca4ddc4af013a0c024dcc4ad097926de49a83df08aa22bc45646c5861a0c4436249ad881a26b24dac411081e) (ReplayFast.packedGroup 6 0x2d4e00980b496a3026449949779106043a08fc47308d611e423f811e92c325dc4b0408980f2022400649bf812e26fa380c35b0e01271e20c89c6905b127441642078956081a38bc49f0e2d05d6208817492130d2c48443cf892e0f3a070c32301c12d261948b48969f06440a74b2989562ca2567c013040528be1b08a2e81a322740684725862e1c924d1c2cf159d24c624b89a289c724c42714467890e119a536c1c314d9069e21181a692c7120c4b1433586ba0cd24ecc1c113b1014602888ce81b7014406d4865803a219247bc19111ed253e238894e936f107c21a8271136d283e1ae8425141d270e27689c290930d44122831110912d36045831496970d3c4fe8b3c8e5f0ca43974b09851e2c2250dc2c708f6286c170438d86a20e324adc14f0a160ea41e144e989d2256a5a4c08904b60bba14dc41505352d061d2892907b6067c5a041238292048a5a3c4870e192d1612482ea9687021405f49b3869a030c4d94b41857e10f24e3c355138d0b9e03982e68dbf10bc21986de967f12ac1814b1b956e021c435482d874610cc1e64177843600ac1ac882d02ed2bbe20e8aee9183095449647659182116a3b1c36105d500a601487630ec906ce1a581b295071b844a44a3183e607d40ce8b1a90ff027443f8b2714c22a0a419c2db106525ee1b4897a945b21ac2ba8087040520c6187883093e71f541ee486f88fa070c0e08867923224b23cbc86f0b1214342958a2d04191e36109859282e7121c433402980521d8c3c681730f2d00f6028803c92d710bc4b5498f82b627ca287c063131d10161b9839284171014287820a90eb06ec1f68a308ddb09ac25782cf091e096c13e8a610de61bb44388875001914ce38581371645005e00b8038840f0c84103433f868e0db4299833e967b0c4437a4b3b800e00040a04b398e160f1214dc2c308950906120829a90571084276882a966f087453281de966b091449d4b3384c224e2598c1bb010e0772597c22101c92cae04e831d0ef605240a58b2d16560b5413a8302965b06ec38f831d0aea08b41cac4d509ba0e52595cb2716492ca61d5827507b52c9e00e801301752c960068077148121161e184db0ae91dee0dd88708eeb09cc4944565910615923b8c21d10890ae6086839882d7067c15c416782d61dec3b881670ee90d06238847f03e506ce14881b3068101ee10e81bf00f621124f9c40b13e52b261298ac89647109c1e346bd88e623822aac55506ae0d4c35e491386920d1c35e48f98852244a3eac47d08de07c20b7c1a111f105ae0b587f502de1f6a0b5c17302d61f523e9c4d30fa52c8608888ee963f0c3c1888672963b065c456818a963721d40a748cb80ae232a58cc19310b50f561e983d90901058e1e883d4823f047c0b14b17857a09e2477c23711dd23ae15b88ea805f088401780ea962b084410985dc96271a1c18886769623089c326478f844e178a3b3c2270c950f3e1cf83ce8ec71d8c0b781670ecd1d8e3b1816b0f1d2c3e33e85b900e618c2586c5ef0be60c442fc473394c21cca585c03903050c06257830096130d941544b05857a2c12583c48d092204440a14b05949e0f5c005827896070c2c33e4b01802e025257fc01f01292bf604b80ba8e8f1d1c0ab875095f7041c1c94af986ae0d6434c4acb84aa2b2a253c351094d0e36161838c83930b240e44af785920c341714af584b2281a395c3230e55234612c88d10e452bce12c89588a5f103c480433d8522103c297833c95e311cc23e83da944b0ccc512495188e625424eac455127a1142131c42504c51bf626e84d509b6095415983c90dfa13021dcc2c708c20ee45264969884a0f02376c07901320c5c05d45d586c2097c37682ac8b93275439045558b9e0d3c2ea438586a60d3c2e4438389860e0c1c285548b670d342d94265884e09944b44aef84360d4c28b4aed872213642284ae980e202745744aeb848a1c82574c32101712b9e100868484df09bc1814395820e0dd41ca484d881a2132460c8c108a11cb64ae872d0e552b9621b804c95c704341cd4ae1895a07e2451c8d7114624da56fc129126d2b76525800c82eb084c0ba48499092257a56dc017007d2b660de81d895af109c09b893495ab109c1e14ad386c2097c1754a6994d20032460c2bf118126fe53089be8e4b0b3c293c4af013a0c0a273c49f0a4e139a01dc2c9093e1c941b7830b0a4d003e007803a90171b644054ad194fa08cc089471b859e1c6a567c7d706b60c4c00f82ea92130b344844acd857e2b0a565c425079129361b182f08fc712440ed84cf09011f3e2388a4c8f971f3c0ac81570f951f3e3e781550fc52b261b082f2958f121c1ab8516958b002405046d9958a0fc41fb83f90db12b1656286dd07de1b6a562c3eb07ea1b7a561c1a108790a5615b8294954b0d6c5524ac1837208321f4c013028604f421383c0856b07ec31441978232065c0a64239856a08e413c43cf87d20f3a55fc19f02a52af604e80bc9577022c0f04ab984e2159255bca65001a01dc0ed4ab585920c342b982e2950306ec5408a789343121437a845d0769241648284e687db12444d043cb87da0f2a43ec4dd05d9140e1978758866f085428b4205892a10bc1d1887d11ae27b424183cd0a8e153c48d8405040a0cdc28145118a220cfa559c87502a12ac60cb804c955f))) (q (q (ReplayFast.packedGroup 6 0x444009823304fe02cc1c380db13a601ac52083bd90422bc21c3c111169e297c22a42c5895a07a2119c02d0222004c1418a4f08aa142c45680db13a609b459241ed81120bba0f4c1bb03e5079633f830d0ce9061e24c883082d7081c16a8982820719340ff868e81bb168c0ff85b881b7004c0a183a507d1032611f83ec80df11ec037406b82c6076c26d891c80cb10a441d402d805a0a0413e8013160e04440358065169e25540a780ef14be1154512804700961b6456883bd04960efc12c891914ae298406d80af03e6013c3d3810108aa037406440db822200b40328955144a297c5a784550db2246400983bd160e03bc0a7804b15a2295c12c804700d60a0413e80db02d6040c3d6416b8ffe111440940db95a2295c5128455050209f406d406580d60a04088801300ca05ac1258255123229840c3858100ea052c25681f30e0a02e20eac34906b21a6a0c3c18700ca05ac0888281004e01ac256801304fa037c125891914c2075409e83bf03ca07cc44d88c703110796009811100ca09f40b5824b14c22464035828101721c1c031418780ca05ac0888281004e01ac256801304fa037c125891914c2075409e83d1160e135426784dd04421a740c381f283ab21b458d807703e6135426e81878172061c1c880f1021d05ae009827d00ca037c1e884ad00d62c1c08882030286290410e81d50e0e165a06fc4ad022222bc1ed820302860eac10e8b1a80cb09f40098111029a067c032882712f205aa032c01300ca080c08880de82d709f4088814d033e2bc4032816b0026080c03588ad005a0794035827d0f490796009845504fa0a044118b3f0096011c06f800d0492036a0b5c013015e058a06dc0db02061e9a06fc013028608740048ab680cb09f40358281022205340cf88ad005a0ef448c83db00ca1e9c13e897d08aa037c25b869481bf1124221880281bb01d4027837f0eb21a943e080dd01be0ffa081c16b0d490196035806500ee07b2032c065009d036e22484430f3d01ae016828104fa044400980a500d6036c456814d12aa067c22a8af10206058a0b5c37f0731058e0888203028608740ed4103877a0f6c24981030ca61a540dc8a5b11ae14240f2410387f203b60ff865081b7290404b891880d712fc512895480cb044400981630286246403583bd03d20194140827d160e009c05c81ed01b623fc0a78a5f0096040c3cc87af08021eaa06dc0ed04aa036c25688af105207cc0b58a9b113907b61408955097e14620b1c1e904fa0444009821d026e29040b141e9917a019414081e9017221b407680c883d3044456788bd0026092c532814d008e238406441658d1a0fdc34a406584fa044400980651232080c0a1821d10d6058e0ed814d12aa067c57841038466095414b402d8f8e09f41408013160e204440a87890f5202a43e28387020613f427f84f70a2a058c02b88b502fa0594016877e82c7111c0f681e90e72044440082c5102e297c0b180691641111e08888ad029a20040cf8817058b111c1624829849624640368a7480c7018c03b853102851f1e13e80a50f511f0e43584db07811cb61cd80f307211c3617488428da30d5418689308d4b1ad436b86d106161b0a2e9c5d30b860d4c352440386e218fa152c2a5053e100a34ec01115b9189643582288c2b1a741ab83550b89165e24081db00c623ba15bc427112204c448c40cd856e2654066458f88e611f41ee4523855e2314154450d881a104430644fb883610642f6449b89aa136c502817b08b50ff626e84d509b60cbc396434395a611ec156433f86522b2218ac3090171035e06b84d50672163a106c4851099078e286852b041a119441441838f8e15b206bc20101ad05ce190809d0172248c00382d700c2081c53c411d881e05ca06bc33f0306087411089d703c61374267820f064218a40618343023a189418a851b0a4614a427d8a0101ae0da4080871d05ae248a1a1c33f043a030c0c186290442275c25881e30906083c30a849b0372165c4c882cb06220c54386851b0a5213841fe83428b2f087419f80c3030608844eb848309ba083c2a98af30c4618ac20c84c70a261f0a18ac311120d0476167831512b22d2412488f70112298408e8870867f0874110859683c7060c110821d04022b0419f81e30b2d0cfe2588a59062229ba0f1c33f02022ba40f1433f958208740c182010c52189406182cb067d078e10e820103c61852560c4dd00e20c520f1c21d03c60a4a3cbc36d0f2d2ac60f78997845a064c4cb4a8b84e61c92448c891078125262578ab09247027405c8abd0022025247bc7251516248a448c70b02720f2242ac131133d14461ab80c305961444560479781860d343cb4183872a135426e831d07220e6c1b9810d10aa22440c1809d095e02ec47b894915630c0c4d1c341033a253a4a4c26b013a009426b48f7821a0132448c09d021a0c744d18b570e4a08c402684d794c222420c1c221043a135c44d822d113e067443881c3160225240c144d7813a088410e84d7099e2a645288a5715622c044a488f70305215610e84d5063a215428c4395863a0e52448c4af11221cca5acc2270b452d5e16788de8f8f147448347c38dfe1852037c06f104d174e1a883590ba516761a7859c8f831f0c3e084450f8d1f0e22484430f85122624384890c492d5623e81c3133d) (ReplayFast.packedGroup 6 0x12b40b28093091e00540dd808b0652289c393886b1676133c26e879b05da0bcc4778b2108f20f7c037c1f1129e10dc2b24017960a0a1a00ac09302ca2a2c00a801701fe1ac407f816b04c1005e00a80930652059454580fd002e052458281eb02de0a0c0788249011202e200bc1650126005407e8437086a0ca400b858f05162a244a88827004e025c03c806f0099005e0b28093002a0ca4247826d02de010407888530af6090413e8a5301120214174801713b2066c0684241812605bc04d826d065212b414680250a1105be0b28093002a1e9c07ec329095a22dc0b782410082115449e845109a61e6c07e847907a50906194816f116e12b422a824104c30ca40b78455116e123c25683df07ba23ec469847b075a0eac1468b49137e022405b416f895a052c0c983dd08a61e6a00ac09302ca2a2c00a8261086a05bc1bf426184c205ac0b7c0f307b20dda0b5c14b05710056049832902ca2a2c0b784350e06026c160801505062ab41248ad102920f440b5470382ca024c545816f086a10dc194848f009a009c145828d04da2c14160825b15a21f3c4df458f8652009412d8288858309b45828ae108fe2d24530416f81260ca42568165116e05bc0a581490582010422a893d08a2134c3cd80fd07a70f6c136816a858305bc0a588b7065212b422a824187a60f6c141828b04a6234c12082c087a705240a5826d04e20f4c0448703119a234c0b5813f04b6008a0b7c4ad07ba163c23d81f91692025c413416b891e207453a40fd84b60a3400882f2812705940b5816f012603f407f86b101fa03fc1bf82710f2e0f7a07ec1bb095a07a40f880fd0f3e0dfc21a87968d6310d41bf42b986fe1e641bb4261895a27ca0b7c16502d612b404987a302961e7c3cb84350d62220c25680930f46052c0b2816b0f3e1e5c21a86b1044a125421584e50b12147441281eb057221b4241816f06f201c42e3826115ee251c2b4840d0ced1ac60f4809b009a009c1438ad10d611e8e0b28093037612b40f881f50f4603ec3d3c43704590de61bc87268f4b00b414347a3895a0f7438883ad07562c6a3cbc149095a0f6c1d587968f3f05241368b050f2d1ac604b81bb09220a1c1458b21014e1c9a049c20101250f561a7836f090615a417ac52505e90b0621a82c0857313b419782b885b309b416c83d485730ae421a8aec85fb1ac435b42b989da0cbc15c8aed15f62b920b5c4ad04e602741908739131a081c49982d705fa2a244a688ab02921cd4079816b004a294c144808115fd1e76525886a8ee7136c3b9426187ee1a02049c3f70c5501fe049807e849b0d8413082ed05d60934044426186c20b4440e808904c20bca3cdc3ad08f60eac04482ec8f3313b402289d485fb11ec17e83da8f2f1c4458d40f79312020405a406f81ee01ba183c47b07a60c1a3c5c4ed12151e2608380bc8eff13b4210873f93861d942c0445389b2134c22943df886a09c41ef468d94c207c22cec3570b390fce13984af013a0c84103898d12660d044a683da82cb1a341f981648197042c5a1405f80be032a0b2c4b102c901ae04f806a8e730274103827308f62634544837506e6052c026802715511cae20e817680ff01fc006471989d60ae2383c1c3153d1b9e20a8aa68d1b0fe434644a7882a129a21ec4ad07ba2a24138843c8ba30e141ab85d08d4b08740dd8a27060a076233fc4d905d5173616a8a3283c70854113886306da030c0f1858886270c4c5ab4597842a1e5a2c0c4ed06ba0e6a29bc35f0216145607287130171144610f86e686f300b405a42a781161c9a151c04306f10a7e151829f054e1cfa284ca6103e9124e1108492831706140c5805380a606c227fc363064a290a27ec125143d11761f984c5048a12fc22e845f122a254a27bc08311d910061aa82450802117422f8915127512fe4e3895e806f148c01b80051095124e214803503150a6e09281dc831f14dc14d405980b2063c0d84479829228f206ac0d50de9112e09b842714cd112629488ba86770cec5854447842a1442222c1df088711fc4a0440388fe0bc20c6c221006a10a40c64401883221221ffc091043e29ec52643ed86b60e421f4c40b085a112a1ecc35b0e550f5e23e847308f211fc1f08a1915e106660cc811e864f0964193885909a2134c46a43bf895221ca152c2a508950ef62378471064e1c621c3c3a902220f0a181c31d15f509fe1b6840284670d6c16c41d58a0a05d2035c4af060624cc23b847f00d5074e1b8868481bf121424386be81b707542e640a186460d6c179406b942629a2033c64903fe1a12016c02d0222004c06f80a50466036c03580670376074c0a68ab7008e067c59480a084670294088801312aa025c520870b04fd037e01681110466037c5a7895511fe053c0778a5f144a011c1c380b315320fa443688d9077a1ecc0ac879e877b0ef43d1879b04121e2a1dec6df077a12dc3ce438781be255408880ef005a004c1c38a40877b111434883f10d290e1e54c827f8f860fa206fc02d0222004c06d838701be02bc0358af103cf09b453240df805a09fc1418111005a036c06f82c500260534025827f160e0f641e9826d14fa1a7405c40df870e044401680db002622240f3806b03ae037c1368ab6870f09fc01683d7050509fe088802d01b6004c13f80b300d606ec1de4233805a)) (q (ReplayFast.packedGroup 6 0x9d4532429d883e0a72174c259035d0b0600780ea8573093c4b4406d91fe01b2034c06903e509fe2ce859b06a618e213bc47d146106be1e283c908f60e9c1d484d901120bc20cdc84500ee1c2a0cac30d0d0505ae207866e80df05ac35183550d71016e02d86bb06a21a6a02dc34f1421006e40e8276802b01bc02d8015074a12b40ca81bb003601bc42281330276066c26584d109b2136c29881db156e08ec5a08397016302c41c8419b832a00541d28845027604cc256801b07820cbc15c83df00ee2bf20cac3f900de05fe100862e82fb24d426c84d1140e0e6c0bf839682bb02944a7401b80de006c02d413d878a0f2423d867e81ef0e9c1d4807e81e3109c42a40b582720ba41e0406d829e06440c2405b87f20fc4348401b80de005400d825901ee0ca4146401b80de00540cd80f100b60974125824313020e94256848d016a0a0413e83df12520f0c56a88450292052c0d784090996136426d815d001e003453a869d0ede01b450182c700360fe44b089010c0903c61fc86b4816b005402d825d0496298403780b501e103f6383883681e312b449483a507ba09c45618984816b005402d825d0496052400680970dca02d456b84ad002a0e94246805b04ba092c0068a4b14ea260450180970eee0b041a040b5895a00541d2848d00b609741258149001a025c3728a4b01fa04f405a82c501e20de207ec015074a01bc0cd884506ee080413f80fc80b701bc00a80f7051a0c2402d40f7874a0f142568025005a24a41ee827104da2b0c346405b802a0e9403784ad00b60f7421e81950e95016e00a83a5078a05241e0842709b60a1c1368b1b027a00640a58271051a01bc07b809b015601340d6805a81ef0a1c00a83a50782109c1e284db04da052458d806f033604f40a58271130203dc10c817c83370e942568273125205240cd8919168225ba0cdc7a5078905fe13d8b4082fb12cc1ea40b5906e21b404b807703d225dc05a406f802a066c15b80090d4a01bc00a841f12e6066c15b800906320c0458b832f0506090c04b895d09da05e44ad817d11a212dc53781ef150a08941aa817e86330054037819b056e21bc2568a05074a005424684b7065e0f6a180c4ed083e0c6416b809f06020dce1b988a68337005420f819b00de0b864b9895d09da05e449281aa8337005420f806f12ba13b40bc81ab00ae216c0cd848d123a12b450283a5049620dc15784eb072e133426e879c855f0c64505419b802a107c037897309da05e44ae886f0356216c0a28057124a13b420f8981123a12b4502825d04961b8409e8987070e066c494853104e609ec119839a84ef0224551417f921e14745394107820e02d20bec4ed083e12343c584c102fa266c4208a5d02fe20aa0bec78b091a274c50284350936093c415817d14f901be00a806f04ee107c43682e1027604cc174892d1232025c03b82ae85c30f0c59882e88573246438583c084ef0f4400a89e907a2005425882b900de138c13b8565056e01d404b813908aa14bc20f8a6f14b229c4174836d059224b4121877705c20404430456588aa12542b283d5896229bc52c8a7107aa08044da452f8a5e0fc40b545658422269a297c56506aa0fc43514509813e28c21e8c015083e0f4414ec25906520a721e8c06f07a209dc22ac4550a5e0c3c2b2445586220c341f886c684ef01bc13b801487a301bc00a83d104ee012402582b9045a142422a892c8a130ea40a787d484ef21bc20f827689c70054037841f07920f0c12e82e884df0c8413743d187a2005415c806f10de107c13b845584861152157c777055e0a8c2844455892a16f42588a6f150a2964538840f07aa24ac1b782110a36269441284e287a300541e882b7012e01bc20f828907810f461e8824308a915961f886b88a5f0fc435945098eee139e38281ee88ab005415c821914de16f4165852f15090f460378015083e21bc13b848d0782118c23d847508de0e9c3708a2115560a1a174c289012e1c2a037c015074a10dc20f891d04962814256806f106e01dc04b87770e0a07a2037c015074a10dc20f891d095a28141ef89b705d20f444c4845310aa12dc037419b8992066c461406f802a107c48e84ad140a0f7c43786f100de14c2229c07514c510de256843702960f72037c015083e247412e89b7074a2814256886f027a0e1c037847887a312dc1e843df84fa00b449441e5963e07921e8c015083e21bc256848d074a0f4442a82e9140a0f6e04b81f5005a0f4e3788a4b01750f4600a82e913be281420f891d04ba12b4437813d15060e1c494827d095a07c405f8b190e950ba600a89df083e24741d284ad057221bc2468309050209ec49481491232025c3728a4b140607cc3bb82c1844a0404258849514b20db43af42b991820e9c237847508f60954565848d05720a34016870715550ae64608acb1302107c144832111820ea41d3898104aa025c056800d0557259c00c8239055506264d58188855f053c01682a301690a7654e83c108f60ea40f6428988fa11bc0fa81f3070e03ba13bca79070e21c20bec41f0992133414e899711860abc0be871484c3245c007828c84830d542e0416f805a0a220b5c34f06a21a620b2c2c906de139a00ac01507ee0fc434540ff842a1e32002c00b000a050207ec1570e91024e21a827707b501e621a83da802b) (ReplayFast.packedGroup 6 0x1fc05e809306a223840df8248817b03dc28c407f812207fc0fe807f08c2144203fc0e900fe0d241b2407f83fa03a404881ff00f2042404589ef05a2111405e872900fe0a6a0fec0e9012207fc258835103fa0d4c51185a281d302440ff829301d203dc2888091052603a40ef81ff0a5601e42f1841112c5077e10e81de81d307fc03c848301d213040bb85610a720de449b81ff0252178a1b2c1ff0c8d03a60ff864b03fe0244149840700f203a4323821d06221934082c40d143e1bd4092845f03c201c45a340e98b52087401a808306ca23b447080e9020a23c2203c29308c2024208ec4110bc502460ff840703fe13fc288807903fe15f404885a512c502460ff809109fe15f4149821d026e16440f0824300e2160432e811d0cad16062c8824303fe01e43228647081e17422bec09103fe0a4c295c5a90b0e05da288c64b0622191a27fc09109fb098c149409183fe0244203c34713b902460ff807909fe07fc03c8293012216a425884fd080d100e0458a1f041a04941218abb03ba13742014407890613dc2b3854d0c8a193420385e289fb087455d84fd020513fe32586450c9a1004323409183fe01e432280910c9913de206840f0cb1024632584010c8e217c32489ef061e024207bc08b01ed1186045833e87670ecc23082e4849f0c3425f4037884200da0efc137021a021c03b8533049e0632086c1370852077c086847d13f5043609b81df166e11f4490410986c22d32017c109005d00de18e835d0b02270c086803701a502de18e810b06be020c10f858301ca003c38980b6896f103c55344698dea1a5c24185170b860d543344023804a008a03dc10b0106087c07280f500f506a608584f681d70d6c192808b0216087c07580e50352003c524444581160b4403f88e087ff1094197898104aa283c41d82390df60a12177c4b70c6e0c3c31c4171881a05c416489450b3105c61d0853d0ac624dc0da817085a708e4142425b8596096a12fc3a10766278427040f784be03dc16882d31271098e045832904b20bbc49382d30b1d092615c883704c501ee041835f0216087c07280eb065e01ec05b800f141e0e6407cc0f908d106f626a84fe83530284124812f088901ee09b807b0ee211f40de8919164502464af89e7048614f42958721144627a4335868710361a02046c08d0121063653281d880b3063402c8492811b0ffc128808c80fb023c03e870a8123144404883ff004215f208fc423008606a408f81848c6704ac09485dc87d3170c33442a192360a841f445e5881e196a2eac44b0a2e1696208840f0bc9161e03d82b688f31c8c26a858711d61c02156c34d154e169207bc2ad01ee175203fc47f00fd032e19280ca860f11bc183440186221002102c40b0409098e15c8262875b0eb423c430386ea0c0a302c2350e190ae61d382b881bf120c06f42d185a228ba2f4c34f0e1117461888b4a8b9712ac5954143964a050a2e1c34f167917062488874867b0d2c19e43f1837629e2102c3f104090236535808c8b7f168c10d85e28b5717c410d85b08b5308542d145a78bde086c2d7459d842a16b20cac1950cf5166e1a685aa80ff06f403f8b3314c916663398ac70b61096e16686728493096c124807f103a2a8a2c7c2f309ba07822bdc2d100fd15960428363165d14be10a85b489c710f4410899c87f3134426a818487af022c3eb4301859a0dc44d941e78922079a03cc3f900f2005407641e783ce0f5a120c30115f20902178c2f10b360d542cc42f186ae0d6431940db85e2036a266c07315ed12de188830d0c7d02f633183530b55017605f805d017912ce12d801d05e5022640e832905da0ca45a2808883470a2c146826d04cd01e600a807903460a4c235c2b7043a04dc1ed807703bd119623583d688ab0d2432f42fd8d8a0bf21fbc36d12e10f6e23e81bd037e219a1c3c6e912e50c0657c85ca82430e1c2da407980f200540ff83f10c9d01e603c812106020f56048821f07fe076c12d824914c9048603c8a3f03462604501812086a326441a781fc811b087c2bc81e1011a2992090c0790602087c09089d3140a092c5354121896604820bbc2130bc504860ff801509060f6c1ea84c10242084c2b08465036a12dc47940dd8b460d5c323409386a219741a985a680f3024c1a2830101ba277c0bb83f7064601e21fbc3f70b7d05de210845481bb024c00a81a3130207fc2254093802a12c406e80930436285a049c4830346277c4c089d3048612dc1808a05002a12c4049806709c6162406e89ef024a133421584e502b205da271c51d0a2e24ac2fd417789061e3c0ff841102ee1912266c301034628144e9824b04ba04cc20f845109aa2ada260c411081a17a203cc08b00f112ce00a83f71621068e00a84b107ee040a03cc4ed07b227441ad872d15461f5c0d1887b08e211ec03c449b88420d8422ac2530af60acc37d8853050d112e225865506b2169a225c35706aa169221ec4ab0ee910d633583590b690e161c285d10d6d0f6e00a83f70bd10f5600a83f70cbd0f4610e844a835f04940d7418983120612169c2d3106d0e6e33783590b6d0e5e43e81da870f086c2fa43798962040a178c35706aa170a049ca050266274c01083a5091a12ac178809304522b4424082d711dd0d461ab85a88633209c1ee4301802a0a4a178c49107ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c03a8097018a0612011c0310102008a0c5c18b00d907b6197810b04ba027456a8a970e1609f4229413d862e04f20d3c8930de9036e17480da823f080431640dd859e0c5c0f640db89ee03740b580db135201e4102889312c5037627b80db00f214ac0fc40db81b613dc4d4803700f2120c44980dd02d6145c4b18309096a139206ec0d7084e123454381a705ce08bc08f80dc89cb16242a384e482d7102c0b543878906145c2b689fd09710b9e5438a7883f308142b94185830a07e2117c0d700da12bc04787d501f606161178899030903764678b2281b713dc10c80370906036c2de80dd13d60b9c18484950ace15a42a5882503ca13dc03c84e485cf01e427b80db01ba27ac2de821912c5037606d85bd006e13dc03c877908c62a1c12180dd092a081410c84b90ada147437a85fb136a24ac17385b081bb11f453c40db89ee037410280dd00f213dc01b8219070e27ac25a832f0906036c2bec5670ad2152c41284e58afa089427282010c8515f64dd8369105a27b434840dd870e27ac27b821900f2125406e4387883e0e1c2624573935201f22a6c2010bb90816537830d14e101f65378a710ae624aa037c47b00fa293202dc05b040a01ba13bc09d133a09cc56682fe811f11ec23a827680030d8c000808f14a90bc610082f084830b3c18b84af013a2872070c495090616140708241114903862e9843101c1144610085108a67109c49a45118a22178420e86348a57090c2314515865207b2288c415082e177a0c5c8ff028e062a0c9c1930361048e0a4812313821f3c04d889e89ef13dc01b424187ee10c407140db8482081406d44ff8276112a27ec6fb04562af227bc72703372cc40cd4115800a210c08a44e180422792269c4d503b504562488114898b107c4ae44c189b6115a25bc4b707de1abc0158612896f1ab4015861088bf117c34a44ab85221aaa23cc077010e00320c4c1b1031111a6148867088bf06942fc445d87ea1a521a5c34d0696171222ac15112aa2b6211cc2390505112e099870b10cd0a5e4ba8296871b0fbc2ec418f831e0e32222c2150b71110e2ed83530dad101e0bb839f0d2504f612c813c88071b3435f88e70da5037624186f509720d242b780dc87d308dc3a043e1938a1bd2169c4830aee1bd4290845f092e0b4a058c0b112d90ed643e886a85c7169c18685aa85a7171c171867885530b4c154439d88d215b21b2c3e90cc90d4620c84c68437086c2fc434586aa27320dfc1bf103d0c563fc82df0f0d06fe4a381bf0a5d047608e861308261832183c32f09ba13545714301873a05da176c15b0c190b8635e84ba85b7089c3244285846e0a12168c947061a2512156c41308321aba14dc413083219ba138c349069a173a049c349012506a6192808b0351092619582ed09a6216210dc21b0b7107f620d84130bed077e36a836f0d9d06fe22e859c8353110c0ed4177890a0ed20b8c04d04e20a2a0b7c26d046e05bc1f04109860e04220b4c169082e105420985fc82d305a4305841d0d5105a620c841b0bfd047620b841b0db904363a2875b04121d4a084c7f10b9a0032082c371106903de1d2853109960f02076c377103103ae10a8300803f007c01081e081c70db407140e9959a0e4a072c15b0c0d038e1b886c881c30d2c1a386a281bb131425b834d0b7502f605e8676819b0d6c46f84ed13a20a0c396887a817b0c3434040b786960d342d64093869a16ba048c53d0a9e1c844ff89ae80ff094c23c407b8b1a209c53a403989320c3c37a4037806e07fc049807b01b900de03f8293012200dc212807b03fe00e4241898104aa283c41d828f016e16fc2f585670a9a27c205bc21d021a00cc03b8532812307fc01c809100f60a4c049803700f2120c07683d10b7e17542ab842f089a06942f1407b80f601fc01b82930b0e087c05b810b01060d7c0728a0f06060334281403980fe00dc03d8039083e0c7417084ab13a628141ef8a0a807301fc1498037147e087409b81df150e07840ec8087007101ee049803700fe07fc14980bd00f6112c1ff81df089502f604981ff00f201ec4f780bd0b7e047408440bd85260f4401b4039823e00e40d3407b852600dc03f835f00f5024e27e80368123102c2f2403780fe0a4c01b809303fe024406e831d0106087c29b409383fe01fc01b8293012203740ff807f006e0a4c04884550526087c03f807913de03a2048c3450986131403c8483064a022c17982430122166c3908539067e0ab2048c3d701c203aa01bc1ff0c9a01fc05e8293012207fc03c840d074203dc1068a1f048604944de8093020a00dc0b480e3036a125424188330de9038e0ec81dd09b61354043883b01c60cd20b4c5e702d21982082ca1f024a0834241840d0ad20e8410e81d9036a191c08282db096a1382049c07901ee120c20685670a8202440ff809281ef02f4149807f03fe083c2d4831d02160d7c0418514817b12c408180f7052627bc04881ff00f2103405e81098dea191c1868648817b27bc03f81ff00f2120c10780bd0c8e19240b8830d12bd03de0ff864d03fe13dc14989ef012201fc03c848301ee159c2a0809281ef083c2d480e982160d7c04189bd01ca049407a83150e5102f60d48176812719145758646812301fc03c829301162a8c23f81db041e12c4201810280ff07fc258809101d2) (ReplayFast.packedGroup 6 0x1163cd84ad059e12cc0a18a61075a05240fa81f11512068455c4031802a29c424c84b114b20c3c25c856b0a4a15b428e8031008a061c537820100b2262c4734045865221dc16382f88063005453884990962296418784b90ada14f40368379008a00c4011406d875e062403f831d04fe035c211806d10f225ca06bc11f092e0e7c1d7818900fe0c7413f8015096205cc42f80d714de07b459a853d09c905ce18e809d004610a42a9803300da05cc19e870480ff062403f8a3f023e0e7c0c4807f01cf13b42118015065e1cfc07340f98eca270a073c4b103da008c05b8419024a224c0bb407f94e2062403f810b06be0884197818b006a039c3ac80f911f1062e0c4832f0442005425881ed049e29bc0aec0850a6d01fe5388495031200540ae842906ba01fc1028a6f05920192050c23905f501fe0198429065e094c0cc80a100fe051c2ad818a82bb0cbc5388015096207b4011829b049e0494537835b0966022408880a10486047c1e589610736213a050c7230142057414641c18ec60574179419986b602220c4c015096206240e0885f14b20de45378429006a0c4448f85e9058e0c843b0852704fa24ba06bc42901ae124c036818b033221c20e0c18905760902036c0d70e3e29440e0806c857712c452c855314de0c440df8015064205cc08082a3092a0e2c1b487051375090600a83af06f2008c18b827e838f008c38d872505760c5c120894b01e629440168abc831300542588a5914e20c3c24a84b90ad6209438b8433023d00c64cc8720800300c400040cd94be142c22b4091824a022c04882d11352287a048c4950e51019625884b914de12fc0f6856d090a0ebc0c483a101221ca42b18961038e03344b140338066095c0324305910a07d214cc49503ca1ca213fc09d059e2c9c3998a61110a21c2100c1bf05de00542588a7114b2126425c856d0a3a0c9c4b1836f0b3e25820dfc20104fd06261008640822708943e740458962049400a836d06f221b427785bd008a10240f283af037e2682022ca2700ee087409a886d03761244182882704da0d9c26f8387029622cc0c4804511060a640894387895a27040f883e501361c3a1bcc4b103da29642008a6e86db061c0458a26830f12c4092801514e2061c52c402f86c602140174091885e02421b2c04700921102083c09b020d0d061168340867b135c1358948830b07940c243278b8e104c31785b70d06133433d4323868e19d20e8c56103a205da177c20105dd0b3e0058992819b16841ab863a8103121420d812d105d01e612983230199008e01180810cd601e401180810a5d01e60118081059e103c03c843506f20c4e00a8963054e02f203cc2cf00f2020401184b1054e040a03cc023010210d41678495006e01e420783130dea083c2ba431384be2c4a167c0230102096e100862a8103020410780370aea224c04040c586e20312127c499049d020601b825b054e26a412d803701020a9c3938071002a0b3c174c667156a1992167c25b006e02041538575043a0054011825f092a26b41b2425b81022a120fcc183123d020604089cf010200dc00a81f90aea1c9c153821d15b6096c0f2841912c5096e39380710aea08741538419002a120c39a877b14fe06742ca8a8f0a2e15842a3851f131a1c7413982c7079e08340b3860283f3020420c8037002a12c40fc825b13ee00e4538425b8c5200e431341f98906106428b8547006e00544b18309013a07e416783cf121a047a0fcc081083200dc00a8a6f048a07e2040c03701020a9c4d480370102097c20c84830ac2147c29c80150e4e01c42ba821d04b6083416ccadf0bdd097e39a8b2d033a1dea106c24505c9020605b82d906b6125420c8037002a120c4b185170ac215a418485570a7215141d0820d143e097c0408243038e033431742d9806e10644d480150906158429c8aeb14dd09de13b8312859b0e7c2784215859a0852093c32f02e103563ee87c90f02035409341e78376079a152c3bd064d018e13982d880c30184031428986da29620fbc41503ed09de3768724845f0e941444215842a26ca0c3c40d030d07b6542867082d707045aa40db834a1caa062c2cd0679020621782a48047008c299805a80fb13ac49f405b80462bd401b802309ee2814288805b095a01e4503807d04862c540fc407d940a042c0be405b8046281c0118a0513d613dc10c803700f2090c4d48a6f00b608141c3405b813a092c12e82770e65008e01180db00b601bc1e2405b84b2008e011805b006e13dc2468205095e027404783c48047016c06d803708c601f421382211646008c0c5846f0e0e1c2a03ec4f700f2016c231816b14de2c5448f89630ada0d542a780c50cdd016e02d80db03da0884213803709ee092c12e822f03160ba4102405b806e036c0f6822f04ba092c1108427048613dc03c808100b6062c03e82e994c221c2040c03701b607b4117807909ee020412186e300f908be11084270ef22a1c237891900da1c1a0fcc4b114de174452c41ed83da13dc0fc8b15096a0c2427b89e3006e01e410284830dc615f20fcc4f7162a278c03c86e312c507b627b89e3006e2a1c58a81ed140607e43bc847d14f207920fcc07912c507b651f80da830b0e7425c40c58bda263c33640818442109c1af81ed03162c8c1d4846f08fa11ec11084270046)) (q (ReplayFast.packedGroup 6 0xc0203cc14b03d62a32036c1410406270407d822d03420eb2032c0010376289400e845f035a011425682c503e215fc2ca87f50ffa08243de4045875e00d4092801d144a047410d84070402110a01ac1ad003a289422f83af023a00040dd8491090a15d439384db099e137401a8045110621a44468077166203542e0800d0c0a08fc36582b1100a0a440494045895a0004512801d037607c40f985950afe0ddc36587f30ff608243dd403580021c9c00e8a25006a220c446808b035a0ebc22f88691016077c10d85550f96089447f81670c1e061a01aca25003a000439381ad08be00d42ca87ca806b1ff43fa82090f7a23640238049087e009e36f880e8003007451286310002289400e8027147e1a541fa8a25003a00040138a3f0d2a104c02280650cfa00d40f68355048a04b404881cb039a1a4c1dd87390a862b9c29082c9041900d61978429006a034c3ac4065947e1a540858a2310be15940f68ae701820dc40d94045944a00740008a3f03a100be0de806c804f0004512801d090a25fc2dc8027065e00bc211877f03da0d2c20c8aa70a3e05bc33e8073048a2a4a017ca25005e00c600e845c805f00041978027003a28942dc897f005e19f41ab812d03da0d7421480310d2a13b407c8a3a80630d5c0398413025600c2017c027003a2894000802f0d2a13b4211815c805f00041ad832f003a28942dc897f090a104c01781ed06b204ac01889b910a100be1ad832f04a6154c43b82fb15ce0b1c147834d0209009e00e8a250b7200041d7813f025617e4022832f004e1dfc13081ed005605643b587690e7a1c540a288ca804f17e420d85b912fe00bc20d835b00f2009c1ac81ec808b0074512869507ea07f2017c67d00e60d5c0324001944a000400e863080032894107801d042e0074512821114b203ac10783af15ce127c04083eb0d2606dc00089130cfa0b24185834503da24bc12189010762119a000c22106c600bc4888329008a000423d847f02462072040ca2515ce127c00e821101d6083c242812b0bf2106c0ac81b7074205d40ad8501010214e42a48913010a0ee2075c20f144a0074075821787d60fcc34940eb944a00742dc848515ce1034075421587e61b62107ca25003a18c45128a59042204ac1a38a1e840308041a981990bb108060cc86d483fb289400e81d1875e04fc09581ad08be1f6a096c4190259071e0dd830503d104b6122812c838723a4316419988260fd424e8431059a1564226815507cd062e3bd833909aa28b20c4c1bb077e022c2694187890a0ebc28685170b1223f2072c0e512d61b0a0b9c1c3154105be276815d87b21d944e84143946a09c2096c485109e15840e785390a3e0eca076c4a308620dbc50640d781361e22049c69f0d4e17141b58214811b1a7c35388bb0b89009e0968027137200c2032c12d006312140e840278836085a00ec031003a0ebc01387350ef60674516822d072a007401380310e6a0894436808d00ca106c2c985970be5019643685c70ef60ebc516859509621cd453f819d045a083c04e801500ca258c3938b0d1152059a032c3af024a035c1014027803a00c4046801500ca009c10c80930c66153420d8177073e03b2013c06500620c7404e810b080a2af405c8011004e0cf4181804c81db1ce408f4065803a00c40468a6f096229641a78311002a18cc2a6841b00c9039e1a4832281af26841848b2681972c544b1408d8aa6217c00a8277038d00c6046849510da007400a80310196130c20d85ef0be2164c164830d09720dc447140cb811a00c424a886d003a005424280cb05c6024c2b3854105b20c3456f85f08197007400a84b90ada024c06540d580f6209c09140cb8e52121409483370b2500c604684610061023600a801d011a081453884990c661ca2046c031003a023424d801d011a0864018801509620ebc0fe813f14e21264194833f04a60a3437d80af01aa0c3c52c833509a220ea046ca230063007400a8031011a21b44d48023024a125439482e3143d02862d785ef01b61992046c031002a0232048c3e30a7620944bd8502811b12c453881ed049e29ba032cb15134100c600e83af091e00c4192835b00ca06ec153808b03522cec55182f309aa133c2388b210e5a07d40f88a7f045a012c1bf8089954a02a43a54065806200741d7806500da04fc011406d86b6042c04282c101950196018801d037a088a018c01d002a00c40dd808d092a0a9c045812501fe076c26e85b309f61bd4515884e806312c400e8015075e04fc01189e714b229c41218499061e172200ec06d006208742ba812f144e00740dd8491002a01dc3528065011201661ae832f048e01640504089802a00c4513821d0aea04bc032886d01210166256882704da05bc02c8a8880ff12b40b7406d8062289c045821d0aea04bc09280150532019603b801d03761244540877b0a1e28cc02cc02d0de500ce194836104a609341468111038100c603680310e7200c41f9806c806300cc0188a3f0742039a019c4b114e2005452c830f06de01640198a6e80b3005424c84b905ea15aa019c32901d900c60188a71093201b400a832f00b210a41ae803300fe081453784b9059215b429e806511ca1c8203fc25301120a340a481c080b300c41978a7100da005425883af03da093c537835b0e320114011822102b9) (ReplayFast.packedGroup 6 0x114046802b09da107c26280cb01c900ae02c84ad008a023419685b90bf206b422f803d010207b4015832f02fa098409286f70e5500f6022832d0bf21a5420b845f035a16e410c8101007a020602283ff01190166022808d091a02c4257831d013a21fc0478779011a123402280b1013a12bc0478059063a0cb42dc85f9035a117c34a808103da024c130802b157a02e437c801114960252058c045011a0cb406684ed0bf21a5420b80b101a50336022808d065a033406a80e5873203662628715028a0dfa06ac5f90d2a105c069c45f035a29142dc821907fe07b40158359065e0e6413083690dee10bc50640cd811a011419680b1083e1314065c17910b502c60d6845f0d2a0ffc049c5f9082e04042dc8219007b00f40f6802b06b21bdc2bb872b09f203640e786308123184c2ed872b0d5d0236022800106621a3a022c001144a011400a825b0a9a01cc5388499011a0a7403e81ed083a2c540c2408d808a2894000825b00e629640bf809114de0d3c0464091808a289452c800104b601cc538830f002a126425c856f090601ec4f481ed04321b9a046c54d02fe105c52c8a71061e005406540738642020443f805a808b289400080450d1e0c8443f807310de28141734073944a0114000868f00b218f42fc808103da107403989db14b2117c34a82c30ace13cc22783f30dbd020612a8981084a1234257809d0642023c43f83c6808b28940008a5913b617e43478073008a21bc14e863d0cfa01f40f6841d0c6215dc290841f15ce0c2c49581c91436090c25180f70d2501f6246898104aa2b2c46082b90dc211ec23a846f0e162aac155407394b21a841a78a08808b289434a89db14b201f431e867d008a07b43188ae706160dac0fb40458cfa18f42fc8695082e2964039863100021a3c21289db15ce0c2c1b5804480e719f42fc8695082e296431885b913b62b9c03982c906162d1a03eca250bf206b422f80010d1e09644f4832900f616e40f6826100561bdc0d7872a80f70ca412c842506860cfc1b08981117e0704154406581da1a5202cc13d062e21fa022c2cb139220d41218b08803b289400cc0010d1d001620b83ef0862240c50a400180020ebc00c800504be172c54040058002006402280050d4a08742ba83ab03760cbc1368719070e052c01680d702e1001602284ad003200040dd8a25003a0ebc02c800500ca01ec5168b1b138207c408b809b086e08b203dc3fd00cb0ebc59d800510da086c25681bb0922117c0d68065035202044354065875e1434092886d0376124424284dd03ae019403d86150ad2159c2a2854107f603944a181750c0101ee242832506960bcc2b382430a8223d2032c4dd099e135426d83af167612b41978307066a06041c88523107623ac12b885680b3000400c8045037612442ba87271662133c03b80d500f6003411d823501250116000801900ca0114513812f0d4a01642768423065e03340bc84ed12e6229c1b28269045a0a2c05281ee80b3289400e8001003201940228a27011601dc09a86a5024a21b40dd8491075e1b6402c8445075e1b641568090808b0194000886d00322894248801d075e001404681d7010e022c01880450086011c025888d04f202c41ae826706fe01f2058c3af0162099c07540b189da02c421080d2808b0ebc01884ed008a110458b82bf01620d74133807d865e291c1cc4045875e00c403e835d10560114450407d89da0ebc133832f01d6136422b807d035503ae19784ed012615c41c84093865e0a0a048c615109e05dc1cf86c0811b0ebc5128001003206ec0ed801d07fa00c201ac111006902160dd8a95038d019600c8a25000200741d785750e4e136c26a84dd043a00c40328047010a28ec0518ab0810b051c01a406589ba135402284c108820afc058404590b628ea018c6d9006100d62768a5f029e0644260403188be06b4013401980020064513821d0aea04d409780310a1e1a9404e87350ef62a0413a88970e6d00c60008019144e01c4512801d10da022c34486850b7219f447384490a3500660188001075e006404e87350ef606745168a7f151e1dcc0af82fe803300044368035010a049400c8a25003a155410d8485075e17e428684c70a0a05640ba4019875e00c401a8065010a0014512801d000221b410d81bb090a022c0ed80450d420ddc365850d09b6135426e80190042004c2b482b30eba14a40468297053d0216512801d000221b410d8485075e0a9c2fc85550a1a131c0ac815703a9019601a801d144a0fac349403580ca0494512801d000221b410d80350aaa287a01ac12510da06ec1d7808b03b6137401a806d89c2011201ac6a1043600d2032ca25000221b400e82a70aaa086c2fc8129143d00d62fc841b080d00c60008a25003a0ebc018809d042a00d410e86a50aea0b541038a80806b1cd43bd819d013a06ec248845f035a28b42678a8f0e0a009c0a4816d021211e45a98b30806300d45128030808b12b40b1806d03e100d6000886d144a000400e8035144e08742ba8125011615542228a1e804f10e40134035944a00040dd8491003a0ebc22f81ad006a001459d8045095a01940eb808b010328b44e080a50dd6210c4324065944a00741d7811d006a01142568125043600040dd8065110601b40098079138203ec116810f034202fc19483dd0aaa))) (q (q (ReplayFast.packedGroup 6 0x3c51381bb03ba00340ed84dd00d90066474800d801e21b40078019001a006c09d804f0032003c00d800d003a0494019803f006a26a424a8015090601c401c82e9032a028418685f101b616c201cc039030612e201fc00f0032006c09d800d007e013e03b844a807f003c00c801d003600cc4648125144a06b422f84390dbe009c398877d012212dc1c640399352169c2fd896280670034007801900e2007401a8039002a12541ff81e5097215b428e803280730064006800f003604ec512801d00ee0ffc22581ad08be10e436f83770d96203201ac00d0116003a019c0ff0b8e0b4c48384110bdd006e006800f03360062006c00f144a006400e81bb03ba076c07f8125026604ec006801b006a0ff40198483002a12544d489eb0dea0654050830d0be216c406d8666806704940194035803a0ffa019c5f908be19c433e8031890e1cac2dc400d801e003401881bb03ba02e405d82a3005a139a006c00f003206ec0ed84db03ba04cc034800d08de00c43bb83c08063003c00c81bb001a11bc0ee813303b6136c04b899e801b003c00c81bb03b6136c0ee813b0266003412589f4803b087409b85748033003c000804f0032007451380710d1e005405e81f90ced008600083850d1e00543408ab50ced0076000804f024200643478015092a02f42da867706ae0f8200cc019001e013c0dd82a70116076c51384db09aa137400e8325006a2a8c3e7872d132d0076000852f0d1e00542da86870d020d4c4e280388033003c02780010db200745138071011600642da8681006219da00ec00f009e00cc00086d9003a008419787eb007b02f434740218002007401e8203005a008451c401d81be048436c8385003a12540f28a290de900f600085f5035a1b642ba87271662135401e87cb11fe059c01f822b066900c61ab8ab4805f15d42678727035a1b640dd849100020c2405381e903ea28c4017822511fe22a40b380310c122204305403d8e4e01c40008121070a00f451483128067003c0d680010242013c0dd82a70116076c26a84dd00660ca40b484b3076a058c238894f03e2021404d822500960dfc0188089086a0382027c00f0952013c10e8575038e1a9424881bb144e029c42c84c9047a0294142404f831212a41998859099213544358575010e0452022c5d709560bb406187b8807b1b4c36d84030d9a1b74283851a803b1b4c36d86cd0dba0474076400f8002003c00e832d007a0cbc022810b009e109c256891d126a0e941ef845301e1013e00e832d000200f4022800f00de08841978131123201d429b4045803a0cbc0078001065a00f40288045009d014621384ad123a260449a83a5026205ac12e83df01e2025c02e81f30176014439d8060809f0074196804f03da01940078001007a016c02c806e80b70074196807b001e000401e842712e610ac1d180c480b30074196804f03da000401e825900ca090c03d8073082a02341aa82c90c7a224c36885610a3e2c3c172404f803a0cb4000803d001e0954037403d84b61a3a00ec00f003a00f41f980458262109c02283c9078204e402c404584ba092c0228918807b003c00e8427007a013c1d28a2514b201941e0824300b62604046808103da039c495836b0a3614a4484404f801e0074213803d026201bc1218a2514b2016c12e824b12320234040800d00ea025c0278289018214b2037c427016a0f2202dc25900de0f0201ec05b07e6016c00e803d001e21bc0988a7880b7007401e88dd14b2003c032829d10de0adc040808d012e016c256807d03e5016e00e803d11ba0a74040808d00b601940078427056e025c117892d048624ac28d882514b201ec1b789ca80cb29c4342403d801e0074098800f003a109c246803d095a0e945128aaf130224d448e8a5900e618f40f683f301e20f7c1618081012e019413d88af0dde10ac52587770202129c0c7801512fd0236537867c80cb025c1e9403d801e0074213803d02d629e201eca25007a0194040ca5905de2c0c3424065944a00f4032407d844a0592032ca4500b601ec039840b00ca00540d3406580b618f452c868512fe019201ec01d001e109c01e8259153a145203dc11f0d2501ce0bf869480d30a8c055814f09cd0036530800c80b3123423d8475074e016202dc1bf0aa9003600680970e0e03bc0f94059895e2984284800c808b027c01584d7029d00f623d826510390076000825b003900be4d18340805712bc0b9401180d21202007c0010022003c039825a801f01140078a3f002200ac022854d150a1074017402b801e0004008807d04b5003e0088a710932000412d8015008a0cbc0158a85007a0d7c4f4810b14de08141aa82c909ea12e4038856b017e149400787d315220bda01ec011005601142a6817f082e00be10c8a71002a00bc10282f112c500be10c800104b6016c197848306b61cbc12c88bf016e237c089853480570114197801102fe000412d801507fe01ec4c08759040a047c1b4896480370d6c192801b103a0944175401180560234022802f0636276c2fc8a3f063a027443f810b10be1a5455e80b90c7a19f420b801105960d2403880750aee14841728243167100be0158045065a28fc4ed85f90d0a1a5420b803d005e18f433e82c903da0d541b88469106900f6022808d065e26045078255047100ae02280590e72) (ReplayFast.packedGroup 6 0x452d8a3f088e16e2004c00d03fe13a400b8a3f088a004c0008a5b0b7213b419780090d1e0f5c33e81430186111c37f83690a26270c0228670802f002400681ff09d21a3c24280130942000434480170cfa007410f8083137a23843128125036a296c00f869308aa0e7c1f5878300461a1419087e505be0b741db402385920dbc482401f80021194139803b00710076274800d03fe16e4274800d03fe078c3444017801a07fc1ea81e30b71004e274801a801300340ff8035001213a4318400988d6003427481ff0bf2107c004893500461a4a004c00d09d207fc0008009002e25541148a5b00261d3200bc133004d00262748039026604ec00681ff002e135455b800909fd005e099813b0bf2007c344841f053a0f6c27f867d11c20024243855f0b722adc57786fd0ce1003600680170059005612a896908de12ea006c001066600540068331063e20e425d84d508e6076c21d802a802b00d4000801d0c4223a4199861d0712187c0cc84310c360a9418f83310c2e186400a8628806f08740d6400d86560034045847108e60e5a01ac037006a0e040fd800114ee23a4199864f063e0e24245865103320fbc3268819054a10ea01ac1c5066200d2022c48506a1010607183ef07ed00fe1a980c3085e223a01ec42d08160e8c1e685470a7e153c28b8559054100e60008066806f00044fc40238426008a01ac001056a192a006c32b0019007e01a801f073100d601a841f09da00dc01e8039083e13b402488a715ae006a01ec035083e13b401b803d06ca26c201ec4ed10b900e601a80d8806f13ac4234035883e13b41b98375083e13b4423845b00ae0aba00fc32f083e13b43b2841f09da007c228402d8002194a015c0070e9e08a400387e5005a00ac041800702ae1f340b087df0412017c3da402d814a1ec2015c0070fd605643f04007832e00b428c8229005622b445881910006001c005811b031a087438a81ab006a015c086402d8056255c0c884a508da014c42c81ad09a2135458e402b805600b40ab8155100d00b601687d902b21f72015c75702b21d82011c3a3086610440ad81b90045009e00084e28027004c18f8027078a0f2423e84db03b2006a013c013063e0974125802709b6063400d40278502097413e801307862d443854013804e092c0098837063e006a013c31f00260c84141826b106e006a009c099004e09f4140831f005a123412a82ff052a1fa4009802b006e11a2015c00700d5009e16b8009000e0c7c1908099004e24b4237883f04de00ac05c8479003500ae20f80f30eca0e3c1bd4027863e00b421e802b0012001c06e8321003600dc36f84390d260024003859108f206b422f8027101208a452d831507de1b0a01ac579018d00ce0008102803f13b41c884d908b600cc01784ed072213741f689c3127e0a2c146855d0462007c1e882668067005c01784ed0722137426c839300aa02bc054886b03b62bec239822911b6296c0bc804d057a1e82017c33100350036045800d0491008e113820a8043222c0c9400d88fe11c400681da803b0004149401b8002146200cc30b0ecd005e0008036802b0b241b7830b146d004602380410361003e0258894801b135442c4001801e06ec00684af0002004423b84750fc61cd43bd814b02922a3c23c827510790046006800f03761244000816d0e6a1dec0a48479002e0772000c00d001e00041f88a8107522112000c00d001e00041f88a810e6a1dec00581470aea1a9453f8a8f131a057c3b94001801a12bc007800110da0fc4540877b0016046439386a5035a062c01786d90bea13f40b3400d801e003400c8015003a274c00884c911722b4453f88c2802300342568015074a003c0dd8491003228144e981330a6223bc3028a6d0022005e0168078802b003c0068019095a06ec00b84cb0992006c0078001001a00642a88017099e15d401680150d1d005e007800d0032154443681bb0922005c038808700ee022c41385c100420ff41978575105601fc0d18233015e28ea00bc00f001a006425681bb092207740ed8a271676008c590802d002e1c42011c4d509b612b400dc9c103e2026c4cb40198036003c00c801d035a0034256886d0046132426784bd0aea00cc01686eb08be005600a86f2806712b40dd89c103e20294441888d01a1008e00d8019001a12b400781bb092214c40198479046e08f45038929005a008a019c3a5037604cc0914023895a0e940dd8491029214c4525857b0c0a018c143401b801e06ec0ed84cf09b600640ee8133001a0e942568491123a092c1ef891901fa01e40084019801e006c03b800d010e209c045807110da12b40dd80230d4a00640108033138207c405380a304da03a41f24033801e21b400d808b00e20064010800d004608742ba814b005a00cc06b871902e100ce436808b00e20cbc0104023801e006c045807110da00340dd80010032008419780231382029401c4023801e01dc0068087104e022c43684ad037612440008149145a080c23c84db099e0c1c02f83e901921654446883b0046011200dc00f0376289c0ee8b3b10da000400684ad0032006c0198035138207c404d822d03420c641978013007300f43a74035801e21b400c801b006606ec0ed81dd001a052c0168107060e049a019c001144e14bc1c2868f002a0bf451489628037)) (q (ReplayFast.packedGroup 4 0x23a422f87548027001410e821f09aa002400681ff0bf217dc2c983390be200fc19885f28023001410e821f09aa00040078003032e00340ff80b30df6029401488390bf1002e0018001001e065c3f781550fa1000e002800f0012000445688b10006002c01b818c800b006c008832b1072003401a801109420cac0078001000e0024317802f0c52065c4748957157e255431683f907de10c42ee8383034a084c39880048023003401a84a10012122431781ff0c62003c00088e90666054431683ef033218ac00a862302622c5401e400f806a003c008801b063e0cc4313862906de0ddc3f64011801e1e54008800f001a07fc00080f5063e08a452d87e68023003c3a8800d03fe00043db8011015202943df87850452033c3f38a5b16b202b417040118f2a003e009800f001a07fc0ac8157001200d4318869507ea0fbc019869304c600941e8898103ce19f42fc867111c200c2007c009006a00740ac8331063e002419988e9097620e423984d503b602943c88011001e0df4020879280271d1c3a587430026002401a81ad0022005c00ec62f07de070a00bc17b000204bc09a831f158a2ada009c0130e9a00340ff800114b5004e3a5800900020082004c013001a07fc2748017003a002433e401d87fa06a2004c00d03fe13a400b800903a6) (q (ReplayFast.packedGroup 3 0x1c00980110012003c0cf8043000200140cb8229000607844de80870676002a009c005001e00044438ad9029900460078001000a001c4748454800f00040078197000a08a42488009001a07fc267821d000e11fc2398ab308b2067c0084007800a087426a8001001e065c1148009001a07fc0038151029a067c42e800a802323a4005c69514b61fdc2fc4007800a087426a8001001e065c001800d03fe04440ee808b0016296c2c5878f06720b6c0088029014e001c19880188023001410e821f001e0004446804311d2054a005c00f02220044002821d043e00041148003001200340ff800b00261db4446804302a6) (ReplayFast.packedGroup 1 0x1a07fc003801300221284000800f032e00141148009033e000c0928a5b0d2a002c09b868f07ea228a001c00d03fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17626 : (runProg 6 (evenMask 217) (s17626,get4 s17626 0) p17626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h3 h28 h32 h64 h69 h76 h84 h93 h96 h100 h104 h109 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u20 := (R (R (R (R u3 Z4137 3) u32 32) u84 84) u96 96)
  have u29 := (R (R (R (R u3 Z4369 3) u32 32) u93 93) u96 96)
  have u45 := (R (R (R (R u3 Z4437 3) u32 32) u96 96) u109 109)
  have u53 := (R (R (R (R u3 Z4453 3) u32 32) u96 96) u117 117)
  have u63 := (R (R (R (R u3 Z4465 3) u32 32) u96 96) u127 127)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17626 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7716 u35 35) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 (R u20 Z1409 20) 28),(R u53 Z2735 53),Z5266⟩,⟨(R u76 Z477 76),(R u100 Z1859 100),(R u121 Z2964 121),(R (R Z5619 u32 32) u96 96)⟩,⟨Z758,Z2238,Z3530,(R (R Z6184 u11 11) u19 19)⟩,⟨Z1119,Z2454,Z3878,(R Z7032 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1546 126),(R u126 Z2812 126),Z5325⟩,⟨(R Z545 u67 67),Z1926,(R u63 (R u57 Z3031 57) 63),Z5732⟩,⟨(R u65 Z856 65),(R u100 (R u76 Z2277 76) 100),Z3713,(R (R Z6432 u19 19) u104 104)⟩,⟨(R u71 Z1175 71),(R u57 (R u53 Z2512 53) 57),Z4949,(R (R Z7258 u11 11) u35 35)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1704 65),(R (R Z2877 u117 117) u127 127),Z5405⟩,⟨Z599,(R Z2024 u104 104),(R (R Z3123 u92 92) u116 116),Z5781⟩,⟨(R Z913 u84 84),(R (R u45 Z2319 45) u61 61),Z3780,(R (R Z6726 u4 4) u104 104)⟩,⟨(R u121 Z1276 121),(R Z2607 u116 116),Z5007,(R Z7439 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),Z1756,(R u57 Z2945 57),Z5470⟩,⟨Z689,Z2157,(R u63 Z3229 63),Z5906⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u126 Z2391 126),Z3833,(R (R Z6879 u4 4) u116 116)⟩,⟨(R Z1340 u92 92),(R Z2663 u116 116),Z5205,(R Z7584 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7729,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1461 29),Z2772,Z5298⟩,⟨(R u76 Z481 76),(R (R u100 Z1868 100) u116 116),(R u62 (R u57 Z2972 57) 62),(R (R Z5636 u32 32) u96 96)⟩,⟨(R u76 Z795 76),Z2242,Z3575,(R Z6212 u11 11)⟩,⟨Z1126,(R Z2475 u64 64),Z3882,(R (R Z7156 u35 35) u116 116)⟩⟩,⟨⟨Z247,(R (R (R Z1601 u93 93) u96 96) u127 127),(R u126 Z2818 126),(R (R Z5345 u32 32) u96 96)⟩,⟨(R u76 Z577 76),(R Z1971 u104 104),(R u121 Z3048 121),Z5740⟩,⟨(R u20 Z877 20),(R u100 (R u76 Z2283 76) 100),Z3733,Z6460⟩,⟨Z1224,(R u121 Z2542 121),Z4959,(R (R (R Z7276 u11 11) u35 35) u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R u100 Z1740 100),Z2897,(R (R Z5434 u32 32) u96 96)⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u57 Z2086 57),(R u126 Z3195 126),Z5799⟩,⟨Z958,(R u62 (R u45 Z2354 45) 62),Z3787,(R Z6803 u4 4)⟩,⟨(R u28 Z1291 28),(R Z2612 u116 116),Z5015,(R Z7484 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R u100 Z1792 100),(R u121 Z2950 121),(R (R Z5601 u32 32) u96 96)⟩,⟨Z703,Z2171,(R u126 Z3301 126),(R Z5984 u4 4)⟩,⟨Z1078,Z2401,Z3840,(R Z6946 u19 19)⟩,⟨Z1381,Z2668,Z5216,(R (R Z7612 u19 19) u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z7825 u35 35) u104 104) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u62 (R u29 Z1507 29) 62),(R u62 (R u53 Z2781 53) 62),Z5305⟩,⟨Z485,(R u53 (R u45 Z1879 45) 53),(R u126 (R u121 Z2998 121) 126),(R (R Z5644 u32 32) u96 96)⟩,⟨(R u65 Z840 65),Z2254,Z3595,(R Z6268 u35 35)⟩,⟨(R u71 Z1161 71),(R Z2501 u104 104),Z4921,(R (R Z7216 u11 11) u19 19)⟩⟩,⟨⟨Z290,(R u65 Z1689 65),(R u63 Z2830 63),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u76 Z585 76),Z1975,Z3071,Z5755⟩,⟨Z897,(R u76 Z2287 76),Z3739,Z6529⟩,⟨(R (R Z1233 u84 84) u96 96),Z2561,(R (R Z4982 u32 32) u96 96),(R (R Z7288 u11 11) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z1746,(R (R Z2925 u104 104) u116 116),(R (R Z5440 u32 32) u96 96)⟩,⟨Z654,(R u121 Z2117 121),(R u126 Z3201 126),Z5814⟩,⟨(R (R Z967 u67 67) u84 84),(R u62 Z2362 62),Z3805,(R (R (R Z6816 u4 4) u19 19) u116 116)⟩,⟨Z1313,Z2652,Z5036,Z7503⟩⟩,⟨⟨Z440,(R u100 Z1797 100),(R u121 Z2956 121),(R (R Z5606 u32 32) u96 96)⟩,⟨(R u71 Z739 71),Z2187,Z3333,(R Z6016 u4 4)⟩,⟨Z1087,(R u63 (R u45 Z2413 45) 63),Z3861,(R Z6957 u116 116)⟩,⟨(R Z1389 u92 92),(R u20 Z2675 20),(R (R Z5238 u32 32) u96 96),Z7639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7849 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u62 Z1519 62),(R u62 Z2789 62),Z5318⟩,⟨(R u76 Z523 76),(R (R (R Z1921 u69 69) u109 109) u117 117),(R u57 Z3021 57),Z5712⟩,⟨(R u65 Z849 65),(R u100 Z2273 100),Z3696,(R Z6408 u19 19)⟩,⟨(R u71 Z1169 71),(R Z2505 u104 104),Z4941,(R (R Z7233 u11 11) u104 104)⟩⟩,⟨⟨(R Z295 u69 69),(R u65 Z1698 65),(R (R Z2872 u117 117) u127 127),Z5375⟩,⟨(R (R u76 Z595 76) u92 92),(R u71 Z2019 71),(R Z3092 u64 64),Z5769⟩,⟨Z909,(R u45 Z2310 45),Z3763,(R (R Z6648 u35 35) u116 116)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2585,(R (R Z4989 u32 32) u96 96),Z7337⟩⟩,⟨⟨(R u71 Z368 71),(R u100 Z1752 100),(R (R Z2929 u104 104) u116 116),Z5458⟩,⟨Z678,(R Z2131 u109 109),(R u126 Z3207 126),Z5854⟩,⟨(R u28 (R u20 Z988 20) 28),(R u62 Z2368 62),Z3828,(R (R Z6837 u4 4) u116 116)⟩,⟨(R Z1336 u92 92),Z2659,Z5049,Z7518⟩⟩,⟨⟨(R u76 Z470 76),(R Z1817 u67 67),(R u121 Z2960 121),(R (R Z5612 u32 32) u96 96)⟩,⟨(R u71 Z746 71),(R (R Z2213 u11 11) u35 35),Z3456,Z6060⟩,⟨Z1103,(R (R Z2450 u109 109) u127 127),Z3874,Z6988⟩,⟨Z1393,(R u20 Z2684 20),(R (R Z5245 u32 32) u96 96),Z7697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7717 u35 35),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u29 Z1450 29),(R (R u53 Z2740 53) u61 61),Z5272⟩,⟨(R u76 Z478 76),(R (R (R u100 Z1865 100) u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R (R Z5622 u32 32) u96 96)⟩,⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u32 32),Z2239,Z3531,(R Z6188 u11 11)⟩,⟨Z1123,Z2455,Z3879,(R Z7098 u19 19)⟩⟩,⟨⟨Z87,(R (R Z1547 u93 93) u96 96),(R u126 Z2813 126),(R (R Z5341 u32 32) u96 96)⟩,⟨(R u76 Z573 76),Z1931,(R u57 Z3032 57),Z5733⟩,⟨Z859,(R u100 Z2279 100),Z3715,(R Z6440 u19 19)⟩,⟨Z1182,(R u57 (R u53 Z2518 53) 57),(R (R Z4953 u32 32) u96 96),(R (R Z7263 u11 11) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z2884,Z5409⟩,⟨(R u45 (R u29 Z609 29) 45),Z2044,(R u62 Z3191 62),Z5786⟩,⟨(R Z914 u84 84),(R (R u45 Z2320 45) u61 61),Z3782,(R (R (R Z6751 u4 4) u11 11) u19 19)⟩,⟨(R u121 Z1277 121),(R Z2608 u116 116),Z5009,Z7443⟩⟩,⟨⟨(R u65 Z422 65),Z1757,(R u57 Z2946 57),Z5488⟩,⟨Z692,Z2159,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5956 u4 4)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u126 Z2393 126),Z3835,(R Z6903 u11 11)⟩,⟨Z1341,(R Z2664 u116 116),(R (R Z5209 u32 32) u96 96),(R (R Z7586 u19 19) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7730 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u29 Z1469 29) u61 61),(R u62 (R u53 Z2774 53) 62),Z5300⟩,⟨(R u76 Z482 76),(R (R (R u100 Z1869 100) u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R (R Z5638 u32 32) u96 96)⟩,⟨(R u76 Z797 76),Z2243,Z3589,(R Z6232 u11 11)⟩,⟨Z1127,(R Z2477 u64 64),Z3883,(R (R Z7186 u11 11) u116 116)⟩⟩,⟨⟨Z267,(R (R (R Z1602 u93 93) u96 96) u127 127),Z2825,(R (R Z5346 u32 32) u96 96)⟩,⟨(R u76 Z579 76),(R Z1972 u104 104),(R u121 Z3058 121),Z5741⟩,⟨(R u20 Z879 20),(R u76 Z2284 76),Z3735,(R Z6468 u35 35)⟩,⟨(R (R Z1229 u84 84) u96 96),(R u121 Z2547 121),Z4960,(R (R Z7278 u11 11) u104 104)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1741 100),(R Z2899 u64 64),(R (R Z5436 u32 32) u96 96)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u57 (R u45 Z2089 45) 57),(R u126 Z3197 126),Z5800⟩,⟨Z961,(R u62 (R u45 Z2356 45) 62),Z3789,(R (R Z6807 u4 4) u19 19)⟩,⟨(R u28 Z1299 28),(R Z2634 u35 35),Z5016,(R Z7490 u19 19)⟩⟩,⟨⟨(R u65 Z430 65),(R u100 Z1793 100),(R u121 Z2953 121),(R (R Z5602 u32 32) u96 96)⟩,⟨Z704,Z2183,(R u126 Z3302 126),(R Z5988 u4 4)⟩,⟨Z1079,(R u45 Z2402 45),Z3858,Z6948⟩,⟨Z1384,(R u20 Z2670 20),Z5219,(R (R Z7628 u19 19) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7826 u35 35) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u62 (R u29 Z1509 29) 62),(R u62 Z2783 62),Z5310⟩,⟨Z486,Z1898,Z3018,(R (R Z5645 u32 32) u96 96)⟩,⟨(R u65 Z843 65),Z2269,Z3596,Z6272⟩,⟨(R u71 Z1163 71),(R Z2502 u104 104),(R (R Z4924 u32 32) u96 96),(R (R Z7224 u11 11) u19 19)⟩⟩,⟨⟨Z292,(R u65 Z1692 65),(R u63 (R u53 Z2836 53) 63),Z5363⟩,⟨(R u76 Z587 76),(R Z1976 u104 104),(R u28 Z3080 28),Z5756⟩,⟨Z899,(R u100 (R u76 Z2288 76) 100),Z3759,(R Z6576 u35 35)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2581,(R (R Z4984 u32 32) u96 96),(R (R Z7292 u11 11) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R u100 Z1749 100),(R Z2926 u116 116),(R (R Z5441 u32 32) u96 96)⟩,⟨Z663,(R u121 Z2119 121),(R u126 Z3202 126),Z5841⟩,⟨(R (R Z968 u67 67) u84 84),(R u62 Z2364 62),Z3806,(R Z6825 u4 4)⟩,⟨Z1319,Z2655,Z5039,Z7508⟩⟩,⟨⟨Z459,(R u100 Z1799 100),(R u121 Z2957 121),(R (R Z5608 u32 32) u96 96)⟩,⟨(R u71 Z740 71),Z2188,Z3335,(R (R Z6024 u4 4) u116 116)⟩,⟨Z1088,Z2432,Z3863,Z6978⟩,⟨(R Z1390 u92 92),Z2677,(R (R Z5240 u32 32) u96 96),Z7640⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u62 Z1520 62),(R u62 Z2790 62),Z5321⟩,⟨(R u76 Z525 76),(R (R (R Z1922 u69 69) u109 109) u117 117),(R u57 Z3022 57),Z5714⟩,⟨(R u65 Z851 65),Z2274,Z3707,(R Z6416 u19 19)⟩,⟨(R u71 Z1171 71),(R Z2506 u104 104),Z4942,(R (R Z7236 u11 11) u116 116)⟩⟩,⟨⟨(R Z296 u69 69),(R u65 Z1700 65),(R (R Z2873 u117 117) u127 127),Z5379⟩,⟨(R (R u76 Z596 76) u92 92),(R u71 Z2021 71),(R Z3118 u116 116),Z5771⟩,⟨Z910,(R u45 Z2313 45),Z3775,(R Z6704 u116 116)⟩,⟨(R u121 Z1265 121),Z2586,Z5002,Z7350⟩⟩,⟨⟨(R Z386 u104 104),(R u100 Z1753 100),(R (R Z2930 u104 104) u116 116),Z5461⟩,⟨Z680,Z2138,(R u126 Z3208 126),Z5855⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u126 Z2386 126),Z3829,(R Z6852 u4 4)⟩,⟨(R Z1337 u92 92),(R Z2660 u116 116),Z5054,(R Z7520 u116 116)⟩⟩,⟨⟨Z472,(R u100 Z1846 100),(R u121 Z2961 121),(R (R Z5614 u32 32) u96 96)⟩,⟨(R u71 Z748 71),Z2220,Z3458,(R Z6172 u11 11)⟩,⟨Z1113,(R (R Z2451 u109 109) u127 127),Z3875,(R Z6990 u116 116)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R u53 Z2722 53),Z5258,Z7702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7720,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u29 Z1458 29),(R (R u53 Z2741 53) u61 61),Z5274⟩,⟨(R u76 Z479 76),(R (R u100 Z1866 100) u104 104),(R u62 (R u57 Z2970 57) 62),(R (R Z5623 u32 32) u96 96)⟩,⟨(R u76 Z785 76),Z2240,Z3534,(R Z6192 u11 11)⟩,⟨Z1124,Z2465,Z3880,(R (R Z7105 u19 19) u116 116)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1553,(R u126 Z2815 126),(R (R Z5342 u32 32) u96 96)⟩,⟨(R u76 Z574 76),Z1936,(R u121 Z3046 121),Z5735⟩,⟨Z864,(R u76 Z2281 76),Z3716,(R (R Z6444 u19 19) u116 116)⟩,⟨(R u20 Z1195 20),(R u121 Z2535 121),Z4955,(R (R (R Z7273 u11 11) u35 35) u104 104)⟩⟩,⟨⟨(R u71 Z322 71),Z1729,Z2885,(R (R Z5432 u32 32) u96 96)⟩,⟨Z626,(R (R (R Z2055 u8 8) u36 36) u39 39),(R u62 Z3193 62),Z5796⟩,⟨(R Z916 u84 84),Z2348,Z3784,(R Z6775 u4 4)⟩,⟨Z1288,(R Z2610 u116 116),Z5010,(R (R Z7472 u35 35) u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z1758,(R u57 Z2947 57),(R (R Z5598 u32 32) u96 96)⟩,⟨Z701,Z2161,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5964 u4 4) u11 11)⟩,⟨Z1076,(R u126 Z2394 126),Z3837,(R Z6905 u11 11)⟩,⟨(R (R Z1367 u11 11) u19 19),Z2665,Z5211,(R Z7601 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7731,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R u29 Z1470 29) u61 61),(R u62 (R u53 Z2777 53) 62),Z5301⟩,⟨Z483,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u76 Z802 76),Z2245,Z3591,(R Z6244 u19 19)⟩,⟨Z1128,(R Z2480 u64 64),Z3885,(R Z7203 u11 11)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z1603 u93 93) u96 96) u127 127),(R u53 Z2826 53),(R (R Z5347 u32 32) u96 96)⟩,⟨(R u76 Z581 76),(R Z1973 u104 104),(R u121 Z3059 121),Z5745⟩,⟨Z882,(R u100 Z2285 100),Z3737,Z6472⟩,⟨(R (R Z1230 u84 84) u96 96),(R u121 Z2548 121),(R (R Z4980 u32 32) u96 96),(R (R Z7283 u11 11) u104 104)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1743,(R Z2900 u64 64),(R (R Z5437 u32 32) u96 96)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u57 (R u45 Z2095 45) 57),(R u126 Z3198 126),Z5805⟩,⟨(R (R Z964 u67 67) u84 84),(R u62 (R u45 Z2358 45) 62),Z3801,(R (R Z6809 u4 4) u19 19)⟩,⟨(R u28 Z1300 28),(R Z2635 u19 19),Z5018,(R Z7497 u19 19)⟩⟩,⟨⟨(R u65 Z431 65),(R u100 Z1794 100),(R u121 Z2954 121),(R (R Z5603 u32 32) u96 96)⟩,⟨(R u71 Z733 71),Z2185,(R u126 Z3304 126),(R Z6008 u4 4)⟩,⟨Z1081,(R u63 (R u45 Z2404 45) 63),Z3859,Z6950⟩,⟨Z1387,Z2671,(R (R Z5236 u32 32) u96 96),(R (R Z7630 u19 19) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7828 u35 35) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u62 (R u29 Z1510 29) 62),(R u62 Z2786 62),(R (R Z5314 u32 32) u96 96)⟩,⟨Z491,(R (R Z1919 u69 69) u109 109),(R u63 (R u57 Z3019 57) 63),(R (R Z5650 u32 32) u96 96)⟩,⟨(R u65 Z845 65),(R u100 Z2270 100),Z3613,Z6292⟩,⟨(R u71 Z1165 71),Z2503,Z4931,(R (R (R Z7225 u11 11) u19 19) u116 116)⟩⟩,⟨⟨Z293,(R u65 Z1694 65),Z2857,Z5370⟩,⟨(R (R u76 Z593 76) u92 92),(R u71 Z2016 71),(R u28 Z3081 28),Z5758⟩,⟨Z907,(R u45 Z2304 45),Z3760,Z6580⟩,⟨Z1235,Z2582,(R (R Z4985 u32 32) u96 96),(R Z7328 u19 19)⟩⟩,⟨⟨(R u71 Z365 71),(R u100 Z1750 100),(R (R Z2927 u104 104) u116 116),Z5454⟩,⟨Z667,(R u121 Z2123 121),(R u126 Z3203 126),Z5845⟩,⟨(R u28 (R u20 Z981 20) 28),(R u62 Z2365 62),Z3826,(R Z6830 u4 4)⟩,⟨Z1322,Z2657,Z5040,(R Z7510 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z1805,(R u121 Z2958 121),(R (R Z5610 u32 32) u96 96)⟩,⟨(R u71 Z742 71),(R Z2210 u35 35),Z3337,(R Z6036 u11 11)⟩,⟨Z1098,Z2434,Z3868,(R Z6980 u116 116)⟩,⟨(R Z1391 u92 92),(R u20 Z2679 20),(R (R Z5241 u32 32) u96 96),(R Z7641 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z1544 126),(R u62 Z2792 62),Z5322⟩,⟨(R u76 Z529 76),(R (R (R Z1923 u69 69) u109 109) u117 117),(R u63 (R u57 Z3029 57) 63),Z5715⟩,⟨(R u65 Z853 65),(R u76 Z2275 76),Z3708,(R (R Z6424 u19 19) u35 35)⟩,⟨(R u71 Z1172 71),Z2507,Z4945,(R Z7244 u11 11)⟩⟩,⟨⟨(R Z297 u69 69),(R u65 Z1701 65),(R (R Z2875 u117 117) u127 127),Z5380⟩,⟨(R (R u76 Z597 76) u92 92),(R u71 Z2022 71),(R (R Z3119 u92 92) u116 116),Z5772⟩,⟨(R Z911 u84 84),(R (R u45 Z2316 45) u61 61),Z3776,(R Z6717 u4 4)⟩,⟨(R u121 Z1270 121),Z2596,Z5005,(R Z7351 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 Z1754 100),(R u57 Z2939 57),Z5466⟩,⟨Z681,Z2140,(R u126 Z3209 126),Z5860⟩,⟨(R (R Z1072 u69 69) u117 117),(R u126 Z2388 126),Z3830,(R Z6860 u4 4)⟩,⟨(R Z1338 u92 92),(R Z2661 u116 116),(R (R Z5195 u32 32) u96 96),(R Z7562 u116 116)⟩⟩,⟨⟨Z473,(R u100 Z1848 100),(R u121 Z2962 121),(R (R Z5615 u32 32) u96 96)⟩,⟨(R u71 Z749 71),Z2226,Z3470,(R Z6176 u11 11)⟩,⟨Z1114,(R Z2452 u127 127),Z3876,Z6991⟩,⟨(R u28 Z1398 28),(R u53 Z2725 53),Z5262,(R Z7703 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7728 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1459 29),(R (R u53 Z2744 53) u61 61),Z5275⟩,⟨(R u76 Z480 76),(R (R (R u100 Z1867 100) u104 104) u116 116),(R u62 (R u57 Z2971 57) 62),(R (R Z5632 u32 32) u96 96)⟩,⟨(R u76 Z791 76),Z2241,Z3566,(R (R Z6208 u11 11) u35 35)⟩,⟨Z1125,Z2472,Z3881,Z7119⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u63 (R u29 Z1566 29) 63),(R u126 Z2816 126),(R (R Z5343 u32 32) u96 96)⟩,⟨(R u76 Z576 76),Z1937,(R u121 Z3047 121),Z5736⟩,⟨(R u20 Z875 20),(R u100 Z2282 100),Z3722,(R Z6448 u19 19)⟩,⟨Z1212,(R u121 Z2541 121),Z4956,(R (R Z7274 u11 11) u35 35)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1739 100),Z2888,(R (R Z5433 u32 32) u96 96)⟩,⟨(R (R Z646 u69 69) u93 93),Z2083,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5797⟩,⟨Z954,(R u62 (R u45 Z2351 45) 62),Z3786,(R (R Z6793 u4 4) u19 19)⟩,⟨(R u28 Z1290 28),Z2611,Z5014,(R Z7482 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),Z1763,(R (R u57 Z2948 57) u61 61),(R (R Z5599 u32 32) u96 96)⟩,⟨Z702,Z2162,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5980 u4 4) u19 19)⟩,⟨Z1077,(R Z2396 u109 109),Z3839,(R Z6906 u11 11)⟩,⟨Z1378,Z2667,Z5212,(R (R Z7603 u19 19) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7732 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1500,(R u62 (R u53 Z2780 53) 62),Z5304⟩,⟨Z484,Z1871,(R u126 (R u121 Z2997 121) 126),(R (R Z5641 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2248,Z3594,Z6248⟩,⟨(R u71 Z1158 71),Z2490,(R (R (R u3 Z4461 3) u32 32) u96 96),(R Z7204 u11 11)⟩⟩,⟨⟨Z287,(R (R Z1605 u93 93) u127 127),(R u63 (R u53 Z2827 53) 63),(R (R Z5349 u32 32) u96 96)⟩,⟨(R u76 Z583 76),(R Z1974 u104 104),(R u121 Z3060 121),Z5750⟩,⟨Z895,(R u100 (R u76 Z2286 76) 100),Z3738,Z6492⟩,⟨(R Z1231 u84 84),Z2560,(R (R Z4981 u32 32) u96 96),(R (R Z7286 u11 11) u104 104)⟩⟩,⟨⟨(R u71 Z361 71),Z1744,(R Z2902 u64 64),(R (R Z5438 u32 32) u96 96)⟩,⟨Z653,(R u121 Z2112 121),(R u126 Z3199 126),Z5809⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 Z2360 62),Z3803,(R (R Z6814 u4 4) u19 19)⟩,⟨(R u28 Z1302 28),(R (R Z2637 u19 19) u35 35),Z5019,(R (R Z7499 u19 19) u116 116)⟩⟩,⟨⟨Z436,(R u100 Z1796 100),(R u121 Z2955 121),(R (R Z5605 u32 32) u96 96)⟩,⟨(R u71 Z736 71),Z2186,(R (R Z3315 u96 96) u127 127),(R (R Z6012 u4 4) u104 104)⟩,⟨Z1082,(R u63 Z2407 63),Z3860,Z6955⟩,⟨(R Z1388 u92 92),(R u20 Z2673 20),(R (R Z5237 u32 32) u96 96),Z7634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7832 u35 35) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u62 Z1518 62),(R u62 Z2787 62),Z5317⟩,⟨(R u76 Z522 76),(R (R Z1920 u69 69) u117 117),(R u57 Z3020 57),Z5710⟩,⟨(R u65 Z847 65),(R u76 Z2272 76),Z3620,(R Z6404 u19 19)⟩,⟨(R u71 Z1167 71),(R Z2504 u104 104),(R (R Z4939 u32 32) u96 96),(R Z7227 u11 11)⟩⟩,⟨⟨(R Z294 u69 69),(R u65 Z1695 65),Z2858,Z5373⟩,⟨(R u76 Z594 76),(R u71 Z2018 71),(R u28 Z3091 28),Z5768⟩,⟨Z908,(R u45 Z2306 45),Z3762,Z6600⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2584,(R (R Z4988 u32 32) u96 96),(R (R Z7330 u19 19) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1751 100),(R Z2928 u104 104),Z5457⟩,⟨Z675,(R u121 Z2125 121),(R u126 Z3206 126),Z5850⟩,⟨(R u28 (R u20 Z985 20) 28),(R u62 Z2367 62),Z3827,(R Z6835 u4 4)⟩,⟨Z1331,Z2658,Z5045,Z7513⟩⟩,⟨⟨(R u76 Z469 76),Z1808,(R u121 Z2959 121),(R (R Z5611 u32 32) u96 96)⟩,⟨(R u71 Z745 71),(R Z2212 u11 11),Z3373,Z6057⟩,⟨Z1102,(R (R Z2448 u109 109) u127 127),Z3873,Z6983⟩,⟨(R Z1392 u92 92),(R u20 Z2681 20),(R (R Z5244 u32 32) u96 96),Z7659⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z1545 126),(R u126 Z2809 126),Z5324⟩,⟨Z535,Z1925,(R u63 (R u57 Z3030 57) 63),Z5723⟩,⟨(R u65 Z854 65),(R u100 Z2276 100),Z3710,(R Z6428 u19 19)⟩,⟨(R u71 Z1174 71),(R u57 Z2509 57),Z4946,(R Z7247 u11 11)⟩⟩,⟨⟨(R Z298 u69 69),(R u65 Z1703 65),(R Z2876 u127 127),Z5383⟩,⟨(R (R u76 Z598 76) u92 92),(R u71 Z2023 71),(R (R Z3121 u92 92) u116 116),Z5777⟩,⟨(R Z912 u84 84),(R (R u45 Z2318 45) u61 61),Z3778,(R Z6725 u4 4)⟩,⟨(R u121 Z1271 121),Z2605,Z5006,(R (R Z7421 u19 19) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z1755,(R u57 Z2940 57),Z5467⟩,⟨Z682,Z2151,(R u126 Z3210 126),Z5866⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u126 Z2390 126),Z3831,(R (R Z6869 u4 4) u104 104)⟩,⟨Z1339,(R Z2662 u116 116),Z5197,(R Z7574 u19 19)⟩⟩,⟨⟨Z476,(R u100 Z1853 100),(R u121 Z2963 121),(R (R Z5618 u32 32) u96 96)⟩,⟨(R u71 Z751 71),Z2237,Z3475,(R Z6180 u11 11)⟩,⟨Z1116,(R (R Z2453 u109 109) u127 127),Z3877,(R (R Z7020 u35 35) u116 116)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R u53 Z2731 53),Z5265,(R (R Z7713 u35 35) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17626 ok17626)
