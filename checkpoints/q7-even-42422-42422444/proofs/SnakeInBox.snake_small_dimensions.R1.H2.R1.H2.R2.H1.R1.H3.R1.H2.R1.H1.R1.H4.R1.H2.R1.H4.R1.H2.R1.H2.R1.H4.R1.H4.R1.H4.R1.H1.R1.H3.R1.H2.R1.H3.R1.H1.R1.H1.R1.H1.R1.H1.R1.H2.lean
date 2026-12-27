import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 6051225691885624573972) (lf 57349)) (node (lf 29140078370853) (lf 12214845494) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182403) (lf 8043645207327418089526) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1130534358689366042) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 109960357789828) (lf 12885426183) (lf 972859988790263830) (lf 109960357789828)) (node (lf 1053937981793255562) (lf 15301853284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886822541) (lf 8633977051981774651456) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 134703730999344) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 98964502642699) (lf 90164651491364) (lf 3288604689)) (node (lf 1098979476296319140) (lf 900819985864507432) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317907527) (lf 1008923972731666518) (lf 65427317907527) (lf 65427317907527)) (node (lf 794689) (lf 675614714117668872) (lf 794689) (lf 794689))) (node (node (lf 87421711769747) (lf 112160655638556) (lf 999917870841004102) (lf 87421711769747)) (node (lf 1414164371814563866) (lf 9150449846254446313516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690001999) (lf 137998104789004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 5682263784414951669772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3391845) (lf 6272631656766815633428) (lf 1597573)) (node (lf 1026915284114751620) (lf 123158187999296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892553) (lf 1103483074781839396) (lf 1892553) (lf 1892553))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 9150620994035402981440) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1130511271360757822) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1026926274868150283) (lf 828753594659766310) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 918844280247222312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068054) (lf 1053962168028708954) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449))) (node (node (lf 10537353364) (lf 13690830888) (lf 10537353364) (lf 10537353364)) (node (lf 96114251522628260181950494) (lf 9150611975841031946284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926440472734) (lf 1103473178103300116) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506485) (lf 6789077436038792790028) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 972858889278455828) (lf 4630585349)) (node (lf 1035923583015338118) (lf 119860458373196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 1053947873035026490) (lf 14564270277) (lf 14564270277)) (node (lf 129207851638955) (lf 1103483074916057126) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 94560953106443) (lf 882796790993436704) (lf 253969)) (node (lf 16040583343) (lf 9150485866255372320796) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9150593976835685220424) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 134704670638150) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 1008923973335646294) (lf 828755793683021866) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 116556688949288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 1130485978969063432) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 765686706665242632) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 117659287601196) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 9150485879449511854132) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 137998775877654) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 972854491231813644) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8191093041535610290198) (lf 1105927)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 116556688949306) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 138000118186026) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 9060728872) (lf 118753161953312) (lf 1695883)) (node (lf 12148170899) (lf 900814488306286632) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 9150566961834990714964) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16711884985) (lf 5682263782215928414216) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782210711) (lf 1117018060974129252) (lf 1071975465952673840) (lf 118209782210711)) (node (lf 11511308769138242404404) (lf 6715425585324827770924) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 50033349713947) (lf 1103489669972656136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 7231979435594699227144) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1026919679543509044) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134700509429786) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7010528436916257636364) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 7010456383720266088468) (lf 548869)) (node (lf 55528894341157) (lf 14362001466) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 138001460477984) (lf 16040911075) (lf 16040911075))) (node (node (lf 106507) (lf 13422878792) (lf 828746997589868570) (lf 106507)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 918839885556187200) (lf 129756131000460) (lf 129756131000460)) (node (lf 811059) (lf 138003608223792) (lf 811059) (lf 811059))) (node (node (lf 9731932296) (lf 981884783653765174) (lf 7231952429390097743908) (lf 9731932296)) (node (lf 1098979476296204436) (lf 100064014286888) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 1035945570495938646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 7969669054559328321544) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 123155772080156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 8633995055385167888428) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 137998104920076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 6272559594774731063308) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3539301) (lf 738671707447132180) (lf 1597575)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 981884782781349942) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 1130511269615927332) (lf 16711983305) (lf 16711983305))) (node (node (lf 112710479126669) (lf 16644137080) (lf 882790194058133530) (lf 112710479126669)) (node (lf 7449485359) (lf 7527091322972686172188) (lf 7449485359) (lf 7449485359)) (node (lf 6510207049) (lf 1116998269160849472) (lf 6510207049) (lf 6510207049)) (node (lf 1859763) (lf 1103500668712976446) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1053952271081603083) (lf 7010591501604692099110) (lf 12013756563)) (node (lf 105015777091735) (lf 1008916274136809512) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1035951068054077536) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7231862342004387381256) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 15033172008) (lf 1302559) (lf 1302559)) (node (lf 105565935550638) (lf 1116987274044571692) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018337) (lf 134700106907668) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 6272586616372495335436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 882786895523250196) (lf 4630683653)) (node (lf 26940786663461) (lf 13691240524) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746287240) (lf 1008916274136809530) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224435015574619766954) (lf 1103489671985922086) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 253959) (lf 9328607272) (lf 909820588183601184) (lf 253959)) (node (lf 26941055115281) (lf 9150548916650155622428) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698602707) (lf 1035937873914544200) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 1130525565817438282) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 117656804900950) (lf 7969849217236121141290) (lf 954848892909928580)) (node (lf 1515577) (lf 1117010363385823272) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 137997836353544) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293463) (lf 855758700152225800) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 12953567416) (lf 8486421107193269551156) (lf 12953567416) (lf 12953567416)) (node (lf 6913024035) (lf 1130494776001740822) (lf 6913024035) (lf 6913024035)) (node (lf 3178821) (lf 6789140486433576091660) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 9060024331) (lf 7969741119849947774998) (lf 581639)) (node (lf 58827831894059) (lf 123159932829786) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456714) (lf 117656200593466) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 138000118366250) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 94561892663307) (lf 7010510435711887654948) (lf 1433759)) (node (lf 1482805) (lf 1116987273641295912) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1026937271729553492) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 666607514862911496) (lf 2056429) (lf 2056429))) (node (node (lf 963870386419851398) (lf 1117021358502264843) (lf 882806686732550200) (lf 963870386419851398)) (node (lf 136902151184567) (lf 7896017206044386557996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 1103492968507588616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 8781505937789120135176) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 864791188308705334) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1130494776270176282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457357) (lf 855760899175481356) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 738671705165398036) (lf 286739)) (node (lf 125905692565667) (lf 15704342586) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8265042165009354391606) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 138003608223776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 14228185172) (lf 972862187813208090) (lf 1155211)) (node (lf 95119232770189) (lf 954848888546983964) (lf 95119232770189) (lf 95119232770189)) (node (lf 778319) (lf 963875881829974080) (lf 778319) (lf 778319)) (node (lf 2056437) (lf 1103489673193881656) (lf 2056437) (lf 2056437))) (node (node (lf 3422724115) (lf 119855827861562) (lf 7453340379872779288612) (lf 3422724115)) (node (lf 31339772698647) (lf 128649974464552) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 8412724223781565628506) (lf 135804653084887) (lf 135804653084887)) (node (lf 3318163) (lf 738665108095631368) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 954857687458938924) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162959) (lf 1130514566540247052) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211569) (lf 7231790286609372577804) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3359083) (lf 6789149498030877360148) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 117661166649416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1053942376819408950) (lf 5973286983) (lf 5973286983)) (node (lf 61030076604459) (lf 1103500666968145956) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 1138814) (lf 90163174998048) (lf 112711552835717)) (node (lf 4228243495) (lf 918820090991296540) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256589733904) (lf 954873080621727816) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 2007269) (lf 134703328313412) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 1026932871938015243) (lf 7969822193439333613606) (lf 46732801122323)) (node (lf 105015642841239) (lf 1117002666804314152) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1117018060370149476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8191093033839028895752) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 16643981352) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 9150404814656219037748) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510288929) (lf 1103486372243030036) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 693631313126834188) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 6125012669280108625942) (lf 11074084997)) (node (lf 26940786663433) (lf 125358553464916) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 954875276826345530) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 1103492970520854566) (lf 15906726093) (lf 15906726093))) (node (node (lf 81605370723245044590002182) (lf 109960491499560) (lf 118753161773088) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 9150593952646429409308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 963882478899740748) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 5460866824533992112136) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087519248516) (lf 1117012562409111563) (lf 999900278654697520) (lf 954862087519248516)) (node (lf 35737953558569) (lf 119855223881768) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904298930377) (lf 1130494775062216712) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244315) (lf 972852292208689160) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 100067638165556) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 8486466143189543338036) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130507970141470742) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7453223273088327909388) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 1105960) (lf 828744799506333718) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 14630764634) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996997) (lf 119855223881786) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 1130534359763107882) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 1026915279751708683) (lf 765702099828031524) (lf 1187857)) (node (lf 1387139475112869908) (lf 900818886352863272) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098995421161226388) (lf 8412697199984778100822) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523735103) (lf 7453151213295266594824) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 136348771008632) (lf 999900278654812216) (lf 50031738724379)) (node (lf 136351858475188) (lf 7084369473998944649260) (lf 136351858475188) (lf 136351858475188)) (node (lf 1126021967331868874) (lf 1103503963624030216) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260711) (lf 8781532959386884407304) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 981884780365168694) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 1130504671874973722) (lf 15906676933) (lf 15906676933)) (node (lf 3211601) (lf 972854491231944716) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 882786895388737556) (lf 1106053)) (node (lf 125905692565637) (lf 112163071557696) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 900819989488533558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1103475378200330276) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 15033491552) (lf 6789149501329412243482) (lf 1155085)) (node (lf 129753983303844) (lf 1053928081825529884) (lf 129753983303844) (lf 129753983303844)) (node (lf 7449731147) (lf 8634085138372831739968) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1103500668310323256) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 8456192011) (lf 8191237164420267802660) (lf 5570256915)) (node (lf 65425170161703) (lf 1008911876090232872) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068439) (lf 9150612001129799385178) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 882780298318970888) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 12214255656) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 963864886713696300) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973774) (lf 1103466581033435156) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326257) (lf 8191020978444014092300) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3539307) (lf 7969741118750436147220) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 981890277923356730) (lf 4899512329) (lf 4899512329)) (node (lf 1630361895557480490) (lf 1103475378334548006) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 909817289648668704) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 8043645193033766928412) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 1130525565414785092) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626131) (lf 1008922871206674443) (lf 7969849215037097885734) (lf 99516339626131)) (node (lf 135802505322647) (lf 112158642372648) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1130480481410842632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 7231871349203642138632) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 11543199788) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 9150449850652492824628) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843422) (lf 137998641971220) (lf 1843422) (lf 1843422)) (node (lf 3522875) (lf 828739301008474124) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 6125057705276382412822) (lf 13221601413)) (node (lf 31338833158153) (lf 14228111444) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455107) (lf 963886874261880890) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941677) (lf 1103503965637296166) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 125351036780555) (lf 104458302767136) (lf 1433745)) (node (lf 3959857203) (lf 810742494416699432) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1053954471447314508) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 630578717843881992) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 972885277557686320) (lf 10256777044239291965446)) (node (lf 66524816023605) (lf 125352782102568) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570696) (lf 1103483072902791176) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3490077) (lf 828737102924939272) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516225552) (lf 112162266251316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 981883683269722164) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 7231871351402665394188) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205152083120300038) (lf 12214919222) (lf 7969849206241004863510) (lf 9740205152083120300038)) (node (lf 783720904639398026) (lf 136354475212896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495237412451287052) (lf 128651317035066) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 138001460478000) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139277) (lf 981883684142137396) (lf 7969759141945038684196) (lf 139277)) (node (lf 101716973740197) (lf 1116991671687872552) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 981902374967394390) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040481) (lf 5682272789415183171592) (lf 1040481) (lf 1040481))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 972881979022819390) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 981879282807029804) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1130484879725854732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522857) (lf 1071931485487415304) (lf 3522857) (lf 3522857))) (node (node (lf 15235113123) (lf 123157516910646) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 1116992771199549494) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 137999044624410) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7969876222341210996748) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 6125012668180596998164) (lf 90117)) (node (lf 55528357437477) (lf 12885426234) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747322053) (lf 8412580088802280210486) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219142) (lf 137999849668640) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 109960827576454) (lf 12886007872) (lf 738675003700281370) (lf 109960827576454)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 9150485886046581620800) (lf 129756131049668) (lf 129756131049668)) (node (lf 974931) (lf 138002265882672) (lf 974931) (lf 974931))) (node (node (lf 270353) (lf 864791188308672519) (lf 909817289648767012) (lf 270353)) (node (lf 1098979476296319124) (lf 918834384642424872) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 6789077433839769534472) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 864785694911365164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 1103472078054785036) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326251) (lf 666609712812425228) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3424613) (lf 738671705970737172) (lf 1138823)) (node (lf 1026919682161262724) (lf 125357211287616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 963870384271835190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999689) (lf 1103486373316771876) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000834017453136398098442) (lf 15435874315) (lf 7010591495007622332442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 810733703289798684) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1035933475868033088) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 134702925660222) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1116998268757737483) (lf 91264163119142) (lf 10403111059)) (node (lf 101717107957927) (lf 954873077803057192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101206) (lf 1117012562812010586) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 10537353356) (lf 14227767336) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372719) (lf 1026915281496997932) (lf 106115691372719) (lf 106115691372719)) (node (lf 1004422578034032798) (lf 1130494775867523092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522869) (lf 675616914617319436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 7010591491709087449108) (lf 1409392645)) (node (lf 1035927981061849222) (lf 123158993305676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1116998268757737530) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234498250) (lf 1130504672680280102) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 253963) (lf 94567328481320) (lf 91264163037216) (lf 253963)) (node (lf 35737416622125) (lf 8633995046589074866204) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1008916276150272072) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 134705073340486) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136348821) (lf 1008923970718318603) (lf 855777391849898026) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 981902372551442472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 1103466580228128776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 7231889363602151653384) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 119858310889516) (lf 14966579355) (lf 14966579355)) (node (lf 12953567416) (lf 900818889976905780) (lf 12953567416) (lf 12953567416)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 6125057699778824273932) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3416479) (lf 747680004737122326) (lf 73735)) (node (lf 32438747504683) (lf 128657222615126) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 981902372551442490) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 1103483075184492586) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302663) (lf 8456044555) (lf 6272640672762163413028) (lf 1302663)) (node (lf 12282388643) (lf 981879282806915112) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 981901275455766612) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521802424) (lf 666607513789169672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 819742003734659206) (lf 1117018059967332363) (lf 7231979461982978293816) (lf 819742003734659206)) (node (lf 11511308769138242404392) (lf 810742494819418156) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1558297154224275530) (lf 1130511267736879112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 855758700689211400) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (node (lf 1017928978064244931) (lf 1035926878798266420) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 195719848542276) (lf 137999044313114) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244363) (lf 7453250294686092181516) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7231817312605183361044) (lf 155659)) (node (lf 88253503491431971867082756) (lf 15033172026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 864791192469504054) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 16442245152) (lf 15504007335) (lf 15504007335))) (node (node (lf 221195) (lf 13422911560) (lf 855768595756744730) (lf 221195)) (node (lf 26941055082509) (lf 15704506474) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150539929242110165056) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 138004682096688) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 828752496087728164) (lf 1204243)) (node (lf 1499191) (lf 105557411708968) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 9150639020528540401750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 693629111553441800) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 125354795368476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356244527) (lf 9150503889449974857772) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424395685918) (lf 1130507969470382092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506477) (lf 666609713886167052) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3359079) (lf 7453223277486374420500) (lf 1204363)) (node (lf 30239321546787) (lf 12885934144) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899528773) (lf 1008906380545622070) (lf 4899528773) (lf 4899528773)) (node (lf 2040009) (lf 134701180829732) (lf 2040009) (lf 2040009))) (node (node (lf 112711552868493) (lf 1032199) (lf 7969876230037792391194) (lf 112711552868493)) (node (lf 3154468903) (lf 8264961085922410414108) (lf 3154468903) (lf 3154468903)) (node (lf 6510190665) (lf 9150503904843137646664) (lf 6510190665) (lf 6510190665)) (node (lf 1728691) (lf 1130522266477199422) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 101717107859607) (lf 1026930672914726952) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 9150639026026098540640) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260685) (lf 738665110377365512) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 15301640232) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550622) (lf 7527091336166825705524) (lf 105565935550622) (lf 105565935550622)) (node (lf 794719) (lf 137998641790996) (lf 794719) (lf 794719)) (node (lf 3178809) (lf 6789095450437302304780) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 7969876226739257507860) (lf 4630814725)) (node (lf 31338833174565) (lf 117661971955796) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 1035937872303685690) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1130511269750145062) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 385055) (lf 105557411561483) (lf 101158828245024) (lf 385055)) (node (lf 91880723694654925561987088) (lf 963856090620674076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 1117002667207360584) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248530) (lf 1026940571136852058) (lf 8191264189316566958122) (lf 954862087519248530)) (node (lf 35737953558581) (lf 117656200593448) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 1103472077786349576) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 882780298319101960) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 128654404042796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581240) (lf 918833288486420532) (lf 1581240) (lf 1581240)) (node (lf 106993846205060452603936802) (lf 1130496975025029142) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3195205) (lf 7010501415318493364236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 123154362793995) (lf 82468070096918) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 125358956118106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 1008926169741606970) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538181550126) (lf 1130514568553513002) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 864785690750451723) (lf 747687702794911780) (lf 1695903)) (node (lf 31339638579237) (lf 94566456066088) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098997070630109380) (lf 1035944470984310868) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007277) (lf 6789068426640514777096) (lf 2007277) (lf 2007277))) (node (node (lf 7896026205551422750854) (lf 128651317035019) (lf 7969876246530466807864) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 8264952087519248678956) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066955) (lf 1130514566271811592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 882780298453483528) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 12080627764) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 900819985864540214) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 1130496975293464602) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490125) (lf 882782497342357516) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 765693303332274196) (lf 548883)) (node (lf 125906229436579) (lf 16643981370) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167502018) (lf 8412616117599299239990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 138004682096672) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 14227767307) (lf 6272631660065350516762) (lf 1269899)) (node (lf 130303739125901) (lf 981870486713860124) (lf 130303739125901) (lf 130303739125901)) (node (lf 909391) (lf 8265123235300205346880) (lf 909391) (lf 909391)) (node (lf 2007267) (lf 134702523007032) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 125351036928011) (lf 7969849213937586257956) (lf 5570207763)) (node (lf 34638307680295) (lf 136347495383080) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881943) (lf 8486511200076538052698) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 747672307484590088) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 10470015004) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148527) (lf 8043744281021662281772) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162911) (lf 1130525561656688652) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244337) (lf 666609715362562060) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3391851) (lf 7231871355800711905300) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 1116992771602710582) (lf 4899528713) (lf 4899528713)) (node (lf 58830516477995) (lf 1103503965503078436) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 85771235426332) (lf 828752495148040224) (lf 112711552966797)) (node (lf 7449468967) (lf 981870486714007580) (lf 7449468967) (lf 7449468967)) (node (lf 1513262256589701136) (lf 8265105225299742343240) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 2007253) (lf 138001863196740) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 1053954470104891403) (lf 8191183122324250886182) (lf 46732801187861)) (node (lf 100617327796375) (lf 109959619084328) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1053968765098475622) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 8781388844198808289288) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1032232) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 819754096684089396) (lf 1581121) (lf 1581121)) (node (lf 794657) (lf 1130507970007253012) (lf 794657) (lf 794657)) (node (lf 3440955) (lf 7969687071156861091852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 6789095455934860443670) (lf 13221568645)) (node (lf 31338833174537) (lf 126458065109076) (lf 31338833174537) (lf 31338833174537)) (node (lf 99739700883462732043010058) (lf 981896874993221690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 1130514568285077542) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187979) (lf 112159514787880) (lf 855785088431357984) (lf 1187979)) (node (lf 11215908654132547092496) (lf 1008892086894460956) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 9150566957436944203852) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 5682227753418909384712) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1026943869403299936) (lf 104458302767152) (lf 1237015)) (node (lf 66524816023607) (lf 1026943867054456872) (lf 66524816023607) (lf 66524816023607)) (node (lf 1008925627905638600) (lf 1130496974085505032) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3277083) (lf 1071931485487235080) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 12080070708) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 9150548929844295155764) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130511268676403222) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7969732107153134878732) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 1138728) (lf 7969822184643240591382) (lf 9740061023700435124228)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (node (lf 5167996941) (lf 123153758814266) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 134702522892336) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 1053936877918584843) (lf 6789167521225479897124) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 918833285130780712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098997070629994644) (lf 8486484176279750525014) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523604031) (lf 7969660047360073564168) (lf 8523604031) (lf 8523604031))) (node (node (lf 50029859659795) (lf 10469310492) (lf 8781623057767711047736) (lf 50029859659795)) (node (lf 136352328261814) (lf 8412535047308448284716) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331868826) (lf 1130525561388253192) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309863) (lf 909801896486158344) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 116560447045686) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1026920777309962294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130507970409906202) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 7969822179145682452492) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 81368558338068) (lf 1138821)) (node (lf 125906229436549) (lf 116561118134336) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 918834387998048310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 1130496975964553252) (lf 16711999717) (lf 16711999717))) (node (node (lf 42334217805837) (lf 15033171979) (lf 765696602269892634) (lf 42334217805837)) (node (lf 129753983303820) (lf 85770363011100) (lf 129753983303820) (lf 129753983303820)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 1130525564609478712) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 9329164346) (lf 972867685371658276) (lf 10134659219)) (node (lf 65424633159703) (lf 1026926274868150312) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101266) (lf 1026940570264436826) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211529) (lf 74771488571400) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 475176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 9150566939844758159404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8265145767599913156766) (lf 1130488178797658132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375413) (lf 8781316788803793485836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3162479) (lf 765693303735009300) (lf 872488965)) (node (lf 127005875298467) (lf 13422805064) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1008911876090232890) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 1130496976098770982) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 999889283538255904) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 8265006121918684200988) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 963880279876485192) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1130534361507938372) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 1053958868151468043) (lf 882796791127900198) (lf 117108525670547)) (node (lf 135801968320663) (lf 963886874261880872) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 1103463281693196296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 747672309632122888) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 105564659515436) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 864790092957876276) (lf 4362592305) (lf 4362592305)) (node (lf 15101313240) (lf 1130525562193559572) (lf 15101313240) (lf 15101313240)) (node (lf 3162431) (lf 855760899175350284) (lf 3162431) (lf 3162431)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 738672805482364950) (lf 11074183301)) (node (lf 31339370061833) (lf 119861129461846) (lf 31339370061833) (lf 31339370061833)) (node (lf 129206375243971) (lf 981901273039798330) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676941) (lf 1130525563401519142) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 126450682626059) (lf 972881979022753824) (lf 1695889)) (node (lf 3959873587) (lf 819749693805658152) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 8265105231896812109908) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264353848) (lf 7231754255613330292744) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 84023517546408279781031942) (lf 1117015862219309152) (lf 118753161953328) (lf 84023517546408279781031942)) (node (lf 66524279119913) (lf 1117021358502264872) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454554312) (lf 1130504670667014152) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178785) (lf 7453313342881852227592) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516209168) (lf 116560312827956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14161584323) (lf 8412724202890844700724) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1103500666028621846) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 747674508655378444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 12214951990) (lf 8191210135125922136086) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 15033417824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 136347898544186) (lf 130305886871749) (lf 130305886871749)) (node (lf 1076488969238724782) (lf 134703328297008) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731785) (lf 1026919677798285323) (lf 8191120070829955956772) (lf 2214731785)) (node (lf 101716973740181) (lf 98964502642728) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040449) (lf 675614713043927048) (lf 1040449) (lf 1040449))) (node (node (lf 85232590831888008332066826) (lf 10469457948) (lf 999903577189695550) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 1026915279751823404) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130485979237498892) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 8191327221019652587528) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 100064014319670) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365639) (lf 1130514567479771162) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391829) (lf 972854491232124940) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 6272586620770541846548) (lf 155653)) (node (lf 29139809902597) (lf 13422362682) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840344261) (lf 8486367065097252634678) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219110) (lf 138000118136864) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 109960827576452) (lf 12885426187) (lf 747682203089240090) (lf 109960827576452)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049612) (lf 900825487046672448) (lf 129756131049612) (lf 129756131049612)) (node (lf 974899) (lf 134704670638128) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 864791188308672523) (lf 972867685371478052) (lf 401425)) (node (lf 9002839869819446395028) (lf 963870381587218472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 9150611998930776129622) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 9150485875051465343020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690001951) (lf 1130494775330652172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375405) (lf 6051198665889813790732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3457381) (lf 6789140490831622602772) (lf 1204359)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040037) (lf 1130507971080994852) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017453136398098436) (lf 15704342539) (lf 828746998529589274) (lf 81000834017453136398098436)) (node (lf 3288719399) (lf 819740897981153308) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150639008433912496192) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 138001460543550) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 105561572507659) (lf 909818389160394790) (lf 12013723795)) (node (lf 101717107957911) (lf 963880277192015912) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 9150612004428334268512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 738665108900970504) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 14362001448) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372703) (lf 1035922480751755308) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1103475377126588436) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 6051225687487578062860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 7231952420594004721684) (lf 2483134469)) (node (lf 1035927981531652230) (lf 128656551526476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 105561572507706) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234498218) (lf 1103486373450989606) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 385035) (lf 98959536488459) (lf 909818389160312864) (lf 385035)) (node (lf 35737416622121) (lf 918820094346887196) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 138003608223814) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 1053959967663112203) (lf 909820588183650346) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1026938369496236072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1130488177992351752) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227927) (lf 7453250292487068925960) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 12953567416) (lf 7822338320538517733428) (lf 12953567416) (lf 12953567416)) (node (lf 6778806339) (lf 1130493676490096662) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 6272631652368769122316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3383707) (lf 6789149499130388987926) (lf 188423)) (node (lf 58827026571307) (lf 136353804124246) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 1008923970718318650) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 1130507971483648042) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433735) (lf 810742499986800684) (lf 747687701318516772) (lf 1433735)) (node (lf 12282388627) (lf 1008900880973791272) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 6051198663690790535176) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 125352782102535) (lf 855785088968278072) (lf 963857191810515078)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 134699301781512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 7969849198544423469064) (lf 3326241) (lf 3326241))) (node (node (lf 3422871587) (lf 126455917625396) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 9150639001836842729524) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 1130493676758532122) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342667) (lf 7969759128750899150860) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 693635711173345300) (lf 286731)) (node (lf 88255274378863047984037892) (lf 15301640250) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 7896107283534492270646) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 16844898336) (lf 16577847527) (lf 16577847527))) (node (node (lf 352267) (lf 13691314252) (lf 882790193923620890) (lf 352267)) (node (lf 1351106279510458404) (lf 16644030584) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 647243) (lf 954868682575216704) (lf 647243) (lf 647243)) (node (lf 1666396739890462770) (lf 1103486374658949176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 1116992771199516683) (lf 7969822192339821985828) (lf 1543675923)) (node (lf 34638441930791) (lf 109955995090984) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 1053959969005453398) (lf 122610110882003) (lf 122610110882003)) (node (lf 3252619) (lf 6272586614173472079880) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 126454307012636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 918828890439909420) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 1103489670241091596) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 6789068428839538032652) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3408231) (lf 7969732111551181389844) (lf 1335435)) (node (lf 30239724216359) (lf 112163608428616) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 1026920779055136822) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750920) (lf 137999715713060) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95118293049477) (lf 1106046) (lf 747687700647411744) (lf 95118293049477)) (node (lf 4228243499) (lf 819740902544556060) (lf 4228243499) (lf 4228243499)) (node (lf 12396644405983100600336) (lf 918844283602698312) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 9224480056518695862450) (lf 1130525565012131902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 109960223506504) (lf 828753595599355942) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1035937872303685672) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1053965466563592288) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7453223270889304653832) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 15435874344) (lf 2214846487) (lf 2214846487)) (node (lf 105565935485086) (lf 7896026217641687826484) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338081) (lf 1103483073708097556) (lf 6510338081) (lf 6510338081)) (node (lf 3277113) (lf 7010456379322219577356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 972858889278636052) (lf 9463472261)) (node (lf 22542605918217) (lf 119860995244116) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1117002666804314170) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941739) (lf 134701315047462) (lf 1941739) (lf 1941739))) (node (node (lf 647199) (lf 109960223064104) (lf 107756703318048) (lf 647199)) (node (lf 11215841098488869093392) (lf 9150566931048665137180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 954875279644983372) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 1103503968992739416) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087049461892) (lf 1053962166686400523) (lf 855785088431358000) (lf 954862087049461892)) (node (lf 31339772813353) (lf 1008926169741606952) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930389) (lf 1130493675550572552) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 74771488702472) (lf 3162395) (lf 3162395))) (node (node (lf 35736342749213) (lf 136350985551916) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 954862085505450036) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 134700241125398) (lf 15504023779) (lf 15504023779)) (node (lf 3227973) (lf 7231862344203410636812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 10469212171) (lf 999881586956959766) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 128657491050586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 1035947767908483130) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361574202983892762670) (lf 1130522265135022122) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 918828887084204043) (lf 7453232293481722200100) (lf 1695919)) (node (lf 31339638464533) (lf 819754091852234792) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 1053958869493825620) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16779215084) (lf 7231790284410349322248) (lf 16779215084) (lf 16779215084))) (node (node (lf 1269787) (lf 128652189614186) (lf 909828284765225016) (lf 1269787)) (node (lf 105565532897460) (lf 810742499382820908) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610245066907) (lf 1103500665089097736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7453367386077380771848) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 12214288438) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 918834384642457654) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 134700509560858) (lf 15369789637) (lf 15369789637)) (node (lf 3539277) (lf 76970511958028) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 828743699054985236) (lf 548899)) (node (lf 99517413499013) (lf 1032250) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 8486403093894271664182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 1103473179177041956) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 14362402902) (lf 738675004505620506) (lf 1400971)) (node (lf 130303739076749) (lf 1008892084880736284) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 981890280339488832) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 138001057890360) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 128652189450298) (lf 882795691616272420) (lf 1812127763)) (node (lf 30239992635415) (lf 8456192040) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 9150593986731289870426) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 74770012176392) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 11543085096) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 8265105209906579554348) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 1130534357749841932) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260721) (lf 7453151215494289850380) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3441003) (lf 747678906701889556) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 125357748158536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 900825483422728250) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1130525563267301412) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 882795691481792544) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 85770363158556) (lf 7449600047) (lf 7449600047)) (node (lf 1513262256455483408) (lf 8412679177889687191624) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 2007221) (lf 1130522266879852612) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931262867980292) (lf 1053954472319729740) (lf 8781478932684030279718) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 954875276826345512) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1117019159881777254) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 747672308155727880) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228145) (lf 98964502691892) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101313240) (lf 1103489670777962516) (lf 15101313240) (lf 15101313240)) (node (lf 3473723) (lf 738667307118886924) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 747680004065984534) (lf 10000375941)) (node (lf 31339370061861) (lf 128657088397396) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291179273090748661770) (lf 1035940071326974010) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 1103500667102363686) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 119856096297000) (lf 101159767834656) (lf 1187975)) (node (lf 1466419) (lf 1053928083168247836) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1026932873683042380) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 630578716770140168) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 1026943867054456843) (lf 972881979022753840) (lf 10256632915856606773254)) (node (lf 66524279136297) (lf 123153758814248) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570708) (lf 134699301601288) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293467) (lf 7010591485112017682440) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884652048) (lf 105565196386356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5570617411) (lf 963869284760207412) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 134700241305622) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 8781388846397831544844) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 11543085067) (lf 8191183113528157863958) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 126458870415456) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 125352782102586) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 138001057775664) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 7010528450110397169700) (lf 2214731789)) (node (lf 1387137825643986964) (lf 963869282075574312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 8634058128869695373398) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 8191020976244990836744) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 94568469331996) (lf 882809985267433534) (lf 50031738740763)) (node (lf 136352328261812) (lf 819749698637578284) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126021967331803290) (lf 1130534357481406472) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326247) (lf 972852292208869384) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 117659958689846) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1035927976698921014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130511268944838682) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 855760899712466956) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 972858889278324756) (lf 1204357)) (node (lf 810742502000967812) (lf 117660629778496) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167501956) (lf 954863185017077814) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023753) (lf 134701180649508) (lf 15504023753) (lf 15504023753))) (node (node (lf 80999653353768227677749252) (lf 15033524320) (lf 7231889373497756303386) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 6715389547731715719196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 1008911878103760960) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 1130534360702631992) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 900825483422728203) (lf 8191327236412815376420) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 1116998268757737512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917878962176150) (lf 1035947769519194202) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227913) (lf 972852292208558088) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 12885426216) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608856825886) (lf 8412724198492798189612) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708973726) (lf 137998641659924) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391797) (lf 5682272791614206427148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 7453250299084138692628) (lf 1409359877)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286921) (lf 1026926274868150330) (lf 5973286921) (lf 5973286921)) (node (lf 131407411962027) (lf 134701314867238) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 91262686642208) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 864776898818342940) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150566955237920948296) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 134703730999366) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 1117009263874179083) (lf 7969876236634862157862) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1026937269984591912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 1130484879457419272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195157) (lf 7453232278088559411208) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 109962706092076) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 7896107282434980642868) (lf 4362592289) (lf 4362592289)) (node (lf 1843416) (lf 1130534358286712852) (lf 1843416) (lf 1843416)) (node (lf 3211583) (lf 882782497342226444) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 6789140491931134230550) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 123159664394326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314784459) (lf 1035944469373550650) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676909) (lf 1130534359494672422) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 128652189450280) (lf 107756837699616) (lf 1302667)) (node (lf 12282405043) (lf 94561892663336) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 9150548947436481200212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130777) (lf 630578719320277000) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985488019) (lf 123153758814219) (lf 122052099489840) (lf 100615985488019)) (node (lf 66524816023593) (lf 128651317035048) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 1103486371437723656) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 7969822176946659196936) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 117659824472116) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 9150593965840568942644) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1130525562327777302) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 7453232280287582666764) (lf 3490121) (lf 3490121)))) (node (node (node (lf 900799099506311300) (lf 1105978) (lf 882787995034877974) (lf 900799099506311300)) (node (lf 1053937981860438154) (lf 128658162139236) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 7896107289032050409536) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 16442245168) (lf 1958125) (lf 1958125))) (node (node (lf 3288473609) (lf 1053941275965161483) (lf 828752495148138532) (lf 3288473609)) (node (lf 99517816152213) (lf 100059450884136) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 8486511197877514797142) (lf 52232641470535) (lf 52232641470535)) (node (lf 991329) (lf 6051207670890045292552) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897477251082) (lf 105563585773596) (lf 8191327250706466537534) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 94566456180780) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 1103466580496564236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8781623031379431981064) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 128655075131446) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 7379562420672666271798) (lf 117111747289283) (lf 117111747289283)) (node (lf 56631493189671) (lf 1130522264061280282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 5682272796012252938260) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 6789095454835348815892) (lf 286725)) (node (lf 55528894308389) (lf 14227767354) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 8633941017687197483062) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238163494748198) (lf 16844718112) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1138699) (lf 12886040640) (lf 765696601867157530) (lf 1138699)) (node (lf 26941055131661) (lf 15436071014) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 8265060184905422045248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 134705073340464) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 918834388870463542) (lf 7010591500505180471332) (lf 9731940489)) (node (lf 1098977826827436180) (lf 1026920777309929512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1026938371241181270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 675614715594063880) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 119857237147676) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564735) (lf 8486421102795223040044) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1130496974353940492) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 6124985642184786214924) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7231862348601457147924) (lf 1335431)) (node (lf 1026919682631049348) (lf 128655746220096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876169) (lf 1103489671851704356) (lf 1876169) (lf 1876169))) (node (node (lf 95118293082253) (lf 16644104312) (lf 8191183115727181119514) (lf 95118293082253)) (node (lf 4228259887) (lf 7084369465202851627036) (lf 4228259887) (lf 4228259887)) (node (lf 130856783569098) (lf 1053947874377547840) (lf 130856783569098) (lf 130856783569098)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1035937874518523976) (lf 972868784883105830) (lf 14161207443)) (node (lf 105015777091751) (lf 981894675969933352) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1026943868799320160) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6789140484234552836104) (lf 3195149) (lf 3195149))) (node (node (lf 10537304204) (lf 14630469672) (lf 10537304204) (lf 10537304204)) (node (lf 864796144030826654) (lf 1053936879261270060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338137) (lf 1130496974890811412) (lf 6510338137) (lf 6510338137)) (node (lf 3408183) (lf 6125012663782550487052) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 828743699994705940) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136353133035596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 963880277192015930) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 1130507971215212582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 647179) (lf 100064886702120) (lf 93463186325536) (lf 647179)) (node (lf 35737416605737) (lf 954848891365916700) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 8634112164368642523208) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 138004682096710) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 1117010364392734806) (lf 972870983906361386) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 1035945568885194792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 134699301470216) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 828737101985349640) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 1581246) (lf 7896125296833490157620) (lf 1581246) (lf 1581246)) (node (lf 7181492323) (lf 1103473178237517846) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 738667307924226060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 1105931) (lf 747680006213517334) (lf 319495)) (node (lf 58827831877675) (lf 14362329174) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 1117010363385823290) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 1130511270018580522) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 810742494416699403) (lf 6789149506826970382372) (lf 1695879)) (node (lf 819754100241744018) (lf 1053936877918584872) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 117112149942421) (lf 1008922873220038740) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 6124985639985762959368) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 125352782102539) (lf 7969849224932702535736) (lf 963870385950048390)) (node (lf 136901614297269) (lf 7379508371979579588652) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 137997836664840) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 8191210127429340741640) (lf 3178789) (lf 3178789))) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (node (lf 46734412128323) (lf 1116991672091082804) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603336999258325028) (lf 1103473178505953306) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 828739301008605196) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 7969687075554907602964) (lf 548875)) (node (lf 99517413499043) (lf 15435874362) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 8043681236124437119030) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 138002265882656) (lf 16040911015) (lf 16040911015))) (node (node (lf 614411) (lf 14227767303) (lf 84667093221402) (lf 614411)) (node (lf 1351104630041640972) (lf 85765799608348) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647239) (lf 9150548936441364922432) (lf 647239) (lf 647239)) (node (lf 2023669) (lf 1130507972423172152) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 105557411708939) (lf 8191183121224739258404) (lf 1812111379)) (node (lf 34638441930775) (lf 119852807700520) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1117010363788755030) (lf 119311441748119) (lf 119311441748119)) (node (lf 3285391) (lf 6789095448238279049224) (lf 3285391) (lf 3285391))) (node (node (lf 981871590588432522) (lf 128653330300956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 8412670155297269645356) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 134699570216972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 7010429357724455305228) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3539303) (lf 747678905225494548) (lf 1597579)) (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 1035927978309894198) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1130514568150859812) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 1032203) (lf 765702099425329184) (lf 112710479093893)) (node (lf 7449468971) (lf 864776894657544220) (lf 7449468971) (lf 7449468971)) (node (lf 1513252360850833424) (lf 8265096218100487585864) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 109959619084299) (lf 7453313359374526644262) (lf 1220629)) (node (lf 105015642841255) (lf 1053952271081603112) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1117015861346893920) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326221) (lf 7969732104954111623176) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 15704342568) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 8412535051706494795828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338081) (lf 1130504671472320532) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 7231817308207136849932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 693636808134836246) (lf 10000343173)) (node (lf 31339370061863) (lf 123159530176596) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829979639883) (lf 109959619084346) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 137999849930790) (lf 15906726117) (lf 15906726117))) (node (node (lf 647215) (lf 109955994943499) (lf 4698013728) (lf 647215)) (node (lf 11215908654132681342992) (lf 8486511165991677591580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8486466156383682871372) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 1130534363252768862) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230220957683957892) (lf 1053962168901124186) (lf 972878680487821360) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 1117012562409111592) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762026697) (lf 1103473177297993736) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 909801896485978120) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 11543756844) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 8412679166894570913844) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 137998776008726) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 738667309400621068) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 10470121500) (lf 7231952421693516349462) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 136354072559706) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 1053962166686400570) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 1130525563669954602) (lf 16040943847) (lf 16040943847))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7969741127546529169444) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 864790088797028392) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9002984002601856041108) (lf 1117009264277127252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523735135) (lf 666607516339306504) (lf 8523735135) (lf 8523735135))) (node (node (lf 50029859676187) (lf 136347898544139) (lf 972878680487936056) (lf 50029859676187)) (node (lf 1116998273120780468) (lf 819749694074175532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245001371) (lf 1130522262853320712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7969876220142187741192) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 963870381587251254) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789605) (lf 137999044444186) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 909804095509233676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 855765297221861396) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8633977046484216512566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 1130494776941264932) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 14630469643) (lf 7969732114849716273178) (lf 1663115)) (node (lf 95119165653132) (lf 1026906483658653724) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989323) (lf 8412724209487914467392) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 1130514569493037112) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 136347495383051) (lf 7969876235535350530084) (lf 3422773267)) (node (lf 34638307581975) (lf 900825483422728232) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 1008926171754922074) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 828737101985218568) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 12080021544) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 8412679162496524402732) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245099679) (lf 1130485979774369812) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 7969660049559096819724) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7453232284685629177876) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 128656283091016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 963875879145439290) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545429098538) (lf 1130534359360454692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7526974222789667537028) (lf 819740903416971292) (lf 90164651393056) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 7379562406379015110684) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8486466154184659615816) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 1117004865827602443) (lf 7453340380972290916390) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 1026932871938015272) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 1117021358905032810) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 6789149491433807593480) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228129) (lf 8265006135112823734324) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101313240) (lf 134700107087892) (lf 15101313240) (lf 15101313240)) (node (lf 3506491) (lf 765688905285763084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 82468069965846) (lf 11074117765)) (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 112158642372666) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941709) (lf 1130522264866586662) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 123154362794024) (lf 972878680487821344) (lf 1302673)) (node (lf 3691421747) (lf 1116978477951549468) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1035940072937799756) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 6051162634893771505672) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 1035951068658057312) (lf 107756837699632) (lf 10256777031044682629126)) (node (lf 35737953542185) (lf 1117018059967332392) (lf 35737953542185) (lf 35737953542185)) (node (lf 1117012018962530504) (lf 137997836484616) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326235) (lf 7231952413996934955016) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820304) (lf 109963242962996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644359235) (lf 9150566944242804670516) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 137998776188950) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 6789149493632830849036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605864921497911300) (lf 12080701492) (lf 855766397270605846) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 128657893703776) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167947789) (lf 126452293746746) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 134702925594672) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 94567329153068) (lf 7453250307880231714852) (lf 3288473613)) (node (lf 1387139475112755220) (lf 1008905279020367912) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 9150566962934502342742) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040505) (lf 8781316786604770230280) (lf 1040505) (lf 1040505))) (node (node (lf 50031738707987) (lf 98966515908636) (lf 7969876249829001691198) (lf 50031738707987)) (node (lf 34638576115755) (lf 864785690750566444) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020317460381850) (lf 1103463281961631756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408169) (lf 999873890375745544) (lf 3408169) (lf 3408169))) (node (node (lf 12013887651) (lf 119858981978166) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 1053942375476838454) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 134700509741082) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342673) (lf 882782497476739084) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 6125057704176870785044) (lf 1335429)) (node (lf 1026919682631049378) (lf 119859653066816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 8486466144289054965814) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 137999715532836) (lf 2040039) (lf 2040039))) (node (node (lf 81000833945388945089052676) (lf 15301927012) (lf 765696603746287642) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 8043555121041219354652) (lf 129753983254668) (lf 129753983254668)) (node (lf 7449862223) (lf 1026926276613275712) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 1103489673596534846) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 6789167522324991524902) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 105561572507688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 9150639022727563657306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 999873890375434248) (lf 3260681) (lf 3260681))) (node (node (lf 86321998758028) (lf 13422362664) (lf 86321998758028) (lf 86321998758028)) (node (lf 96114251527134608588390430) (lf 1008900882987483180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 1103472078591655956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 6124994649384040972300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 909808493555744788) (lf 2483101701)) (node (lf 819750800901554310) (lf 117661435084876) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460469257547055112) (lf 1035933474257109050) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411765419) (lf 137999849750566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139275) (lf 85771236130844) (lf 828753594659684384) (lf 139275)) (node (lf 16040452263) (lf 8633977032190565351452) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 981894678385999944) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 138002265882694) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 981902375571374166) (lf 972868784883286054) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 1117009263874179112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1103464381204840456) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227925) (lf 7969741112153366380552) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (node (lf 35737953509409) (lf 8486403092794760036404) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859683) (lf 1130488178931875862) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 76970511826956) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 7010501420816051503126) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 125358687682646) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 120410416439491) (lf 1117009263874179130) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906480301) (lf 134701583302698) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 136347495235595) (lf 972885277557686304) (lf 1433739)) (node (lf 12148170915) (lf 864785690750451752) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 963886876946251860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130745) (lf 5534689829625983565832) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782145171) (lf 1053967664244621323) (lf 999917870841004080) (lf 118209782145171)) (node (lf 11511056563710617616424) (lf 136347898544168) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 52232909840411) (lf 1130507969201946632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 8191183105831576469512) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 119858847760436) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1008905281033994292) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 1130534358420930582) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162443) (lf 6789167508031340363788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 1138746) (lf 909809593067552790) (lf 900799099506311300)) (node (lf 1053936882281627786) (lf 136354743648356) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 8486403099391829803072) (lf 130305886871693) (lf 130305886871693)) (node (lf 1949932) (lf 16844898352) (lf 1949932) (lf 1949932))) (node (node (lf 139273) (lf 1116991671687872523) (lf 855774093315014692) (lf 139273)) (node (lf 101716973625493) (lf 864791188308672552) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 991297) (lf 6124994647185017716744) (lf 991297) (lf 991297))) (node (node (lf 85232590957989897410068490) (lf 109961632350236) (lf 972885277557702724) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 7379562415175108132908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701915) (lf 1130488178260787212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 5534689831825006821388) (lf 3244331) (lf 3244331))) (node (node (lf 29139809902627) (lf 136351656640566) (lf 29139809902627) (lf 29139809902627)) (node (lf 125907840311491) (lf 7896071254737473241142) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1130525562596212762) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 6051207677487115059220) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p38540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c9268d75052239c472e80671d3a0a8c0468283244e490c1d483b324313a769308e8b00ae495c74e8e5d04a2498a74ece8b00de0af40f4823f064e3a7412d924d1ae949b60d98154a4d70af41a1470f8e1e384a934c03d00e54936930805700d649a2387d24d01ca1c3c9358d748e1f498401182911ce2493415e8e5d1d160a8c92183a907661c3a921d26100463a2c12882911ce2078c033810105460a0c185823124861dac6ef870506521e3c74e83bf059549ae930805724d3495c03d5267859646ec118526590be1daa926d26100463a2c1488e7100ae495c1d683cb249a498e8d28d74a4c34974011525f90c21d3a92ec6e90dca0a6c14f80950572496292bc0230dd21b9406980d924ae0a6c92dc29f24b307ac14052578046035c06c83ad1d160ecc90880db01a60a0c37386e50156041c2348e13079635d47659227064e018c0478e5d054a094490c52538e0a1fbc25747ab90be1f42384c48f00d206dc06887310e6a1c1438687ef0faa12b42be842084cb218439940238f5648e47388e13244e008c06b81c9038a07047678ddf1c0248546de8103022a019404686e70dca1c24068826304ca31e40bc8c6f0e9a15fc38292518eb60752384c11500ca1c22011ce13004649440c8924f079638041d680d91b7948de91b8738a4a348e473880231732494419a8e5d0556078c1858e13244e3a749298e8b00ce093c1df823103a61dac42f875aa4ab486c3ad52538206384a928c02317321a9434c8343057a4802927c6e72497024c0c54dbd9b7a06540488d9497330f2c1d44023a47239c45cc8023004a01ac06a80e301ca47ec6ba8e011c2636f49268e8a97333a2c91c8e710f560a1471b82871b2a015c04882a317321b9c7099227249635d49268191016a035c908818b06160ca41938e011bbe397408a923f83c648fa926c0630202489c151808d249a07240e281c11d9e377c7009215022a0344384c7310e661cd438287090e1a1d6c3a7874503aa05ec2be8156a49b0a8c1d883ad064e0ecc3878e5ca497015c924c10700f5491e0e091fa97331eac91c8e7101b2037c15082bd1cba3a2c14282871c6e365402b80b503222e641d483b31c261c3c92052458236058a387c2510202489c0e987610e1e1e54168524380ce08c43b587050e3203f4913923f000a01ca920c07b1ae948fe033825102aa08c491ec747107e1dc2909c15500e648163a0885f0e312e661938e5d0f5648e473886e501b23a2c14282871c6e365402b807b1aea09444cd8267135d2e560e9813517271d74472c8610e791eae5c98b950f5623941b2921317320ec2472c7ab1d162e4c4ca9205138e087c71b82070492239472e8b99064e0ec23d5c995240a3a7491e821f1c6e0954745436181a21cc438287ab0dee0d8291ece9d132a4814352869106020c0c02d822103d239741278e8a9733265406c923c972b2e4c91f83ac97272e4c5ca8b98a47f265406c80e5247b0af472e8e8b04a209246ba8e3700a201ea5c9c6e70d461a640e481c51d9e377c76385250a062e4a91dc865108d2e663518699039207147678ddf1d8e14942818b98a4731b94916c095245946b604b91aca46f08c491ac7110ee52e5635186990392071476785890afe14942dc8b94a467013403d483390c620ca918c32902c548be3b980d10e221ce2910c6e7244148b615c827c843f087c00f8226a457110c90552299c26489e0d486e7035606b47008ddf244b024c91040c981960324911c1e304614886091818ea43f0b2c90ec0d10f1e486e42f8730a4330414165878f0e0a1cc4068848f1d8d36f60c88193032a36f46ca921780aa02d290ac49b1d8d484e07180e50761484606b80d90761483e03782bd03d208fa906c1c502c5482e0358080a41313a40a652058c4a4812903c06f057a07a41205205a3fe2732901c0d924030f2c1d651ff8dee273a8fec021006a08728fdc6e70757024c0c743a9875603a41d451f98dca0b0433d80eb07591ea6359840309d51c5e38b87a8a3cf479c3d751f78d66150c37141f383e607d435651f590ae1e76431879ca3e31ad48f851f38d8e107c28351f185ba0c0a8f7c1c9075a47b607685a0a3d71b4435783690dc547a68d880368f4b21943d251e790ca1e6a8f2c4bb09b9212e425868c8ffb21643fe51e39026206c3db51e18ff2202e432880aa3bf1a3c37651dd82e20e0a8edc56523b31a344078859109520164328804a3af12f42b251d58cfa1bb28e9c0310066177a8e8c6a10d261bb28e7c2b904f1473615b827aa397196c2058482a393194422e8482a38f14ac8e2c4b909b5470e00e803308293fe67fc828b22b147060358447010146fe0a38031044546f616691bb8ed6217c3c751b981ae036c2cf47bb90be1eea8dbc7d7236b20fc3a351b381c2039c01b51b183da07bc35651af812e1b946b991ad894211b28d5c2ff028d46a625280eea34f123425851a580d601ea8d1c11b029146863728c78a33f01ac222807ea33b1f44291c85f0fdd1476291869d0a3916766b5855f1ae516662ce80eb0b31466e10d8213006d466635186950dd9465e15d827ca32b07c413c482190c620828c9c6a30d2a464632f86eca31f1aac34e81bf03820d028c6c44d0ad1462e0958188a31313142638036a30f07c415b8246a30b15f48c1c4bd0ac50976117835104b9) (ReplayFast.packedGroup 6 0x4c1637f8d36a44306fc910530181261b9c980530381261b9c01d803d1b1636cc980c11d033a0632973c2db072a0dfa39ec73d10c21c6a94ccdeb0c6237ea064c0c91c51480e06b920281030144040459d8b3a3512064c2c12532032490052998582032437280eb038a19ec30792a6a4c3140c08a92e895c70a8c1528e3a844f01947378e69253206ec930418b87a6005a064c0c91c520b044ca8ae303164b9c1938de925fe354412b8e1700b64b240188226a5ff013c04052e7819238a44ca8ae30582485c96d923924ea1b941d483b1076603ac0e4867b0c1e372471d92e71cb60194151927f2577126c727418b8582068495d806f064e48441d8823f01ba007c05a818b12e94aee0d08e031bd2368c0c98974a42f071419483b095c738a416081c1248e0ec41d68031003a0c9c1b280811aa2087412b8e16953f047492349b981ae037490b418b831626e46bc81931afd26e60cc81951b35062e6ce8de3032e3602064c0c91c520b04040801d248e2654124818a810301ac372807b0102036c310867a831726e437389c300a24aec6f2817112e903260648e29247204140c5801d248e49d45718a9f04a24bcc6a4805700b6068c69c8d3d033225d2918c06d038a48c20c5d2390316491c93a8e29020a03245718a9f04a24bcc1138d44a5271b948ded2930cf5089e34886e70d46273c4e189b90dee05c44e689750dc2068417f814d044e17d42754ae39aa609444ca4a9f85820a9403386e503c64864245867b0bf246f4954418b9c520b0408280c9054a08a403392390dce1a9437286a3006200ac01992ff01ae03ac0e281c90cf611b42fc818b038202d493a812d25924bcc5718a9ea5930bfc10e4ae38dce1b945718ae725aa113c964418b805600cc37386e501d611b401882a50452019c35286a3030249d40968139043a4bcc5718ae725aa113c0c552ff806600ac0188e290582041406482a50452019c91c86e70dca0ec41d683b306ca08749798ae315ce230490f848b089e19ec23685f903174b2473540c99c520b0415292390dce06a4060928107620eb4185832907660d9496d809323f6062c0188025003a04740d3821d24924bcc92680c8a5d7383c0d68dd8a5c70b6497152dba5b636fc0d58dc0a50306a470281ab035a37ac9108dca8ccf4a0403387370ee20344333823884cb0344132877c8ef7217c3bd470d80a24702382c0670552034439a870d0ede1cc4382878f25d54bf604a82b90dca09f4140828303ba4862975d2eb24454bee06892f9a50a488a97bc8530edd4bd60aa8dcaa5e709241288d4c9c370a2c1438e1aa5e31d7c977c8530e3949a6033825124d14b9e07880fd1aa201ac97352ed8c62394a975c30b07520ecc16852e980ca0344943815aa5cf03f407b8d5124663612972c6e709ea140c2d18e5aa5c70bbc8f3837e8f5f21943d752e187b2122296fc0eb07614b7665286f7194d4b6e0d681b31bc54b6672985ff1d7d4b5e4308726a5ab487416652d38616488a968cde90bfe37e2967c5e524771a3491d881e8ddf1bbc69052cd90c21df2942d2850edd4b2e03392a8a593394c6b592a901fa46f2963c1ab032a4b16068809f25871cc442f8724a583016405c52bf8122013405a52bd80da01f495dc04d009e069295cc499093a3afa93bc7db0e2b034438a873a8e231dac3b987050e221c643ec9276a56f1cd40685277a4ee01da95ac3cf01a2108c39a92b390a61f52958c29104f94abe3b988170fb14ab603380691c9d4aae0ee8280a553078c11952a78d4a1a641a18b98a54b0f4c2818426a54717fc21152a180620a0294fc0670dca08c491181dd1cc24a7615c8280a537127473f522181264882941c06525054a660858115248e37aa94bc06501fa096c06887310e6a1c1438687190e8a4a56039800502a94a4e245927ea5230274165872710c21e42947c04f00f54a360328154953f068c3738d871c3637ac7028e6b1cde0a2c0ca855f153d4a2e94380d0a5074a0c068528990a61d12943c745250b214c39a52838e6e4a068da8154a4ff034439c82cf24fb1c443cb527ba4f237fc0dd8dbea4f306cc0db8ddca4ef00242115275811602346f5527390be1d02938c065007e03ec937c0732437034490d8718a4c3140c0ad5257857a01bc193823e8ea720fc3a9524381ae4802714c6e90cfd1c3e7148d4d085e38b2011c6e90dca008c93080910e1e489c15e829903e20a02914c3270751489e3878e3724c2495c72e9227049a490a913d229244d498e18583b324cd49368dd82caa44f489c74552439aea01348d252278e1e38dc72e81df24c2024401182830dd21b9414c82b9050200c49238e010116489c0829218a483146c0b2522785721b9493080910502009c92b848b242a03bc0e48ecea4330a9403380d1243e1cd41d9870d07521dbc18582308e1f498492b802305060a4402b8e711d160234151870f01c606a40e481c51d9e377c709921500ca040406887350e1a1dbc90c8e5d244e487c91183b306160ea2913c2512481486638781a924c2008c1488e71011a3a2c15181c91d9e48540e28ddf00ca384c08080d10e6a1c343a281c11c02045407480e303d23a7611f830b02a91c3e93080231d160a4473882a3011a0a0c3878191249e380474e9227057a0ec41d683350766377c03281b32431489e70992610046)) (q (ReplayFast.packedGroup 6 0x6a403187310e6a217c429875b0e8a05540868d9d26b21c040ea4d9d9b024c046ce472781e64e049ab936f038206a4031809d0e521c9c42988610e8a1ccc0ac80d10a060ab47525381a66a4d5c9b781c3038206a40318ead1c2239bc07d808d055a4e0406887310e6a217c429875b0e8a4d641dc8e88a703070c2478ec4a6af4d5c0e1830b0cca396c99a8e6f02da284407580e901c6037437386e5047e00d49b2846d1d9e18c476453578cca07040d480eb01d2037403186e70dca4d5c99e8e471c064aec9bb8e3b26120a04141803503d611b470b8e53011e38fc1dc82a704ae487a9bbc66525764dbc0e08e47267a05b450881a901d603a403186e5011a0ab4068873510a61f549bb8e530c62397433d85f9254a393a9bec03b007a36149808da2a6ef199495d936f01d6037403186e70dca11b472783cd07b2140c210842f1c954d5e9ab9371893e4d9490a5357a66a4dbc0e093710faa1f5c429883f0e6a1d1c9bb8e6526ae0abc9b28eaea6ef4dc43ea88530e6a4cd40d4806326fa381407d9377011e4d94068937f856a39c29bed3710faa214c39a81a900c6023415680ff01a14dee1dc82d0a6f33a9c1878e96a6e34dc49bbd33506164dbc0e181c1244206a407580e901c6037403186e70d321b94351823f006200d40c6846d0322383c7538e6b01f6023415680d10e62217c3ad81d31d7e14941c883890a0631a29b8d33506164dbc0b68a1101d2038c03193710c6209142fc92a51cd14dc6185936f01d2038c03182450bf24a949b28ec6a6df19940b68a110386070491081a900c637246e08dd11bba4cd407d935f1b96023415680d10e6a214c3ea937106164ddc6ec863126dd4dde07580e901c6037403186e70dca11b46eb8035079a0f641238dd30bf24dd62178422a6e717e41205371a442070c6ee935f038237443328dc9266a372c1568dc101f606a4031808d01a21cdc41f87c11b9e0ee41cf86f526df4d946ef53698b5a12ca9b2c0eb01d21b94955c60f0cf5243e07480dd0dca488c11892ab1b95199691081c10cca37441588dc101f6243c352869904520d1c03183c71b9e09441dc890526c91996332935d81f604147034665921e48840e086a50d3208a41a3816d1422070c0d480eb01d2018c9ae8251049a39e47448e071c3e199441f87470ec24da49b59358a6bb243c0d4935d0562484a9b6c0e901ba1b949118231252b4aac702521380c64a5440b8773046200440039212a52b018c390874925294a169428236a6bb243c91081c10d4a1a641148347038606a406e80630dce4c0c7048ead01f601cc38c871d0e3e217c429883f0e821d7c9b4815502b230a4085858326b94dae3738c29071a2fc29b4c7610e8e06a406e80630dce05540ac810b0afa4d760c6819103a94d660d480dd00c61b9c0aa81d302164d62487c1c1121e0c5c9ae936784a239e292ac0d124aa0762487c1c12442018c6e08dd101f60ac41e3935304a20ee49b2890f072a24929b2d2211b8207046e883b9038637749af81a926c703449b0c73110be1e3c168535f8936375a9aec1c100c60c5c9818e0901f601cc38c885f0e621d049ab935b854a39e29acc19103194d5e0e081c31d5a06a403193571b6604340ab85031d494d5e0e08e0901f6070c75681a900c64c046c5808926ab124406853539cf20c5c6e746658556078c04686e50e6e1dc406882390bf2199433d92151d9d4d460bc932f269f4a243a84781902e1e0270fc6e51c3e398492cc09524b14cfe2d6933ea69b217c3f784b2a69701b40e3851302c94d262368e828f9b214c3e6534783d60a6a9a2c11b24611f6e3e287daa3eb47d498752c3a58603429a1c057052207ac10e53418e66034299fc4910a47034425985230e611cf601e806301f6064c03a873d02694cf607d8e02a677043c0868de92442372299cc1a9249e4b6a99bce6106f239e299ac09526194cce97881d2a4af07a492b520d823601b49065331a5de1ca2997c11502a94cb61bc826aa65715f46935327811a09aa991c6e9053d4c36372932295171bdc5454a11a6324c9c9868a108f63218c3d852ff80c603ec0d681d302aa329e944875e94230f2c99342eda632329c6f782ed1a8a096c1288df11bd20c9c6f983c714210bb61768d9b0dd201ac027807b01b24bfc33f53298fee1f143974a118dca2842176c2ed264f1b9454586fb144d1c5638a87f6a64b0e349714a11951628441c68a26a64707c415b828085db4c64176930d86d24c324c7c9e714aa04cc4c742eda63204bc9918ca70dca37c4992835b05da2a246f291eb0e1a351412d8deea64b1b944f353238d221a941b28302a60f4c1c69b5321803a01340d3818ca63f035c071928ea6371b945085319a6364c643728a26a6330f2c1e3931907624c761608e28a6330f1c98e81c1038a07246ff931906e14c761b5930da63a1b94986480d90c6203298ec6e515154c662bd86e70d321b943518a8b14da15fc2c48a772632298a98dc6e50df62a2a98cc5470a3d4c5e39c80d0a62b37cc9108dd08ff7218c3fd531385b20bc2988c2d906fd329e37289ae98630a047324c0787661b9460393112341301e3728c0707120e546534c078dca30c41c68c06a6230e445fb530f85b20bba984c0930dca4c22986c6f715114c2e0e083b0a61309fc13e803101d247ea983c6fd1a59) (q (ReplayFast.packedGroup 6 0xe2e373936b07120e4463842358dce300464a8395187108ae1c981c9046a08ac07580e90dca38a433d8e5b02a61a6435186210b72393c29285ad0a0610cc659422b839203ec1d081a901d6037403186e70dca0e2c6dd875f0ec2214c41f870b0e3a1d1439b8795235601cc128822d045637bc744808b022a034400b8497079a4d228d5c0fb0352018c001800502ae46ac128822d26aa3a228d5d1ab1d12140c73f51ab81f64cea6ddc1c901f606a40ec8dbb0e82217c3c792a723564cee15282d0a54f072412891ab8b5a3a226ddc1a901f607640e483a100c61b9c6dd82511bde3a2408a81570afa160c5384dbb835203ec0e9819103b24cec1c5830b07520f2c0e483a100c646ac04581151b76055c3c98797254e214c40b8e890e3a1ce41528079095203428d5cde51bfe4a9c0ab810b021a366c02d91aaa67703ec1d081a901d2037403186e5049a4a6c38c871d10be214c3a0875f0f2607640e98dbb1bde0a941658283050a09f46f54dbb832207240d48115032606540ab92a71d12364c6dd82a505960a0c4dc52a78dce15f42c18b50a537018c126803f00e50e4e94d839307154a6e1c981530742072c11a80fb0352018c6f48e47022a4cbc94d92ff0e8a36140c8819310a6368c3df89b9254e38ec1568d0186f20e6a1c9c1530742072c3528699068e08d407d8d011bd2391c187929b1b0a0e4c0c881931b4626e495383a11bd2391c71d82ad0506368c721808b0352018c3748e3f078e0a6417f836f26063974249927ea60703ac07486e50c3e19ea953c28300c60a4471f8e17054e095c01f82cb00e61d46977879287270e846f4823501f606a407480dd00c61b940e987510ec20e4c1bc883f1c761e54140827d03d60a0c71f8e1704ae0b2a94dc3a11bd2022c11a80fb035203a406e80630dca06540e987510ec20de441f8e3b0e5609f4141803b01391d4608a808b0ea205e2680cd01078e4a6a680c3a1062e37cc0458c3101f6054c0d480d701ba018c9539303007200ec0208d8b1d4202d405b828308fa4d4c7538251054a123490f423581f6054c1d081a901ae037403183b3046a0c2c1d48d01062e37cc045929b254e30c49818039007601046c58ea1016e11f49a98ea704a20a94246921ba43601e2981c3a11be6045404580fb01d6037403186e70dca01d438c885f0e06005c1e6846d1d4e0f4c7524c3181d2037437281dd03c630c294dc30b07520c5c07d81a903224c0c0ea875f10a61c7494d530387420c2c1d483171be604540a981cb0352018c37385a50b3213d40ab874110be1c6494dd29b254f10cc752529b86160ea40a980fb00c601e412893528ea31b9c3a8874f10a621843a2875d02ae07546cec4f50b4a1662680c3b3046a0c2c1d48e4707120e4450a423581f60e840d48063046a0e2c6f4808b265e1d043a3885f107e1c6439b8d0101a2367470b803f00e6095c71f4d9d81f6035c06e80631b3a01cc01c803b1b0a02d471f829115c536761628e3e9a034aec72d81c91a02391a603c0fb04a20a9490946658bf219ea1c5c0fb0352018c332808b265e1d043a3885f107e1c6439b8771180e094412681a901d603a43728e1f03c60aac0688239253617e433d8e8a846b0e2c332808b00c606a4332932f0e82217c38c8c07049a09443a288530ea204540c880e9046a05ec0bc855f1c3e3a2413081c9266d301e07d81a901d2018c9098073054a0aac01f8e1e8ccb03ec1d081a90cca484c4a1c2a51bdd19961d082511bdd08d60c880fb074206a403186e7046a20fc3a38761265e05640ea84f50b4a16646fc85031bfd08d61d0819101f6054c0d480630e3e08d403982511bde199408a9350846b1dc439b83a1034603ec0d480eb01d2037403186e70dca010411a846908fa02cc759827d091e399c15580d0846b001c11a870f84a23a0a11ac0fb035203ac07480630dca484c11a82b1056617e4753867b244d19961d081a30342018c038807300ea09441268e8300aa03ac07480dd0dce1b94234846d08fa1c3c059803504fa4b24953933687170e840d1819101f6054c0d480eb01ba018c37386e51bd2022c08a932f0e821d1c3a2885f107e214c38c87370ea205e40bd838b1ca611a423e8e4f1c9610cc02080748717022c0d486a50d32157c72d81c9068e391c603838b089e03421d0c1a901d603a406e86e70dca07040e1866526de4d5c1d08e471cb6380c9bb8e3b26120a041418031006a063423681911ca6023c4a18d01877238fa4a1d37d267a074c97f8761267620fc6d1872b260202746c243a1a6de070c910933527021c9c9b883a08e4f1a64351808d1c0a39a428185250b7216b44a143a1a7024cd49b781c3038248840d480630742399470280fb1a021c9c0684d01a66a381434c86a30b72149473485ad0a0634041cb8c648e4f4dbc99a8e0501f6070473293570e621cd442f88530eb61d149ac83b91cc10e8607f935726de07040d48063074200149818155055a4a2a1d0c0ff27024d5c9b781c1035203ac07480e301ba018c37386e5074206340188033021611b40aa8747107e1cdc3eb80d1055a090475385f9254a3a921d0d35d03824e0c0c8938126ae4dbc0b68a110352018c06887310e6a1cdc6ce885f10a620fc393875b0e8a1f04143826702b2381c73c81d50b060e829c1c2ad054639e26ced35726de) (ReplayFast.packedGroup 6 0x15ec34c85250dce31c4634855f1ba7140c6ec4dd194224a647004dc58c62115a6dec2ad26fd3256185823e8a4716b42914c31a5de1fca5bbc0630a06055c8db84248ee718c43788c7888a30ab41bc8013002a05fc22882708ee3140c974474980c600fc12b80730e3a214c3c982cd26f60a1473247158e620342377c3b906f22dda115ce2926ca08aa1d0d383054e39921c9c0d125aa1cc442f878f26f639941428e2484570e840d480e901ba018c37283930e920714377822b1bd2380c7238e5b2576022c07d83c71c7e0ee493f828304fa38ec2dc839d86f216b461d422b81d21b941ce839301ba018c11587151c2203ec3b98e89077236ec0ee81e30ee11dce38a839304a23a223b8c2811cdd1c5637780eb01d21b941ce867b0bf20e840d480dd00c61b9c3b887151bc603ec3b9890f050200d40ee846d0ed6023c6fd490fa4ea37ac0f1876a8ee7126c6fc47158ee21bbc07580e90dca0e7433d85f90352018c04587150ee603fc3b5849b1c191dce07480dd0dca07740f1933a8e2b03ec045877104561bbc1ce81a900c61dcc38a80d107724d823b9c0e90dca037424d8e7f077236ec0ee81e3050239a23b8c2511c0e03ec2488715874237bc0458e070dde06a403187151cfe16b421984b284571bbc07580e90dca0e7433d85f90e9207141c9822b0352018c98a8e0918623ab404580fb09224d9c3b546ef8e92071437782b126b51bbe3a481c51c8e0a9c71f439d8e9207141ce83bd877a0acc15a8e46877b39741588eae873b03fc3a481c507260e840d480e901ba018c372839d1cba38047098eaf1d9e485404580d10e62217c38c83bd1ce20a040f5929b1c6d0ef61d08e01011606a4031921501a21ccc430877d0e9e03ac06b80dd0dce1b941bc81e304d60a0c6de817902fa004c2af8ecb08d211b4763846f07b23aec2178708873b03fc3a481c507260e841ce8e5b1d5a37fc1de8e6f06f21bbc24e8ec48ddf0ef473781e3074237fc04581a901d6037403186e70dca0344399873510c2214c3be87d504e218c4764846d1d8a0f341ec85ff26ea3ae21dec3a11bfe022c0d480eb01d2037403186e70dca0a0401a81dd03d611b471a8ec9049a12643b585ff1d890e7607f8749038a06a403186e7093e0f1c1ce86ef0116034439a88530faa0ef43b88e031c8e394c71f86f50ee51dc6074890f0ee209441268e1e921f07141e380e901ba1b9c37281dd03be30c41408e1f0dea381473587738772157c64a4771893e06a4031808b01a21cd4429876f0e62217c3c781c5078e08c4185890f0dea1dc43b98e0f0abe0e2a487c0e901ba1b947328e7904fa1efe14182cc8ee31bd43b983b90ee20e2a3b9c08b093e1b9c64a91ab0ee3157c74146ef8e9207141e3849f074206a46f48df31bc637bc37a8251077224948d5439d8e92071424f83a1035202341ce8de91be6378c6f78251077246aa1dec0eb01d2037403186e70dca11b401a83cd07b20a047338e3b077a39a21cec0ff07390ef62ff9374873b037407586e70dca1d240e2849f0352018c04580d10e6e20fc3e0839d08da0f3439a88530faa0ef47018e0d08664a8a1dec3930e9216e437280dd0dce03ac0e2849f0352018c04580d10e6e20fc3e0839d08d211bc398885f0fde0ef437a83790b5a31ca1decea50b5a10cc256439d83521b9c3728771073a1bbc753439d8dea0de41de839c8ee31b9c3728e091c1e0de4318855f18dd1d2611583a11b7e0e4c6ee80dd01d61b9c37280e90e92372c140803508da37642af8dc903d637141268dc10b7216b45a6476ba45e08ca3a4c22b072637749af8dc90e920e846df808b035203ac07480630dca0aac3df8ddf0cf617e43b582330ee6205c39c87708f7f08ac6e482ab072637749af83a11b7e1b9c37287bf1bb21bbe2af86310ddd1efe1d08dbf011606a407580dd00c61b9c372846d1bae0f341ec85ff1ba610bc21187d510a61cd43b8c0d101f637021c9c22b038e37241c9876b84a2373a1c9c22b038e07246e88dc107260ee46e743938456071c6e487490392374415880eb01d2018c3728393046617e433d8ddf0bfe375a3a4c0e901ba1b940ee81e30502372a1c9c0630456071c0e48dd1074236fc6e48dc101f60e4c158876b10be1e3c16893528727022c15881a901d603a406e86e70dca243c3b9876f102e214c39c87bf01a20e6c1bc8dcb050200d4236848d1bb108ae11583930e921dc494a52a78f2a08da94ac3a11bc51d2611587491c1146ae159806301fa4d8a6ddc2a501d603a4372867b0bf208cc3cad1bb05a11d2611591ab1c221d241c98dbb254e0e846f1808b035203ac07480dd00c61b9470380fd0f2a384c33d85f905a21e4c429876f04664aa494a533b850238123cace07093e4bf43828e048e9308ac1d0879523561d246f151ab839238223a4c393045636ec0a9822b0f2a38441d9839323561d2499d82a526a54cee618808b035203ac07480630dca03fc24880d10e6a214c3b782330bf219ec75785ff1d49212643188490d191d2661881a900c64d6c3a48230a3570e4c11583a9061646ac953c2a51c0d46ae03181a926da1d263b988170e924cba3cac39302a61a9434c8387068e1e5257ec38d15f91dc618b82b10352018c9978747107e1dc49b68dbb84a2381a600c5a509651e5618b89ed071a28021c9c22b1c05)))) (q (q (ReplayFast.packedGroup 6 0x5be0c58ec90116018c07f848d02de0a8415f82c11d12396c7568251036a1d220b7c18b1d9212340b9816f1cde48643a34e1384a21e523a3c6e50cf617e40c58ec90456384c75683b10e8e3b140bbc48d00c60f4c0bb4e138dca19ec2fc848d01fe022c03182ad01a21ccc39a886110a61d3c3be87d508a23b14547c06302ef10cc211416f8dca062c07f8177011608ac03186e9012a4c3413e82811cb60a0c01381eb01de38d41268e89053e0a9496a80a702de2a3a0b9c18b1d92038406d8ec507a610cc7168ead02e639bc7099219835638423cac7952445384e219818b1d9203fc0bb808b00c6384c1518e889c271234709474786163b2424680ff0116018c3ea87d710a620fc39a874701a20aac72d8335265e4cea0b9c22b07620c2c07f808b00c61b9498682811cb607740f58e35049a00fc03b871910be1c0c00b817325f538b60c58ec50866036c070848d01fe05dc0458063036a312473782ad1c270344398873310be21843f7877d095e11bc226847108e609bc75c8d9318cb0a0c9604c4980c61b9498682811cb607ac15893491c69062e0c582c1054203b406f855f0dce1b946248ea51d4e11a4236846f079a4d5a624c18b057e0a8407680df0abe06dc04586e70dca3124234846d08de0f341ec8c649c1b4cf40684c65836e022c03180ff09224d5c0688eb30e6210e49294c4980c63a0c72980ff092209443a4c0d10e62217c3c7839387760b420c5c18b02ee08ac37386e90dca0e4c3a4867b18ca025c234846d006a00a401083d901de122405585b90c32188411093650866313c2bf8c4898cb1b943a4867b03160e4c2af81b701163a9c91b933b022a2afe11583b106163a0c30782a3247e394a3a4c17703160e4c2af81b701161a6435184a31d7e48dc292933b1c26140c2bf85b918c90e4e2af81b701161b9c37283930cf61d2404b846926b611b42378e69079a4d5c730860f15c51d267538e6b01fe124404a930d1ca63a0c12892fc8727022c37280e10916128c7538e6b01fe4c341408e5303d638bc12692fd1d05062e1c3822b0dce1ba4372818b04c20ab41c98097094611a4236867b08de00d40148021079a0f64077848901e202ac30c822126ae38b470687491cfd0e4e0c582ad0726157c0db81770116018c372933b022a03fc24880d10e621ccc39a885f10c2214c3f7874f0efa1f540bc9359092203fc07080e701b63afc2199219157e09aa9aacd9105361bbe14386ee872701b41c381b702ee022c11580630dce1ba4372818b04c20ab49aa8097094611a423680ef0cf611bc01a8021079a0f6407884890156183c30c822126ae393c7068e7f092209441c953558abe06dc04580630dca03fc24880d10e621cd442f88530fde1f549aa93598cf617e475f849101fe018c21984b30afa10929aac08b0abe03fc0db80630922034439a88530faa1ccc430877d0e9e1cc442f87ef00da08ac07080db1d7e10cc90c826b157e05e4085801308424d4e27a8164a433018c0ee801503c6108c9b98e52957f06443748283157e02d405d805909052afe24886e9090a364404d8c570afe12b20c5c55f036e022c0c5935b26a639a20c5c49126a23afa0bbc17502e205dc90c8abf26aa0b040c58eaca6ab3774115818b1d5a0ec41d6830b07664bfc7084797902e1e5c1684b77805203ba55fd35901161b9c372935d012e128c234846d08de0f3455f82a105824d547524abf8dd21b949ae80970dce128c234846d07b212241e68021005200d4237935b26b248640bb8175045619ec07785f9015602a430c862104422ddc55f93659d4a38b473f935f850a03225bbce691b96126c2198b76a6bb4d642af921902ee05c4115933b1d4e0b041d883ad06160ecc97f8e0ea4870a8c94b521982ee05d4115806d2432062c75682c1242e0ec419a8e5b1d36094c11582c107620c2c03180ff25f6490c76452fb811612349ae8e6f05564bea9aec48d01164bf4744418b81161b941bc8e6f012a4c3415d935b0502396c76481dd03d60ac471a803f00c603fc24680d10e662184383818b1d894866036935926ba3a94160822b242e157c0ba808b243248dc921c0970946490a91bc491246d48669ac855f02ea124490c535d82ea157c9ac849b2432022c37386e5246e025c251846908da11bc1e6935d05424d5a9aec6e90dca022c0ba855f093648dc04b86e7094611a423683d909120f34237806d045603bc33d80a90c422afe0b8843326ae09a455f52378456018c75382c1242e03fc1d88e9706160cd472982ab03c6094c91b80d0a43301b41159219012e128c9ad8e650582485c921d24301dd486604586e51cd63a9c04a82b9261a09f490b80ff0502394c1418e9703ba094c90c8e82a6b3157c1bc93591cd23afc9adc0950dca0aec14080350dce128c236535986f205d49a9c49b0abe022c37386e526a2025c251846908da11bc01a83cd26a64d5e045935581fe10cc38453538dca0a8415382811cc14d4603186e51c1e39ac07d8095261a0aec14084331ca607ac1588e2f26930344126803f267b1cd4977807699f31a8c34c85250dce39946e58e6f1ce2140c37a8cf88e771cec068477386f21b943b9533b9bba157c6ec52bb89263b1a951cdbd1cca0abc757529989d2156a94ace050326369a917c46f095948560318156a357007c1204e138d46) (q (ReplayFast.packedGroup 6 0x36c07084330116018c9c180d10e62217c3f784b3095e4d242378e471d4e39e4239847104a24b546c58c651d414a56251816f011608ac0318e611cca0a9c06887332562218427a85030e9e4a546e5536581a24aec399535d994e07626e2c3d31b894d66210801307a6056c6ec53578dce31c4635858318c54d460da8ea4a6373a94734931b1d894d360da81b71d594d260b786e725620de42c18c709c6f1cd442987d50e6621843a78177151e38dc7535285a50a034299ec2ab24454c6e1bc86f318e14b663e992bb90c21f82234c09708d14ae603180d10e62217c38c8077000e1daa759c0631d654ac603187330e6a2184429874f0faa38dc210529581ce05940da80ed01c2022c37280310216046c140817f02f60de494a4e37836a05bc045801307a605fc1bc935082df03fc71b92190dd205bc33f426f81a24a1c0ab416f82de09bc73f92ab854a393a137c26f1c6e05bc75292a78456018c37282c1075a0ec433d83b3061617e473f8e4f04a24a9a90ccd9d1c513ace03a8009084105be373816f045638dc2cf85a50b4613d41378e291caf10cc24780631d660b0472b8421079a0f4c75d8ea6a4130cd41d84eb3891e1b9433d85f91d653aee37386e51d6b025c2364eb3884a395e9a687d09c6f05bc3748da3894a19fa1ddc2a9056638fa137c0ff02de09bc25083bb1b4638dc725c6e509264aac7634e37812e1b9c372816f094211b41ec8eb30456167c2d2846908de393c73f82510082018c21c80770e3a214c3f984b49b47123c1dd4749886a10bc75a43bb8dce05bc115826f0942167c2d280970dca11b41ec83cd08d211bc1dd82ad036a022c03180d10e621cd442f88530fde1f543a48eb31b2b10e4256426f84de123c75f83bb04de0de4227931a8ee70ee46204451a5e20762137c3bb04de11443b98ebe88a309bc0b784511d8e36746ca8ebe9b3b1b949554d958dce05bc11584510b3e16941dd82ad011606d403180d10e6621843be873110be1fbc1bc8e4f03c609c422691a69803018c2fc876b04a239fa48ac1b501163aea228c4a51d8d09be13783938cc238a2137c16f0dca0e4c1378ecb094a4aaa137c3bb055a022c0da806301a21cd442987d50e6621843be874f02de08ac37384511cae09ba1c9c3bb055a022c0da806301a21cc442f878f07260eec156808b036a018c068873510a61f5439988610efa1d3c398885f0fde0de40b78451180109be03783bb055a022c0da806301a21cd442987d50e6621843be874f0e62217c3f7837902de08ac37386e508a210cc0bb8749084217e4237844d08e613d48d5891504de168c14180db094a02e46ca4c018456018c37384330e92108422684f504e2168c0f184a51cb91d2603186e7086610846ce84ac877706d40b7808b07761d2455b935b091e4aea55bc48f1cd11d9e1dc8ab68e931b9c11584a10b4613d404b86e508da0f641e68029070e018c600930d26b60ef406887310e6a217c42987190faa1d246d187671c9d368e0318421084e10bc2ff8e4a98031b9c11584a10b3e169404b86e508da0f641e6846908de39a47338c01085e1f4442f87398fde12b21ddce37257238dc15a81b502de022c03180d10e621cd442f88530fde1f541dd93351cd639a403186e707a61ce2600c22b00c61b9c6d147398866108427a8c010b310eee71b816f267a1ce40da808b1c9e0ad403180d1077603943b3c0950e6a214c3b7873110be1e3c15a822b00c61b9473f82510ece0a0c13f803103ba08c4185831702c6375a3b3c2b505990eee04a86e504fa0a0c398885f0f1e0ad473f825107760b2a39cc095056a022c0da806301a21cd4429876f0faa08ac37287671ca64b647418251046608dc0ee801506160c5c14084271bb2039439c47678116018c068873510a61f5411586e707a64ac471f87671caf03b46d1c5a309ea48623b3c0950e662184383873110be1d9c38c808b00c61b9413e82810506007c01881dd03d6385c01f8257002e082c03b810f05d210d42178da31cae482472552b180c6034439a88530faa4ac299ec2b5011606d403180d10e6a214c3ea8e6b1c7639a4958c5ff02ed38de0b7922f1d9612347388095261a39741c383bd036a022c03180d10e621cd442f88530e321f5474582511d8e0f4c21980950456018c37386e5084201dc27a803b007e168c6ca8e3701da4ac2917c6e5094a48bc955c2bf255548be91f92c1245d4cbe12892fb862e484a960c48f091a3afa91fc2a7056238fa917c4a5036a022c03186e501a21cd442987d50ede48bc7349237a46e0aec332523780c61b947278e691cfe025415d828104a20774119522f8dce08ac25285a309ea018c9a883d3243310cc2104ebb822a0c5c974416f82de38a2757c433012e018c37386e51d5d3ae6068873110be1fbc39a88530faa025c37386e5086612cc257857d08de10841e6846a9d5f2a3c21283cd0afa48bc2354e3586160ec25bbcb7708d938b60118eae8e93018c72e8ec71d163aec1288041085e01da3a3c46f095d1ce627a81688e1f034439c8817108219aa382c2510e090e4e7298e8304a20e4a0c5c0630e1e488a0b7c6e70dca062c0b78097094611a42368ec508de0f341ec8eb9008210bc045806301fe123c0b982a1057e0b047448e5b1d5a09440da8e0c82e7123c07f86e50cf617e4257919d151d) (ReplayFast.packedGroup 6 0xa04910810b0cce02343528699068e1dc41e38234997f033c2528b0f01fe122c0318def1bf637fc6fc82a7011e10cc068873110be1fbc9b48de298df27c451d8395140931260678dd0956f023497447d59b964bfc7024667891603b40708063189238ec6e5808f062e034494392f4894f033c6fc411981da1b9407086e70456063c0188281021648840678a110d4a1a641a384a7094204640dc8ddf1bb218c46e541199b7a03fc24580cf1422018c3338ab7011a034439a88530e8a046403185ff1bbe0c5c0aa46678d321a8430b80ff091603b407080630fc23b2c7298c491bb2078c0468666894f48843528699068e03b437280e10dce08ac0c78031050236f40858033086603fc24580cf00c62c3c253846b08de31bc3ea8cf9011a2442637c0cf161e1a6435086171b7a018c7678e6f1cb6377404685ff03c6199e18b8667185d1f566de80ff00c61f5455b808d1d712ade73885ff1c751f5634c86a10c2e36f407f8063156e02343ea4ab79ce238ec6e586f5062e30ba3eac0d10e621cd442f88530fde1f547574771819e129458784a30916038411586e7156e37ec7648e532442063c6ec810b062e1dc2636c42118cb1eac38c4c01819e08ac37386e51be639940498c009893033c11586e70dca37ec7358c01a542063a55bc0cf1422113455b4b0f837206f46ee92211bfd2ade047843300c6244606892530e611f86031808f24ee05da067c0ff019d0e2e1dc8c38846b0e2c11a43bda6b64b02169c06304a20b4a113c2c107620c2c1d683b30317018c709416f89ea168a08cd2ed1cb9045e38c8078819f045c24580cf091e124c7638e4b254e39fc249848f091a3b1c0b786e71c9e3a9475f825126b62c3c55b41178dd219fc0c5808b02da08ac08b82c107620c2c73f8119266a36741938335094a3a5493d8dd7248639a208cce7f02324aac953411984560b041d8830b0116018c2528e4f1d8a094415281b725fa034497c8e68822f062c0b786e7022e4cd46ce84a52635045e0c5935103163a940c58e7f0cc205bc04580630dce1b9415380d10e6621843a7822706f231bc638817f0022046408b83bd18da171c36086030f2b212441643bd9802393a113c08b00c6062c73f82a701a21cd4429876f044e39a43729236844f05bc04580630dca038407684a5269a393c75282b104a20344398873510be214c3c7876f25aa0b44141838b04fa0c2c9118e6883171ba433f818b086605bc37386e5044e0b0433d86210c3e32fc37b8cbc844f062c6ce822b0dce089c0da934d0b46167c134c4f50b4a395a113c4330116018c113938301a21cc4399885f10c21c643a78269077a0de4723825100f10ef60b7808b00c605fc002807484d3022c031938301a21cd442987d50e6621843a7826102de08ac3739337122205fc0858013022a10849a98dce844f089c134923f054a391a134c227031610cc04580630dca0344134935b0576199471b42698116018c068873510a61dbc39988610e9e1cc442f878f0e3205bc71d8e6504a201dc002800702fe08c41c482d0844f39e4730935b245e4dac744418b8dd219fc0c580ed04561294113934d241249e2113c4a3094a062c99a80ed086605bc11580630dce1a6437286a3077a0eb41d883b306160c9c19a8525044e1f84151879519ea09a463147e18866022c03180d10e6a214c3ea874526b21e543f08e9b252e37723f0cc651ba51e5674485031b9d089e7378e6b1b960f4c11385030e961f6c21043bd894612940c580db01da039c070843302de022c03187952706034439887331c6e217c43085f90fde1d3c8d584b3095e11bc1de8ec91d5a11cc1bc8d9302fa064405b43bd8e6a214c3ea843302de018c37385a726923aac75383d308e210841de8ea08f2b128c252818b266a10cc0b7808b00c61b9c7328e6f1cc239ac15383d301a21cc439992b110be218427b87ef0fc239b422984710966399c1dec583088232fa0c5c6e9031619fa1ddc3bd0776489a0c5c0ed0456018c252818b019606dc9a68e5b1d120eb41d8825107660c2c16987951cdd0b4e07680e10dca0a0413e81dd0506499a0c5c4a501da022c115806318920ec4185818b1cb63a2412882a501a24be4712418b85a609840c5871d95c60aac71f418b85a608ac0768c4907620c2c1d683b3094610cc045806301a21cd442987d50ede1c74632818b1ca53196045806301a21cd442987d50e6621843f0873110be1fbc219816f07a605dc22b84210bf213d49498267096616949ab471d845603b41d8830b01c2018c71f8e83253e0f4c12984211cea140c90b8dce85a703b41158c49075a0ecc25180e10866022c03186e518ca0a0413e803103d60a0c7128e1f054a385c01f825700ee1c74429879305a5387e07680e70456018c71f8e831c3e0f4c01f824d00ee1c6442f87d1084213d428181651b9d389637280ed01c208ac1d683b318ca09f414184a300c6034439a88530faa1dbc7129293243e17e412881771ca5389611580ed07620c2c0708e3f1c3e093494f4c6580c6398471d82a504a24d8a624c4a501da0384219816f01161b9c6328e5b1d123ab41288c491cde2c3e1bc8b0e98cb03b407084330116018c3728c65252a0a040f5936b1c8e39e471282a504a200fc706536b8866022c031923f01a21cc442f93678fde16ac2594c658946))) (q (ReplayFast.packedGroup 6 0x16b4649422b878e1b9c35286990dd212140d1822b094a167c2d185bd0a2604661a3811884571ba414d86e70b720b4c1bc822b0abe2acc6298c6b18722de404d81d11b010b4e2dc8e611b0e38147378473077216b4643418fa47e06d404580231aa2354c6ab8067020a12340688737107e1f041bc81b500461b9c6a4818f077212942cf85a31a0216f418b85131a8109a675386e90dca362c24281a308e60654561422781ae038c01192331aa504663748485034609a41bc811905a60c5c70182271b090b4e6e082271af509a67028e3b1b0e372c2398195062e2aa2115cd931c22089e0ca84731561063e2dc80230dce16746b98d490b5a31aa08cc6e70dca2fdc5f8844d17d9045e013801f00f5033e96180a0819b2a941c88aae8197008c0818d48810b014c04240c1809a4922011c1170e0a045c11586e70dca09a404b8023031e00cc23680ed09420eb41d883b306161d22011c269012e046406080cb022e033c11586e70dca37a46f780231bd60ae41d683b105020ecc185803505a611b2011c0cf1bde37a41288df90232033406080cb022e018c113802325a2129c95442278232030406581170456089a134c11704561b9c372871d0126063c018929d0e3a488408b8269004604640678a11250218c49754269822e08ac08c80c101960e1c37382c1075a0ec41d9830b0e9212942cf85a304d24a9a3a4c6e7012608ac0c7810b249e064491081190e924bfc0dd8e108e9337040d88ddc8e3b046406080cb022e033c11580630dca37a46f782510e3a025491c82b905020a0c1d683b103ba498a38ec0cf023203040658117045631241138dea8233046407f87d10232025c11586e70dca1c740c7803308da03b424584a307761d2238ec119022e033c03186a10d3237a46fc8def04a20a9464a80230c2e12742ff890f11b64bf208cc11702321c1611582bd07620c9c900411981fe045c11586e70dca046415083ad07620ecc185870501264884927818f032200c408582810e3a1f52382c0cf128637a208cc11704561b9c37281190126063c018929d0e0a045c3b7849300451dbe382848b0dce0464049822b031e042c9278191022e488437282c10cf60eb41d883b306161f549538495157e3762382c119022e1d2415c8705011a023c7354705819e284408b81190e920ae41608b270046018c068873110be1c643f086310e0a394a3a4c6e7012608ac0c7810b0062493c0c89221022e018c37283ad07620a041d9830b0faa023406887310e6a217c429875b0e8a074c0aa8dc08233033c6f78dfb1bd2123412880cf1bf6023c08b822b00c6034497e8735189237ac42982c10ede4b4c1d84117819e08ac03186e70dca045c6f993150126063c07f803100660464753846d08d63a94076848b094612842378c0105024a8c756808d03761d240684119819e045c98a8df30dce024c115818f0216009401880ff1422023c08c8e47266a39941d086311c5a0afc636874103763ab4637c4a51b391d06031874101a131b624a8ea48e83018c39a88530e8a3a7208cc0cf022e4c5408c81ad1c11046608b8e79019e4c546f986e7012608ac0c7811d1b6603fc934871910be1d0439882a5011e042c03180d102ae122c24b84f50b463ab208bc11702321f463338e288e931cc442f87ef086612ba333c4a31b3904663738117019e08ac03181190182033458784a10b463aec63784f5079a0f6491085131bea37bc6fc8de90e9201041288c6d00ed046691f80cf023239fc6fc8e4f01fa48843e84119822e48fc64a86e50dce025c1158667031e00cc08c846c8ccf48fc64a80cf00c638046f78de925a2127407e8251121e199c75d83d91bea10bc95c8711001a08ca333c0cf1c02127496886671bd13256067822b00c6128c9ad8ebb00660f648fd8df51bde37e46f49275008210bc07e825100ee1c6442f8731091e0342638c3b903a52c9e7418e610c623a2a08bc1171c51199e04a80630dca03b414081dd0466129e2198710822f199c6ce8117094e488407f923f1cfe393c63787d1a65e375a08bc6671b3a199c08b922118de03fc3528699247e0d1c3e882bb164e3a0c729932f1bb131be0dc81af1b812c9e1e98495011e48fc37380930456063c085922100c6034439887330e6a217c43088530e321c1c3a2876f0fc22c9c6e492e502ad2c9e37380930456063c08e810b2442018c0f18017007a36ac6cb8251062e488a3f0c6e7012608ac0c7811d1cc2369c9348e3a8fa31b9433d8621086631ba0b9c4950fc1045e33380cf1bf636741e98495019e37bc07e822b0dce1a9434c8de904a205cc2d1859f022e37f428985451b7e0d1c1e38de3062e10cc1dc8bfc822f1b9c11585a309ea018c21a84210fa2217c08b4173819e37a41288173057637ac0f18495011e0a9c07e8a1100c61b9c58780d10e621cd442f88530f1e1fbc3b782cd05a208c41338391086612bc2268c7082e70f4c0678a110dce1b9433d8621086605cc2268b268ccf033c11580630dce1b9407080e701da122c25280ff161e32fc910818f0062042c08e82810742199c73f8ebf1bae36e404780d10e621cd442f88530e321d149348155192a393a333c0ed01c21b9c1158cbf031e00c407386670ee3183c12043a1a7060e847304667a47e033c2528b0f01fe03b437280e10dce08ac65f818f0062) (q (ReplayFast.packedGroup 6 0x1acc27744eb8d6613aa278c6b309e1191e37286468c971b9432546438dca190a03fc06b00fd0c0e35a830286131ad418443018d6a0c02371c6af0dc52aa6049918a8313024c0c441878126061a0c6c093031915e63738578954b06d45874a1180de461a4a1c0231ae9243e0118d7291b7008c6b747e5804635aa3f0c0231acd1f560118d628fa3008c6ad47c38046355a3e0c0231aa51e260118d508efb008c6a64773804635223b8c0231a811dbe0118d3c8e9f008c69c474d804635123a2c0231abd1cde99980728e6b01b492247338116043c0c981788e63176c01b471d8ca21bb2382c79f0de721143c446ef81fa49a2253c65f053111b6153810107720b2a227c65f090509963f784b0846b0a9c16741558b3e1684264857681a3205c3e140c18f8a1f9203ec85f0e9901ee01186910d4a1a64374807d02da488406083c306824c6403d8d6b1d4e3a0c74b8dd926f201ac1da8be901a24cd4735826702aa0a6c14c9301009a041c0f48303048601fc30e822281a31a9434c807d244203041a083c300f637647418ea71d2e0ed40688e5282ab2dc45b7838d16e90346188824f15fd01ee03e80c100f61a9434c922106820f0c04980231abe355c6a08d5b054e0ed418780d115fe4c341278d50818301f4011844f00fa008c13280c1266a0e841e3807d00f6034604792210046355c0828d411a9201940dc83b908da34f408684a7038635cc24b80d10e621cd442f88530eb61d140ec815502ae0c2c2be8234894f008c9108d4100ca023c373924f0322074c3af876110a620fc3a2873702ae034427a848b092e168c6b9446d8046354c6ab86e92602047469c829b23f60a1c0e18b830de635ca060c07d00460304227c07b1abd030603e80230182099603d8d6a818301f491086a50d320d1c1e3844f00f711b4132806b00f6492406b80c088db047498f91fa889f08d40b69319089e023c91f92210102008c6a88d57020a35046a4831703720ee40688aff0e6a4bcc429874504d234f417f836c84d304340aa4265809e024c37393208183069c927408180ca019c6e4407d80fa4cd40608dd1266a37cc6f181af1bd60ab46f7810107720afc0118d45010237bc6fc8069057e4cd46f592751bca0a143079292845707a415f811980de1dc2060c1191d4e01f499a8e65045638b43188e090046357c03780c104d108ae70483c70dce367425285b91d5a157c2d68d170df6324a08cc3c700fa4cd403780230dca04646b58e831c1e39ac37783b906f201340838c4518821c146378ecb0cc605f461f418f83d2088208cce2900fa0afc1e38119266a01bc3748d9d01c2036c252822b009a183c03f8241088a07a4241846c82334cd40118d57031e31bc08c40a584ca09c203ec07d1bf637cc91f8def078e378c7148df31bd212340478101035e019c0688737107e1f04398885f0f1e0ee4372937b24fe0a0c0528deb05db02548cb40a58046351403582ed04ce0a1c1cd8d7f045e041c38e8c3e80fb01f47538e291cf238240d58e47054a019c04580a51d1e0efc1278e791c1204049b084a6814b02943994749857619ea135c06b00a201fa052c4a51cf2382408081ab078e391c15280670046357c035808b0dca129c398885f0e4a1d2407480d70cf61c740be8d8b007201440ca8473014a09ac70d47498dce1a9434c859f0b4616f42a38513068e0dca399ce091cf23ab42af83c70dce16e42d683c1192509ae04a86e90dca496c13e407d80fa38a208cc0230dca35d46a98d490c620de43b9407d80fa0aec3728095050207ac13e8283247e06d404581191ca63a0c7178e0f00ce09241dc8101077a487a08cc6e500fa025415d828103d60774013801f0232035c075867b04d605f40118d511a9204149798067077236ea135c027003e008c0be8d5682331ba43728095057609f414081eb053e009c00f8283247e06d40458023077a046425280ef020e09ac6ab4119878e48fc0da808b02324924135c0231aa2352408292f300ce089e1dc921e82331b9c7038e890abe16e42d68c9318d60e3468b407d80fa04640118d6b0dca03ac074867b01ae038c1e38e0f0e3a1bba08cc6e500fa03ac074867b01ae038c3528699078e09ac0e383470232089c1bc871d004635446ab8d491a820ee418b8be88e3b01340be41198d4a1a6403e826b038e04620bec62100fd01f60be8e6b06f2008c6b58e830dce0f1c70783b90dde041c0268705094a167c2d185bd00d601f2382c6e7187231140118d6b00d63b242c4857f186e30ec03e85b68ddf39ac74186e926a911b614c80b887171cdc068426b878e063c169822b8dd20a6c0d1822b06f209ac1c5855f1c221bbc6c9438b8dce30e45bc83b9050e3602135c6e71c0e362474481950abe2aca115c6e71cc2361c7028e6f032a0ee42af8ab8831f008c3738d531aae35242ce8379071505f60be8e3b06f238fc0c7806b0dce0f1c1158e03020e01341dc8c390abe09ac72d42d3809a01ac924417d831e01ac91f86e7078e08ac083804d02fa09ae252859f0b4616f403ec54500f905f60838067036a022c169837903c6129c39988610e9e1df41358283257e11b40c8817d02f2045499d44a7891a034408281031c0d11b60268107012201ac34c86e90d464afc05c81a1257a120c08d844324810b4e2dc86e71cc2381473783b90abe) (ReplayFast.packedGroup 6 0x1b441b386e2a32f02cc0d35195845e0d448945069a2620c3c834518b8b8217928c3c4b90a5213727b4c7c5103d3d4e2e092ce82a304740c3414b82a200740a54f4989861ea2767c4c309d53b2e32c86ec9d93206c41a441d8dce1bb2209c41300421072763c05908fa0f6420a4ec58f460bba75fc8110fd211e275cc4c309d93abe3fd88210bc61a1c26d4ead898613c2755c217060d3a9e36b85249d4b1b5c1a04ea1898213ba74ec4c109d93a6e16e83049d2f20ac3c24e95881617da747d1e72625173e2e786429d1711742b847fd8116023c72d84bb101e1ff426e4e8985720eb2741c14109e139fe2e985d1006d39e60a183069ceb04cc0cd4e718f1a0a3a736c7e9102139a616c83829ccf07ac13d4e65811e02342e186389cc31b943764e5d828613b272dc4bb0ad1395e15c930a9ca7019c3ec92b3246a4adc00682329c9f023c24c87149c97007410e47958f2a1812723c059016d38fe23492e11d6938ee17f805b044538de96b87d29c5f108c63280769c37386c7a482b51ea5213e0328503109e46dc0ad4e258d6a1ac41114e1f8baa190a1cdc2a707724c5c068839a9c370aa41538f689c2f010421784231c27319403a4e11809a02da2cac595099215c2707c1bf0246061a704c65f090d15b62b68aa89ad702746b581d49c0f04a40c34e0580a6467a701c1bf02c537fe1dc81af0e6d37f60dc8317251937d62fa8417083611042764df3899216342b84def843e088416f83029bcb03e402384770141378e028844700fd377e01f80768e6317743984ddd8bbe1ab26ecc6b30dd9375e04881a49ba71f6c21040a5811a0ab41bc80a49ba30b7418047058e0a0a326e7c4910e29372603681c501dd371601881469b8300ec21c847700ea36fe998809e9b7710f403a87230fee12ca6dcc1c702c536ce32886489b5711dc2574da78c9a1bb26cec01d2349365e93992509b2b006c8d24d938cb20a726c5c1c91abd36262ea86489b0b150426087a89b0316c42564d7f879e10826bdc67101dd35d632b86ec9ae71dd46b7c83f0cd135ae96b875c9acf0f6c20c4d6386720cc43564d5f858246a26adc64d0c91355e97881d48bdf17bc3564d5385b20df26a8c477013d353637083729a9300d41114d458b6207526a0c2f9044534f606c80d7075934e6312821e9a0300d420b4cf58e2a1cec38c87db19e933e68d8822099eb01dc0048420997f1abc3764ca78b5213e40ea8ca702ad3256281815a99271c549284c8789b204da637c4f50b3531b618592e898d74bbc03b42658e2a0992624c3cf084531062fa8418900f201c4234c3b822a06ac394872b25121d8494681d3061630e61d983a6980f0f0439b4b7996f21c8214ac2950dd90f6e1ee83db0d590a5602b8295090202e255fc073240a2afa600c4810dd91e963d2879a97ef0a543764bf1809e46925b7c0f7008a0a2c5b74345868a05925f6c05123492de693e82cc868b1b5c19f433d867a1a7c1a24b71a55e108a3a0c06f0e811c26045870896df022494840cf8112033a3b5c0670ed52a3e0339284922b03d4963418b854a062a388c0690e2121960d6927090c70234996486181fe365242fc49126d11c9e2bd872690b30a9c9bd4853811e3712428c2b11229213e24b92a48e7b043c39e484d80b646fa134c1ad04d105f6035817c909706b490a4845835a301a421c48f151d1676011859c9083016c964483b8dce46ba03bc06300ed01ce031807280eb018c03a407980c601e20bcc08b02f108c6033823081430224050426d811a09b20bdc08b02f505fe045817e884701a4211409d8112027222ac08f08a910860348420884f01a4213442580d2109211cc067047108ce0338232846f019c11b415b80ca056a0abc06502ad0566032815888a7023c229409f8112027a051c089014509c6046827088af023c22b483780da4a3a411c8591095206e42c88228f0f218c3c3470b90a61c2a39fc8530e7d1c5642f87148e07217c38147df90be20ea3e3c85f0fbd1ee63e387b88f471f1c3d1478d8f8e1e323bcc7c70ef1204e40d8812900f206c4034801903620023f5c81b0fd51f7640d87dc8eb3206c3ac4831908a20da3f4c8450fd1209642288248e272194389482b90ca20c23e2c8651055172e3e285ca907f1f1442148198f8a20623fbc7c50fed1f3e3e287ce902f205c4204809907e20223d6c83f0f591d8641f87608e0f218438347cb90c21f2a3b4c8610ed11a36428868c908f213c346481d909a1a32389c8470d19172e40e85ca802f1c4c00b470b8e16005a383c707002d1c0e38180168e6f03ec0318736964f0de40da82ad07352c3e03181ab01fa094401e81930e6d2b0e033933c957f0454032926c8e6706ac3994ab98d9e47da559c09523992ac604a91ce88cb025c23240bd812202f205cc09101710c1635a8304860f1ad4183423f80de08fa233c09708cd11ae04b846a8c8b1b94322424780de091a121c06f048509060378240848b01bc1224281812a0a0213cc09504f109ee04a827a84fb025413e4aaf812a465213fc09504fd13b635984ec8ae71b9c2b946498dca19222bac6e70ae915de37385768ae31b9c2b8416380da058a0b4c06d02d105ae036816a810701ac04140b7812202da05ac091016902ee04880ba82cf01b40b3416580da05922fbc6b10bed13ce35984f289df))))) (q (q (q (ReplayFast.packedGroup 6 0x167a48ac08b12294dbe2fa8e3aa6db229c847c6f7115942163ce82f69f7f06b48424c41805200646204fb19f62423c0cb8fbe9f6306640c98fb0a6d71ac445853698be21bb29b1c45d0c854d8632f80b309114d46073802926a14d661e98452a4d306cc9345357840e4c3a76aced31dc63b440ca8ee09da73b4c76a81971e153b4e0cc81931da54d5637693538052006432b85f1082d4d4632b864d08cd4d3e99d8f58a69b0d444384e2f802a001c71753498b82178a99ec4b923e54cee219843922d14cde99b9049886610e4824533780d64cce777842b1dd94cc638c87ab08414cbe01480190be21062996c65d0dd94b96368836725c94c8627d90589c2f0f3c70b512380de01ac79d90eba1d6095c891531b80de01ac98ac431087a3cea986c249049a3d42762cec523154c2e16b82070b82462c364923aa5f32264444852f112948f643892f910f1056e11c923d02b54bfe44c92fd8df222b297cc22f11414bd69499312a5db2284444841f11294bae128824d21f94b96037806d05ba0d0a970c44701054b4e8d2801f047d3ace38f87d708663aca968c2a50ed51c463888232a59f1a9c35581faa5930f3c2168420a58f077c961c2b3046531ae2568c6b0fe523e602688f8a457014c91552bf81b6036433d52bd88fa4ae61ec8464a56307cc11f52af8abe05fa955c1b3022a056a954c3e10d5935ce15582389adf06740a848f9820e01fa164c0690bfe023c31881e3059235cc11942c9859209b46b7878285930b2447c8668a54f15142da52a58346069c08e83aa902320c440852a390561e6a94ec7a310ba1b6a814c9e3131604cc5284fffa05240b427d8ffea52b01b40b2802b01dd4a3e0378241005a03ba8edc2db02e2476a942c4c121ff1b5c35650f1809e482a874c54f0f51438e2e185e28d071a0c3429294a09f0fac2f150178346068402a80b8a0271fac41350078dae146a801c2e1027a0c1a7f4c5c3103e20ac31a4fcb8cbe02cc14d4fbb80b202f26c4c097012a36227dbd11f225e18c489a4fa78b861794762cec510513e7604880950cba085c14e4f23861e43a26f0c6b31ae9366610185ea9b2b08bc3ca4d7d8a9240224b8c097012615d24b6c5472011211e423880109b523de40088469163195437648a9a02a401c0ca8f8c833722c4454819b12361bdc47b48d38cae22da45ac8b51f760de4469494f8a9613aa4a5c5e5126b20943cf491b81220254947490985ae0bc20cdc8b11152066c484490b8da61482484c6f71235241e29f8e9c91f3205c98b48dda02206547c248d581a63652469c091012625c47dd48c787620f1a45fc289050a3fa245dc79d261d22e67e5828721fd22de04b8091090922ce101908a833722c445490a1108222cc0cd88b9117e22d413388b691732104850864d116522de06f80dd0762242c7dd48b5812a25b445a8195032e404a45ac96d012202547c481931f6d22ce04b801b012a00b404986ed0d2a1ad434992851c4a15dc32488b3116e23e44a788b911a922ce00d802d1c4a1ad404a88b5116622ec45cc20104ce386245bc091012605c46be8d9903323782420c0df01ba025c1d8807a83374a747fe80d317e200b4141884101be08fc0488093033622dc463890902e2195c483809b11723e920cdd29d1ffa034c5f8802d0506210432b819b0c9a025c04a80931e4622cc46a88d311ba05c47ce419b805a0a0c42080d317e24a747fe812f0cae0f1c1c3864d0122024c0cd82671176237449a90170136400c45ccfa7049a3b4a0cdc2db06fa1edc3ac86551172252c04a809302e2066c82790029e4702541019003202e099c8788f2304a2438a80bd0171175227637e889c9163428445852a18b86099c31b529f8a86130436785209ffb025c0498ffc916321ec437887f0056006c1b5814701be03741d888b1072a3eea94ec02b0036052294ac4dd05e24a4e3d18802a143024484ac0930345413e145909aa007024404a80931f4a424c14390949ffb130c2bb4f9d84ce11348504971a0060c5c7fe904f03323e724adc95b0df225c2948c6090d59400e0488093210a400c0cc8fa6a51f196414d528b90621ed293cc8250bc54016101918a92db024404a80931f52421c0cc90049217242c1ca896ca117170c2f2501782e2253a7ddc09101263eb67d69279202e065c7dd48bf8dee22fa7d6cfad21154a1e35a86eca50b00ac00d86b50d66053a940c097012613242bb50098d9e1b8a7d6d00903323eb293cc193032a3e3a7e0c1971f81481615b81f104812cf6902928c966b016405c4b23967a2cd41f58b228a0f1a04343850683f307dc0fc86aca4ef02341519316a4e307a4120526d8bfe1092934c11504dd499e04784970e29498e15881bd256d496e07b81011da9082e12681df0415494e0e08186a4a311ec376524f8066473c8c48148a4931bdc37f8ca2a48b01b428e52438a7e39762608e5ca483170c2f4523f80be359a91bc47308e23e42709c6fb13dd192e70984208643192c3288464863b0c743428320a46700ec239809ea45f157c229522780b60532911c63108a948563a9872b013d321e0248c86a413043408a8f80a40304a41d5426f80ca09ba0bcc1b302f24d3c0ab51f780be00da8e7c5d7239b1b5435651bf85460784142826ca35f06fc091816aa35706b49458158a353070415c83a6a33f) (ReplayFast.packedGroup 6 0x734106819100de430c377872124fa0a9412880fd01aa00643df80b4841b01b482b810d00de430c377871924e637f486c871b0ed2239401e813709a601bc8618251085200a400c80270872251c6208419216e17840ef820d05060a1455890c6839b079440c806f00da03ec0e68507035a419c83592fd0dde1c7c3b083c103b5141e40c81e501f600f4214806f00da10e497e81d50ebe4bbc39f80731292300437790670a0e44ea600c06d22ae41ac283cc41021a134c09b41cd83ca06640c8881901f60354037806d00c2006421c8c010a0e419c7d1907d016e02d423e828320fe41ac777808f091a1bbc12887190e421c5493e81cd0595141e0c881e5103210e40cc80d500de00642838fdb227602dc240806f00d61f8472686ec8a0f06b40f28191004a206421c8c01033203ec2838fed1dde094497d92531fe9141e40c850701aa006405b80b50cbe01ac3f0847d1e11141e06a8019016e02d432f806b0fc210a428384829ddf009415282b124a6454a600c193032201ac3f080d5003237dc7d890a9180202da4a4c94922463b7e126910092a706644a94957811a078c383495381ea027a435c6d7068d20660358d650fc210a43768657111a4d4c9a88f6b08e23dca164c6a709e1079640c82c900d607947ac831588563d5a0f2c2c910324cdc777831503ca15ec214806f00da01ac03090810dc2156c2ac8edf09ca4a6c29286990da64b2c4ab8f791ed63cec24f82b3020616b443584ff12a60fac13249578592206499b831521021b8421481e50af601b477785590ab6139429286990da64b2c94d806f00d610ac2d68f391ee217fc4ab52cb81ce03946d3867aa53701ac922cf1908563c6a86ed2531e1d3bbe77781e49e830a947a0493f8af6039c071806d00d600a401286a30d321b9c3b88ebb23f61494281859d127d4206035802500321ad4359814d1a753d061558f40a09b3cec2158f38903310e440c4f099e121bb27b6c6d30a49028614580a090330b240f288191ddf15ec2dc4819928e16b444c45078a0e1bb22c5c5f5060d0b262c5831503ca15ec214806d103213a4370855705921a8c34c8524859310a418a82c910313b7e036806b036206ec77d4819885201ac3b788189283077c11848198a0e4d522c5c4290a0e01ac3e893548a0b200c3d182f686371d2c40c858a862b07942bd8eef062a0c6c4a085b50a0925062bd9245085216d497c431b80d615ec922806d1eea3c1c2d384f90b6a250218acedf086610f418d857b00da009c8ad90810872124412882a522fe4dbc18a85b521c216b443588649ddf3bbc219843d20993bbe03593791ddd3b7e76f8433087a45ba784c4391d6114162bd924500da01ac78e8f090b5a140c4a041e58a0a10cc0f24f4383c61daa77bc2091deb0bdc778c9350bd507960f28505087a008c2148ec108724d548bf4ee385564b2a4a4c251224514160f2842900d614144a48ee31eea10dc7b5806b1aca4d52771c06b0a0a252421484311ada10ac9aa8f6e9dbf01ac7ac84311eb9355e12492d09293039c071806d0d461a6437385210b45235e03587c28a0f00a400c86b30d621062282c06b1ef610c47bb42c989d225220f2c1e50a0e235c214842b00d600a400c8d5705921f442828f569aaf01bc035802900321e242828f389293355c9b942c981ce03940358029004a006401382c91dbe13a40a6937305fe1b9475d877d050201ec14c89491dc34d7c3e04edf92c201ac3ea86ec8593123c036806b1aae3c1478c81ad1dbe3d0c155867d26a23dc47b682c91e953b7e07280270cb2193413d4d5789d24cba4b0c02500321ad4359814c929301ac3e18d550dd9235e035850703ce3d62283c43903ca008c21480290032141c282933a8a0f079497f92fd1292008c29388d70d6614fc2a688950a0e1bb24acc6ff1105141e45386bd08661b6c42b88551042201428385e30caa227a46bc0fb004610a4037806d004a00640a681490d6a0bfc0c886ed265e10cc83e913b222a06b446b4949804610a401480190a0a251e21990dc8a0b13a428248d79aae4a6a458c6b10cb61bb2282c419082a196c9b944ff8d6622c218dc06f263644fa18ac43d223507960f2806b1dde10f482681e7208d079621981e483cf1b849b641e580d607940f392ff0a8e4de20f3c1e500d63bd497e843109ea01ac69d876f08523bcc286851103ce241c99b932f0dd9079e035842912b24cdc24783150636079c2fc8ee900d601bc77388d70c5a09242fa8ee483cf21ac0f38956863701ac0818ee2862b01b40358edf035a3b8a0f3c06b129201bc773806d1dbe34ec3b78061062a0c6c77b82d5252107960358ef525fa01ac0378ee700da3b7c77580e700c23b8c9bd8ef3266e123c21581030dc2251c20f84ff0a0a07944a481e70112023c0458ed11de23b842b792bc929301ac0378ee7054a3ba20f3c1ad07164c5c3b09235129107960358ef31dd61b840378ee703be079c0f28ee5103e21542fa85e70db625824a4c1ad04720c2c1b983b303b107960f381e50e25251e4a4894686374adc959842700260f5c1ea92e906364df218ac5ff05664adc959842700260f5c1ea92e906360c549bec6db0e2621529bdc4fb11294de62188ef292931bdc4a453778fae4acc8da92b70016055a9bac6a70d3614829b9c02500324a1c0a653718ade)) (q (ReplayFast.packedGroup 6 0x1c0437c8bba9aa307c415b8280994f0dc41e24c6d8a6a14dc2948cb898d714d42948a30980f14c45254ad399ca1bdc6734ab38dee2b4a557c6f717bd257e34582f092af27a44aac6f713d5254e35c86bf1765253637b8bba928b039c376493f81fe31aa49dc05f1be924e607a8d6a926306c465340a5836a0292494c0ff1fe9079e08081e6917f03fc75948b9917e22e2489c10505a123ce033926291e303ec0ea484f8376213a0b9c0ff02e5062e07e818a91df02446af40a1808a0282476c25325d523a6033895691af06dc95748c18d664a12105c03f0415229624e926c90c703e46a84179822a05e242fc0f91b812166156886290a7040c42f472782a61c9a41dc10110b11fb624a88528fd712347b8478583863d5a3bbc1c31291173e02189528b5f048c701456d804620ea1e0c08b011e37ec6fc808d1bd64cd46f4935b1c021a8434c894484fb1b9c0c680330dca492c0758eb5038201ea073c0270dca0394140802501c647ec93a806d00d61dc43a681150fc200a437380e71d6a1f9424a88d700de1e24152893f121e168c27a81b300f6041463683b0844b193c2e7417d838615b2061c2b7155d02fe32680c3017e022404786590caa1ddc0be821f1fa105f632a865911d1031e2348467098603161ec84f0817f1ddc32c80c311da11bc044808d0caa02fc06d83c108ce00d401080c6817f02fc0618089011a1ddc32c8655043e0312063c225018b23a47e240bf8eee1964476846f017e007c010827b01da119a05fc7770cb22acc32a80c311da11bc04480bf018a03b415d8467006a05f411288e911463f3c7ea85ff1f850316559865511da11bc044827b006a07ac23384a311d23f3c7ea8fc30bfe05f445140bf8eee1964476846f017e00d423380ed04f902fe3bb86591566195406180bf018e0314044827b044a0aec4748fcf1faa3b5c7e18fc7086617fc128871084d317fc38840c38eee09a43f580c30b721e1432c808f0112023432a88c1229643242d688ef11f62552061c65911da195423780b900ae013405d8191017e000c061808f011a22948a590f71e8a1fb486480730e3e1d842d781d4914b11bc05c805500ae013400f80bb156609ec15c88e90322023c8818f2d205643b488882511bfe42e23f5c77704d223b423788a501b611a4233803500420f641ef85730cb20f0405e819d09e21ddc32a82250fd52296476846f0cb22cd405c801f0042015c452846701da09ec3f5c8ed011a19543f588e921f616e485785ad12aa0fbc49c48e99d2e1fb6103820111e11fae047808908f21f9c3f687af0f1a239c474478591da023c044808d11e619544af8209051e1e143c5880b0fd611e41f283ef07d624ec49489311136253427584c10986244a4a6c54f0dfa25a2473c08b011a39a2452c02100aa3ab423543c181b2036c13d803508cd09a645287770cb219541e08269043e023404790f701123f8c32a88ed0cb211bc8a288e7020e3d1412b8e9691cf0224046808f1fc6000c06180bb0172064402690c91e8a095c60342698cb209a4460c0d904f909a63bb865915660f0432a88c1043e02240478fd104d219547f782491d2d236625282bb01dd2306559865511da11bc05d80b9003e013402b805504f60ae40c8808f011202344a68e7111b223044738e9791b208244604e719ce23cb412891029ce309241268f4e929b43b489b9037224a431479e82571bfd0f063bb865511da196423780bf000603140458089011a12842338469006a00841ec856f044a09fc7d49093213a427c05c81072136421c786842b04ae01dc390927d07820b424a2c5ff0c2e228a479c65911e5244e0478945230a2532474c089011a244c474893384120a3a498c54b0b6923f60f4823e91db19544768657126123b632b88ec91f739941048e71107123b632c8089011a23b432682091266239e1478e971cc923162a084ea8eef1964473865511f6193447e8e65106a206c2e185e50406231212fc25f231620843bb50a98062007411150919d3a1062840c1e904850c861908644a0ff03f43884e2f8d560d0a6ffc03d1bfd11b6142846c8e2338bc3885067894a415e0e4859e9ae7078c6b9414f80b6053a7e0c3ef248108b61168fc1212134d636386bd0d8634d2590c3ef07da2c826afc06b020e357a7fac43d0b6212ca708c1071c213f7602791a29fb717d47d9c1eb04413e8e26185729ef3176401b4f73940227ac1a78a8c9ee30f442388452956707c45594edfa1d6094476f4f5789424dc2784c12324613c0e32885db08b6190a777c09700da0cec19981f30d5a0f8401b4dfd82360c940b14c4180b202d2106c5ff2585079e0cc820c83cb1a54347852480c307940f38060987312ec26d4c0183be355a4acc55d0b3525262b78188913306b4080826e90cf08742fb4819a64e1e0493b42698112023c7ee422d8332064c7d941e5a5fa16f444c40d58fa21bb2030c81900d6035424781e500da3c0c086806f1e6e039407180611e2e219c0d6810325fa25249448dfd04d23d54185822d07161d8461c81d8845b01ac0378f37045a21c24a4c06b00da3c0c0d6806f1e6e0184012875f256e07541588191032643747aa481988660352377c1bb0a0f140c0ab420d851602720e6c959114d03560e690cf03ca073440c80e3004a08340c880d5030e3ec206ac1e51032) (q (ReplayFast.packedGroup 6 0x28529c6d3b314d2162452e4c6b98d64e32a10ca71283f15f45334f47a24223b47a34cc193d23304514541d945227fc1a889b086a70d4c1ae899897f30e441c68bf89d4f058475354198da25062a0dc11f02421ab29f3c6b927cd5066172833ea82f0d5c51540a583c60292a0ac06d01c60eb419e5413814e068aa08c0ef014e4a92a07c59302c21492a06c6bb1a11502e35894098ca63982a03c0a7053514ae50d8a170a562872a00d40114ad38fe2428e3f08b246b24dec9bf0a7226f2a02ca550a7228daa01c5391495500651c852b14c94ffe29f85bca7fb3bc4177507d8dee2802782cf05086641f26dcc5211b72146a9fdc5c3209d4fe6130844b0c714fde06c80d7075d18d62e18634a7eb128c5bb53f38dee4fc637f8a2a968712e45a153ef90ae1b6a655c3ef19554fb62a385bc9907332c37d8c82a7774eec61c53eb8a8a16f27fccff9222d4fa61a48300a7cf1b0c3628c20a7cb15442de53e381b6168a655c3ed19554f861f58d98a0df1b8483753df897612f466e47798ef20bba531d39714c54f7636986ad1ef3175c7bc53db8cae100c24153d98dee29ea9ebd337006d4f561fe84f0a7a7017c20b93d1806a08829e7c7f70ec943ee87d8ca8a79b150474e53cb8df22a329e4c65709114f1e26591cea78b4ca42564835906a4ec29e1c1e310330a8c40c53c1820a0aa496a53bf8a5a29729deca730df22a029c8d3910f35452e104914aa4833dc47e04779926a490212ec8290ef209729ddcf71248123de47b84de96ef025c5bb53b987da211a9dbc5431d39452e8a58b6ca76b170442453b38afe160c52d5037a06e0d2c1ab8998a763170c31b53af8f1a20a29d6c203132d4eae1048fa6a75308bc302459b8942166a86ec4a321ba3ad2408c8110c694e9e26f8f7121c54e961f78c3927473dc42f553a19a2e1bdc9a9539f8342068c9cec05502994e369c68a2ea71f4e3c519539b81b616828cdc4cb23354e660938166a72f1284234539588960f94241539391ca1f4a9c8c80b0ac94e3e2958a5ca71b14bc525538b827e086c18351c585ae08048e253898942119a8e3c3e9238d1fa63f487fea39b12ec8c64ce78d6217348e64ce584c2026414740af8cb602bc20784888a77339c29d8cb099b729e451c853514ad33061ab89b0996712842d04caf80c22222636ccaf18da4e0452b4caf995e32cc6604caf99b633942998cae996714b429c8cb299ff28ec37b8a38998333042958cfea70f1ae435f86bb185d4e162ac84eaa7072eec1ae8afaa6d31ac49b453818a6214ec518537f946614cc52e537d81b6166a6ebc0931bad40de4f7834d1339298e23490370a4928fe531844d147d4dee09b8b9303a93f1e25b868b1f8e13c29bcc655197d4dce260854309d54dc60b68568a6df0f64235535f80aa02d29aac6d91931380e20f911a994b380c6524cf18afe33c2572c20915c94d4e68a86f91a454d460198021028d4cde36a85d90d594cbe2c4857f19fd4c6e353869d26354c9e057840d09114c6e11d861699f7162467d530780ba105a982cc8901362e0a97ec6d30d594bee4a582f6a5f3040460052eb89864b7602f805b09e10f8632a83e0a597195c65f52c38caa4abe7008468a553196433f529b904a40128a9c3ef22a54a1625c8cf6a4eb08241038adea4db1bdc4f452638dfa349a8f3c4bb0972296a8e2c34d05dd46ae66586f919812f765578bdca30b017c20c4eaf87de3aba64cd3070dee32628a9c133219649028a8c3ef21c5452e1038aeaa28b0fbc2f151378f3e20948c5512585ae1b243894d5f8b8e198c6af512385ae0bba888c6d506852b465598ad0a2071bec54650fb86ae2d7a809c479202617a287bc4792026438a876c6610cfd43ae02b80bca1bb0f7c9544ae5840e2b9286cc1ad04dd0f8601a802107c12abe37e8aae9a631bdc5f04d258dee33b2559c6fd1565219e69886f91a490f861f083d910cd433e02b80b695771bf437f8aba8f4b0c7c3d28908a197209c41487a310020bd4695c68b09bd2b4e56986f90dfa33ba64cc6f91a552b5e37e8c9895a32b5c37c8ad097bb2f9c37c8bdca193081c8c550c787de4712862d179085645da861c625193542e6160867ea13f1c0437c89248ffb04cc3fe509d83a229ca062c097006e051c0624cf18b0633c2741c40d1d0520d641a909b9036438a849c11d028d421e201814709e1322e84386fb1915421e64686ff19dd40de07581629feb4b7437d93049937326c64ec6fd0dfe1bdc64e4c9b99361bec3808d2e993732a437c8c9a97731be4515494d97721bfc4a64bb997ce1bec5dc4fef806200cc14080ed1d693d3e07480eb1e9d3f8e0e083ac9fab00cc010814c9f9f00841114fc7825e0bc27e2c40526c13f0e26580369f530f8475a4f719002209a7abc4a305763d3a067c043019d3d3e14080351d693d1642b879d0ff60bc434584dc9e2f1b8478b4f3da19616b48a84f2d8266264a786c4cd0d5933f62c48cfc9d6713340af8ea69d2f04cc4be4e71820a2442701c35706b22d6a700c4a30cfd325e64b86fb0e02349a64bcc9f0df2325a6ffce6923ce4c3a6afc41f0c052ede6af8bdf0df62eda6fdc3ed238d37e6072803690471ecc16d88229beb103c6f5c2190bed326637f8c989bd301948d54dc1943a107c51245058a0a1382645c6f7191535ae37b8c9e9abf) (ReplayFast.packedGroup 6 0x25345844b5f9e8e1ac432a92c30dda1b9c957943496132c24382cca917522d7c5f38c7b1a6e0b1c100870528812c769618f47129b1bdc5c08ff5129a1bec6508c43163a43d62e3866304ce51049518636a1e71f0c064874e96131bfc6518b090d764a72102c205261d3fc620084c509e13f8633786449e1b1b4c7864fdfa28243cc1458fde917322e48a18fe1051643d2636c09718d93f967f291471fe20a248824fe5a1f20a141458fe4a1f33f4c14390f897071f0c03d8ee10ef92c265dd8b1f1706080458450ff899243fa2bac1550ae90f861f08466a80b099c1be53e980a6482a7f9d10d1fe60a2c8a752db837e0592961c1350caa1ac437681a3034e2a7c1e340c9a472032414387c090c7011c43152c18dee24c2587cb0f14f61bf454650df83820eaa855c2671bfd392e0188e4a99b7039c0d181a70126466c08e8a9f00ba01ec636c3d9006d2c3e37b89bd8df229e2498cc6d13d523a623585d107b217da332d38105824b7a167c15700161c5210ec10d02ad04d632a8135043a199416785b90b7a155c2c983cb078e19fc1b282c10761199632a86b102861bb435186a50b1613c2167c21d11f20b3c10982170caa1ac437686e504fe1f042ad88db19b626f4a028267141614dc50342cf843a04d432a86b10dda0b3c35293e88adb437c89e8f6f22b2412c58790aa843b1ac432a821d0dda1b9c37286a10ada3a549618135079604d435886550dda23e43f2808f00f61df430c86e507661f0c0828ee105060a643ae88e9240a466c90b878925b6020415292c124fd15b609a821d11f224c42b683cb11f204d435886550dda1dcc2d293430f82023437286a30766064492b87c30f122b8c082806703c6509c0ce934506e24b6c18583a31c52075c3af875b25ee1c5411c848b0cc924c609a87910d62195410e86ed0dce23e40c887d10ada1f0c3b9810528761d340d0940b268a236c714877120ce0454498890ea8771a8c0ce94278bea13c2a05c6e70d321a8c0d093450ab238a483385248adb1ac432a86ed26861f0404686e70dca1d1403d82ad25861f8423780b3081601a424783e10faa15b421581bd26ff032c48852698dee46f637e8a7a98db0d6c4d9421d826a08743c8c3490795087609a821d059d1d7614c83c70b3b0ae414043bb8a6a1bdc66d42cf8caa18641d988f90122064435886ed0d42039c3e8877d0bee3b1c03d87c30ee604143c881a10e9a4d140d58771022a31b42d281d70eba1d8c92f927d02f616747708283014e0a641678d8b240a0eea770c6e5245a3b82636c6990d464a6463688da8f233b1c03d86e5248e466c8e180b304fe3b8210ec135076623e432a86b100ae4d0c37685f50ee61b943e887c10c321e44046819d0e9a06ac1b892270062046c10e8771050601943e183c70546041471483a3237909b6318826c98db148463648e985824aa23c8d34300ae0ecc32a86b10dda1b9437387d50fa21f043b7804924d2087414180b325861f0c03d87e50546495c1e887890342041492382cf021623a43c852698342466e01a80310dce0eac92380eb16ff3aec03d474987be119209ac6550d621d2409a940b0286239627886a30dd90d661a1833f038a0592131c6b126fe1ac4a1d919a82f33d748a78251226104d63a488f90caa064435883591936502c17486ed0dca1a843ea85f7042609fc3e0808d026a04e40ce82ff0e9a16f42dc80cb0fa2155c9a584f50fc21dc4247842b16fe05e41319268826b1f543b780490b4a064406581a124421f843b8848f08560434259813511ca1fc2a05ccc128154f8e06b93e2a81723e432a86b10dda0dd43e853df857a0902659ccb30aed4e06160867a830306040d04d379a6e2ea2619cc7b071230ca9bfc2dd21fd4a161ae89b2868b0d1419e43598c32195435880b306b21bb437286e708d6509c33f4be589a206145f29149a71215da5f2c5710ae6119c0c291b2970b4f7c9428ce086b302cc3a4861911f2195435885d10bee085c148940b0dda1b9c3e083750fa20d6495794270fca250c31886f717c9060e0c1857296531be459447498c321d225bfcb7f15c20d745c24c098daa50ac3564bf997f23022744c38d17d52c2e01e807496132eec9878c4495ff2c2458a8389163d2bf65858afd15fd23b67448f2711da439a652d38126fd2f966528be4a2274554889828522915106100930ea87f0d0ca1ec1270d5934de69b826718f550ee36b8f0ca87304e401b47498e921954358943507b211f459a80db1d761bb2a1bc2df05c200daa15c2e32855505603780e5282950d632a942da85a19faa19d2bf0cfd50c619286aca85f145428786aca85b19543589427a84e1bb27a3c6550d623982660c3590dee33025c0c6fb170126f64de8cda9d133a247a347498bea1d22a15c2e5006d2c2e1c88395161550a615f8240a84f47e403d4c0998860e5460447498e92509632a867e99ef160c67b538386120c1c16e8372a3e707141d650fba0060c1c16f80369d13095c1248f368e931954a0582990caa1ac43a480eb09463a2403d86ec998712f42c491f28a77462401b813b09d914d629a8cc30a7521ae833859f0b32071c4354cef98c24c3c5e64ccb816612121acca2b06b243ec5f3435986b24e0a5f7c38d07222fba29acccb19de14d46974cc38a7214dc6615423876a0edc86853b38712)))) (q (q (ReplayFast.packedGroup 6 0x24c2ba4fb585120a1c81148dd91ba40027d8cfb52106065c8084baf9f622eba6adc097012a356aa7fc4c10a7e1482a7ec19503a953ee2748418a01f1f6c80754f98cb232fa164c40b05923a52a44c577291215c26f5c65d082237aaa7bc5d304223a52978c6f71a0d076e97881daa9eb1bdc5e154f3886638aaa77c9d11a9327cc099897897b71bf44d44b9d88663b025b5c6f716812bde57b8bdb04062daa5a9c05f1a921062572cae5173a08045a9482f8d120bba38bc717105d4f2e29386af29de4f2c2de8a78a7971abc9e554efa9de1acc37b8a58a9e31bdc51d54ef8a6e4f64a76c5270b7931966329448a4771bec51445e3a476178a3e4c7ab0f9153ae23e841aa9d303fc96154e7a79629e2a72c9e9041229faa21c6fb1a1d50860249442a71b4e34a108a7aa43b041490e54e38daa0d1aa70c2d904ce0e0aa6fc6530baa19129d4c6c927515376103834d05ae3e9aa6dc2bd256153661ef856b1d69535e359833f06860714a1f88c102c953561c3837c9a03007c68054d380aa02f2a68c2df0601533e20584eaa99b13243a454cb845e0b6c18f54c9a7060dd2a62c0632989531e37482991705531603280691e0d3bee0d981ab1df5530e2d681d696df0ee41538b6ea98307a471d4751a92a095c3a8537b8d66107268ac10d035a4dea5bdc04d1a292d8e5bd8b63040e2b72a5fcb7f07b201eaa5ec9070a7e422602e84ea9fc30e5416d837c987f17547f04b73987e2dcc0cb9088a97704740908572918b130446254b98cde387a61fc19916e530166518c3f072a3012846c1e9066a407615e823e84d31274134500f835e040c39d500d85760a0262fc37918bd3ebe7d7819703263ef27d7cfaf033242325d7cbaf1f253ee67cb900f032a40727d5d00b032a40625d7d01b032a40325b8cf911f0e3e4c24e81df079e10b45b84b739f72064c7d54b6196c22ebc1008b7296c3081c1018b60a96f0bfc1e55495807e5252a5ac03f00e952ce17f884ca963392c0a354af848a090419681f2a95b00bc20b54ab8dee2a02a54c11502ad529e0fc8278a94b12842b792b8a94715342de54a189424ae2a4fc1f1023152762ae8188a9371bdc5a5549987ba105a3a8c75105954bc69788072a92f182c356549584ae01caa49c27d0e9952461e984950845523e01d8074a91b026c4e6548b830e4d7600e935c86ff0b6c1bf54898386061aa43c1c702d14876154921d12254d76019841685cf00d401982e707b54a360d6935d2519521604682a3050a487a82cc2a305a13e8682e830d20b13e7e7cf830d1f4135163e7872e959f194c65f4aab8206351254acaab152a08bc567548383e20adc11f531f82364c7c0b1548181b24692a3fd453048a049c0748162a5b7048c96d547d809e0532a3dc2dd06ca016c181476b801e00543b54d8188623602a3cc3d9271151de24f866ca8eb196414c547388ba15daa38c11b02cd51be15f8244a8db07140b4458f8b1e16d2a35c13312112de607e8b7900ed51a624684aea8cf050c8f85465894211924a6c6b51299518e3728651197d51868c484ea8ce338043388642a8bf1334290545d86ca47c2a2dc3651ba14e2e2e1882510624e2c2f254598dce4a1aa2bd1ad0a35478e02f8c6c8acb478c2b2507f854a41faa2ac105095d38360318e0ca8a707cc12148c3812a024414b88c2a8a3041416684af0fee1e62654c03d021e064c07d817b195201d2a27c49b2591513624784fb2591512e04a82b701dd512624a83d30841511e08781ab02f516a62d481b111e151160918776992b06ec64a5443879e10b426c83f2a8770c5c8b35187a6264a4c8c3494581fa01da284c67d128912fe08684bf0a1150d631f8466a84f03ec0e992f100e9508e16c8712a81b3da4303540b904220cc8c5938ba76207f41308298a6ef1acc35684e5060d079e02181e6917f123c45f49138552244a7f0c64d1fc138260598e089beb197c6fa4f578c7e3d5a74ac65b1d2923be0e488ee814303dc050524f806a493a1cdc1af07354cbe032937696e317fc5b8820c843b06b410e52c38872010403a484b80e6001c119464b917e10cc8da884b0026001432552a380a247a28e1c05d2386052294ec04f00fd451e41085eaa28712f40b88564a28304cc98950f980ba105286dc0a7053d37e632280c30c2d121e0488097090d34de0af85209a6b057c1a14d15820e02e2640d42322aa0efc86d4c7f98fe198c6404cf781be37e2654d25f0e35185630a86ac994312ec26f4595871a27b209ac1c9075903562b885770b2a070c07740c98caa04d406480d5042e0a7a63dd20b0fa103569618cc101a92c763378677050103569618375019204d432a86b1163a086490580d4988701740a64c33a65e33dc68a4be7a5022f9401b4ba9986632a25c0d129049a3d521f1c4cb07c52c7632a829e8e0b34d4a0640c9826a1c141a48b1d0caa1ac437686e50d4a1b9c073938b06060c04905813904261d3c064807b255e31b42444b5f933a0d544f74b1da5863304382c6190e09253616e91ce8e0b253429392c3026a1954358870519361bb437286e7161338fc2da47058e0a04d432a86b10dda1b9435286e727164abc90590f300f5032606487c28e0b2c249618b1d1e8e1c12584d2c327e50a36133828c929b186432a92c3026a3d1c5af8489090a0ffc7008ebb250e) (q (ReplayFast.packedGroup 6 0x54e67c184471c0a3e5c7c88f932a3a46dca26474181d23b44aaf9271048a3e14a9c82591efe3e341938740aabf3b4403181a90bf2183c7cd8f93093a557c7bf81c5037e071c7c78f811f323e0c15a86f5011603ec387555f9da2557cab18f9903921d02aafced101d208fc0f4955e8e831d047c155639f26140c0d4830b02b246d445f556181d20462236c46d1f15219618594831f120abc04680e9047e07a47c2801f01ae4694768849310c91d0676880fb1f1e06a407480630e820c2c47e9483048a3e147c4860f1f263e6c24e953b25de10cca5a47419da21d04aafcf8504ae3e2a6f4c1a9056a12746f485031f32070c7c092092abb022c9414de9a65e37a4046955b801e3e2421385f924091d0676880fb1f1e03a40f492711f26183c7cd82b5093a1d047c081c31f321bd428188af1bd11d0608a808b035203a43a05559861608faaabc1c9076155568d28ed0804f00b40138f930a063e640848d8aa59307140b54b71891a0f4422a470b9f06040c2148447088a3e5c7c88b712a36012c1e78103091e01a43f987f72566513496484231efe13d427b85f91f3248140e38f89011a0784157870b0e76042caa6816aaaa7007c12055518bf2056a8ddc3b903b1056e15b8f89011a3e2c15f8f9b00ca0a8407680e9020a124c39d9341107e497c334866b0c621bd47ca8f990b4615742b78f81241200461bc817e801b06e40328317001a4adc97492f7002208e2006c00b001a056a771c10505420af415c8f871f1254cca9b8f851dc646ec2c24e719f36554408284f50bf2023415080ed1f2601a4738873b08de1f6c41f84270cd20f341e9862f08ce3e52738c2a101b201a4738842b08663e447028ed0aaa3124c7cd554f87721c543ad931701a20c2c1958b271efe3e0494181d3021654faaa6c1ad035e3dfcaa5c3351f1d50f6092943caa93123c7c9554789ea140c3cc554583623e0aaa1c1c90c7e15dc2d155418c5e0a02167c7f30fde4a24167553f8322061aa9ec1af054e1c52a9dc08d055a4adaa9cc259049a3e341958f86a3ef0f6c8fb549580de35e46bb949500e63e1401c81e9008200dc1ed8f90aa630ed40dc8f8d06563dfa291d0590a4548de0d481ad03563dfc7c0851302460592291c10300d212340478f8b24ee148c3f992b7036206b40d58f991efe3e04091951b26963e5a637c1c702c9148e246810300d2023c93b8c6f1f3206c42914c6fa566512427a8c6f035a06ac7bf92db1f0131be93b8069011e1234081934125761c543f792b318de040c2468f971b0248dca4fc44527d131be2238f93293e169491580831f22035c06d842b0fd651242ae8c6ea93f12343f7922b1f2248dc21584aca4ef0a8415182a505523e247c3949f1f3541662158f9100a654c241ec2a5091e01a408280db094a128c7cc8f95011e3e0c0d885ad0e2a1fbc41e842b1c0a3e4241ec48f095a381491b47df9f16095c08282a9240a0b341428f8882ef05dc259479982d63dfa08bc117048116ae07f80768b0b0a1412482cc884b54cc7c381e9020a1f7c3f7883f0f3220f49598817093a01a421984b302ee17e490292711f120af493b8f8f03723dfc212824306563e32212c25b076a41620bbc433093a210c0bb84250b563e542c292511f31536625094d89e8702347a15537849254d67c295338bfe1274082952f1da21c347cb8f832a3610c43f992b3084610941e985ab09ee3e549c48f98aa6310a4905552f820a0acc128843304d15116334846f0c5e119a9c4c1ad03563dfc7c081a7288949462479251107a1f7c95987ef084651541e7846f2a5e3e42928c1a90552041424786690c5e494421192b30fe65154259846f0b4a4e243c280331f0206d40d98f8f1efe0cd40b152519af235dc1e683cf271249447c8552fa94215bca96cf81127706ac7c145ab87a63e541e78f91001e0f341548105091e01a439d931712221fdc41f878108de12cc2d586690bf217fc7c3952d1f3252842b5893b1f0a46fc9028f88aa5b214c7c145ab88de0f4c7ca83cd0c5e4e242d58f98a7673e0c0d585af1f014a462ff83cf093a109a64fce8f26211836306929098ef029c0d34c3d8cae405a617c42b08663dba616c30123e22dce02d814891532dcc4544c05980a31dc1c48c2e980730b464f838918e92fce5f98c03072a30f25f9c391071a2fca5facc0507220e345fa4bf98b2a4ecc51545958b2a28025d4cbf91751074e07d81d2aa571bf45cf552981ae4692796cf2d14b1549ea158ea4aa4b058436b851eaa4726fc4ba81331369158e25e85629b57123c6d555218b72156aa8fc6170c5954760d684fb02b1546e24785b1086212caa8cc3ef09724e9aa8bc05f0835545635786b506ea330471054eb80b21ac435983d929d551a62389468aa270244800829caa23265c4d1813312e536ee07f8dbaa6534ca425752c381fe52d49618e26aa1f09bc9978013084116562ca89ee9e5b3cb44f5459f935226740e889728aeb167c2ba80ee9d131bec5aa4c6987223a2258dcc6918460e246484aef95de49d458d550d9476542e37d8a16aa130d344cf5507803e00d420c5505933a1bec4d955018286375a7dcc65b2a0108b61168fb8aa07152c2de55018816121a808c4071189364e04880951b25400600d802d044520462a584ec8ac7113440885628aeb1b9c07080dd012e) (ReplayFast.packedGroup 6 0x3e5411c95490d5a18f41d88f890616078c561876d25ee4b3495d92b704e205d41ea42398016004411c8f8e876f18ec11c86ac867702940088f8f024e04946bc8d770c1a4e0218cce35151d0c4e0688f8700223e3c00583b106523e2c1278f8c84730ce41d840a581a23e1c03381231f0204642458073014a3e4c1db8f9b094a128c7cc8f95036e18549339366814b3e4c0688f8700e608e47c4848b00223e3c03381231f02022c08c800b014a3e6c2528f99036e4c5c91a8e35158502960f1848b02463e0408c801d041a17fc3ba8f430fb606dc0528f9907a612847ca423982463e0449d848b01a23e1c03381231f02022c08c93170e76205c06080151f363e4c2ff82390c5e19a211cc0310501029624580db0846210c768842900fd00562458031094a128c7c98f991f2a157c1e993c0802303447c3806702463e040458119021600c40da801500e60c4c3a9801109161294251873b1f263e647ca80c10abe235c1e983790472115a008c015024e04946bc8d770c1a0c4c3a9801500e6048c7c081b501a23e1c08580330062552419d80a51f2a0c6414091ad1f12157400840a5802a0cec7c9807302463e040458119036a03447c38067024a049caa4873b01820f4c33d8067001635e46bb862f08ae15741eb86ad0c7a02921ebc5190b450cee00a807302463e040458119036a03447c380670066049caa4873b01820c4c3a9810b00623e6419d8f950abe235c1bc8f8905020f56317931a86773e0418c85731d690c66033862f0c7e02960528f88862701cc0918f81036a03447c3806701160464aa4838a802b01cc00a42398c5e0a047c440159f36048c7c081b501a23e1c033808b02320cec2499317256e48d4959905909ea3e4c2ff9291114a109c7c88429002a0f5c1ea8239061a0c6418993e91f1a1c4c7688855086a1b6c7cb86e1150941660918f81011604640da80d11f0e019c2499317102e48d482c8f99289617fc7c9544b8dea03447c381190062002ca3b862f05023e246b9830b02d141662498f93290e03447c385ff02463e040458119036a0c2c309ca8f076f54dc7c5433b80160cec36986d502d10cee2fc8f9b02463e040da80d11f0e019c0458127024a04640858033003a00c46bc8d770d5a17542e682811f12078c1bc833b10b209c414186311f2a124c1c58f430ea605fc110855d1f0a46b41018f990dea31d219dc08b02324b34249934081a3048c7c0808b024e049408c8d791aee4164185833b066a0cac3568f8f1f1a06d47c9806925a6184c2ea8f9b1aa212747c48073262e034459383b71f054f06aa08456a67f35dc6bc800b02d22afe369949682332afc08c8f9aa5a700c41205059806208fa30ac43320b23b4208cd2d3054200c408c46138c261852997d54309a2168a98dc45707a63e4a969cf87054a3e2a95ac5a7092236ea937c1b1267d4826171931b266d1cde0d6810b000a4824a9f8736a46f3e1c30792049bd3124c15a92b6928b09444a24add80e6019c7c1844724563e443a0842b1f32233c99f486581f601d23d6c42b256909b6157826c8e833e2c2fc846d0e1a3e141248f870106482c06c955288db3e0c91b846d24ee17e47c185231f2a123c039806900d61eb43a08f8910ca3e6c2ff8931a40a3e1a432c63f257d1eb62508097091e01cc034800b01de1eb47c385ff1f36362c15d8f8f1f120ee4a4247ad8016512c15f8f891f36023414293c08e83023414292d48a0f4cbc210446d8e1a3e12005c00b1f250d8e3fb885282af1fdc256407382063e0a005c00b1f0e019c0d480731efe07140df81c71f1e3e047cc8f830562022c08181571da210cc99f433380ea0024211415782ae0cca1afc42b1afd055e0398f7f037e3e0404581a900163e1c0338f83020607147c782b1038e3e64214933e80e7123c0058f8703523e0c08180730a063e640e481c31f1e3e0490482b1062e5572039cf83091e040c3258ed100e63e5c06b92e080e73e0c08180730e961fdca8d407380163e1ca8e807302ad0cce06b808282bb07e41404157862e3e3a08bc1011f0501ce0d481c5038207247bf92090a0e3e62005c11701ae002c0e281c71f1e3e640398ed1234a007cab08f9b0dea26ca039c15700163e0c07d8063038e3e640e28f8f022e06a4039871f25de1d843d6815d29063e24248953a82bb002c7c181c71f3207147c7811703520c2c0b0832b134a3e341db836306be076417485831261055e00580e901c603746bc8d77007e01047c28f9103d2090411f86d5066605748fb400b80161d0418581571f363dfc06b80e91f2637a42fc8241003e54e403f4157aac2035c00f91a500173e0c0058f7e804f3e247c28f8b052e0a1456e400b9da2045c07d800b1f3655840f481f11f0a3e2401f80730e321c84939927d004e11b47c7402783520704013920902ad002e76880fb022e06a424988650016000c0029283157f0aa47c5400b822e219407d81a9157e01cc0058b3c957f018c08b81a901f6219455f926f1f020ad40e08f8e8e83035c07492d2822f035c074874125a61d0408b8f7f01ae0cac7c691a500a23e1412a8f8a822f557c08b8740aabf03a411f801f01ae46943a04117822e17e43078f9b1f2637a606b8e051f220c2c7c1849d079e040c2158de908463e3c3eb81c1039246d49048c951f31045e06b80e9022d))) (q (ReplayFast.packedGroup 6 0x49c039801500223dfc08c810b21b100967c58f93014a3e1c2ff8073002a00447bf81192a6e0344013400d802a02947c38f9300223dfc08c8073004a3e6c2ff800d1f1e3b8c7c54025802a02947c380111efe046408582c105763e3c7c481b9062e2ada00ac07300223dfc06880a51f0e3e4c11b8f8f002a0ae41608f8b1f123e6c04681e30bfe54dc968401589ea00940088f7f014a3e1c095830b046e3e3c7c984fb1f2e056c7cc806502324adc9778239002a3e2c600825102fd00560528f87002a3e040088f7f00ca04640188f431f122ac48d482830766487c7c54239845e107c03c8ed108da3e2a095c0111efe13d408c810b025508de0088f7f09ea02947c3811902160c5c095c12b046e3e6c093928282ff05fc7c24237825602947c38f93023217fc309802582b63e6400a8f81004a00ac005808f1f2a12842b793e301dd04ae0ad8f99002a3e0400580ed0256023c7ca816f8ade168a095cf8b01b202947c380111efe019408c801d256e4bdc0958f9b05763e241898ac282573e4c08c85ff2a6e08da052c0a500223dfc11c82bd1f1e06e400a8f81025604a46bc8d77157e5542052c15b1f3208e415b8f89057e3e6c04681191f16045c0088f7f00ca0af47c781b90e76030411f80ed021600c4005816f014908fe00a8f811f2615742b787ed1f2908e600a8f81025600cc00e8025005600c46bc8d77047e09043058c0882b700c40ad8f8704720af4aac815b1f0e08e415e80111efe06ec7c98503002a3e0409581290232042c0188d791aee32543a587db00e64ba4046808f001e3e247ca84270bf235441238641066e1ab211ccf8f1f26042c0088f7f047232543a587db2512056c7c381bb0a06019408c807325d254ecaad423982b63e1c18580111efe06ec2bd80151f0204ac0188243047e3db4aa8415b82b63e2a093c031011a023c7c481271f29056e0088f7f03763e4c28181190216045c0ad8f9b04de00c4046808f1f123e54106c63f2019056e08b80111efe06ec7c98503023217fca9b8026824f18fc14040279ca61dac21340159f26123c00a8f8f1f16056c0058e350116009c7c380111efe06cc7c58117024e17e46008f851f26046408592e9151e13ec1288f9702ff1c3476840159f16009c7c380111efe0c5c00a412780223dfc0138f87024e0c5c7c7830b1f16056c00583b0824f3e4c2478f8b002a3e3c08b81271f36009c7c380111efe06cc045816d1f26019408c810b004a00ac005931725d248d427a850309f63e647cb84a51b164afc99781091f12111c3a08d72802b056c08b81271f36009c7c380111efe06cc0458f9300ca0464012802b0062002caa4934110a208e495d84f50a063e247cc8015050203bc317863f1f2a0f4c22b855d27c5056e08b81271f36009c7c380111efe3e4c16082bb1f1e3e2418b848f0471049e0138f8700223dfc0d9808b1f2612741068f8a804f01cc0b6812702b600c40bf82b7057a3e247c78f8b004e08e20bfc12725a5056e7c98011004a00ac018800b0916127424d8f9b1f320afc12380ef05ca04b426884cd27c5049e0b68f930022009401580310016049c15e8073047e0c2c172812d09a213340ad848b093603bc9f18f9882b700447bf81b3011604640859282824f01cc7c580111efe17e47c7860f1f36182c09380651f2612740d9811901164c5c08592e909ea056c40b803104723e240bf82791aa20a0c317866d1f2612740088f7f0366022c0328119071a49fa0bfc0111efe022c032817e847300447bf808b00ca0de40bfc39b1f05056e0d9815a824f3e4c7cd849d00223dfc0d9808b00ca046408580330062002c1858f8b022e08fca4193410e7603b47c4925f0fb60de40bf855d06423ad47ca83d311ae109c0b78f98800f01dc003823081a306b47c140a5a5d2009e185824280233e4c00880d11f360afc7c3823905763e2400e80d91f160c4c561830b001605a400880d11f360afc7c382bb1f12078c08c801d01b23e2c189806702463e041608f8f06f2045c09280a50116049c08580311af235dc013831902fe1d543a987810716216424d82831f32088428c85ee863300440688f9b057e3e1c7c5811900ce045c05281231f02022c18c848f26810c662ae801101a23e6c160812305763e047c78f8906f2007406c8f8b057e3e1c189802703c604648d28ed101da00cc01892cd0f96216413882830c5e088475a85e10bea3e547c883d3089a10bc02083f486270944aaa4239802203447cd82bf1f0e019c0918f8105823e3c15d8f8906f2078c7c58117014a03b40458119021600cc3b692f7259a497c95b827102fe1254317823881a303447c542398aba3ad47ca40d19f26048c7c0801101a23e1c15e8f8f014a022c11c8ed100c612740188125024e0c4c18c8f8d076a487218cc125024e00c4195933f04850c4e6bc8d7704b63e3419582430c22525a11cc01101b23672068c0d12a6e3e4a106c1170bfe3004a9a40d18926019c08b80a50022048c7c0808b02324c5c93e923501a23e3c41d8f8281a30ae47c481e3041a3e4a052c1232a5900467c982391f360c4c01580250016029407780f100223e3c0688f8702463e0404581190bfe12747c181ab063108e6189802b004a002c05280ef01e200447c780d11f0e019c0918f810116049c09281191af235dc19d862f076e) (q (ReplayFast.packedGroup 6 0x1c442fc952f1f36001c0f1800d1f1e0b0405280d11efe372404980971f023e541e99381023218bc3bf87e304e205d422b40a5804a3e1c046848f001e3b442198f8b054a094408b802780c6486a006c0251f0e078c046848f001e3b442198f8b054a094408b8063001a002c01392b719ea4bdc27a81f10461009e247800f1da210cc7c580251f0e0a94128800d001606e47bf802704621dd49328719128a00240b284f51ba5009e0dc8236804b3e2c08b800f1da2018c0068d791aee01bc0b980df05420afc15b82bd1f363e247c7808d09263e4c219815b1f0a07a421280250bf21844093866b0cd2096c37a86311f1a3e647ca817f24a21eb47c84025801e3b447c5811702e60a8415f8f9b056e3e2415e8f8f1f2610cc0ad8f85004a124c046826f21023e44020802704b63e3405286e1284a18b2013c00f1da210cc2498117025500960b982bf1f363e2c15b8f89011a0af47c782a101be045c0078ed10852056c7c280251f2610a42498117001e3b4409385f92102009c095c1d31c1a1c84a98927d1225009e84081e900de003c768800d0072010401b8f9107f61104111802723e1049e0bb823e804b003c7688f8b022e05cc15b8f890852056c7c281e901be01bc0068d791aee096c7c68f93004a09a4308817e804b3e440078ed11f16096c7c6811702e60adc7c482bd1f1e10a40ad8f85079e11240129081024e3e0a012c00f1da2018c006800b1af235dc2fc860b10860094959812b1efd056e01f825700ee1c8493e815a84df07a402f85f5210218b411182dd06ce0c0a134c06f001e3b440068d791aee095c12d8f851f1a07a4840832d02ff017c2fa8d4123ed05ce7c5800f1da2002c6bc8d771f26123c0bf85f90c1e18443058f9b055205dc11f825704b63e147c6842524ae23f4195866b0cd23e3c1918f7f0c5e1bd435681b91f3205cc7ca84a10ad62dda11fc117001e3b440e980390012010401f88431f223e143ec85f503d249f43df822082ef123c0078ed10866045c38c87230f561fdc0bb417f9f263e2c0078ed1001649c47c2803f04ae074c390927d0fbe09040bf928e82b70a8c0ad423786164ecc7bf41f186160c5c3cc41d3886616aa0b5c1f30481056e14282cc80e70aa495b400f9f26074c7cd8f8b24ee01cc7c1815b1efe06b4032848f001e3e5c22393e90e1a3e447c2842b02d64adc95981f104723e1c1248adc82d702344678f89049248da007c48f035a10c427d816b001e543a0e9cf8b24ee01cc7c1815b1efe06b403284931f26074c7cb951b09f60b3a0e9cf93046e3e1ca9b81d282d710c4134415b9f06056c0d88f991f26148c9c48f9482b73e2c7c9815b293e3e420adc48f00d249dc7c18073001a002c21583cf02d6111c386934b02ca3e147cc84f50b5a10840ad92b31f1a4adc12a88ce82d70f3c2158f83091e49dc0398f970b62056c7c683bf02d607647c38763049e1e5a0adc0691f0600340058165246213d47c7842107721f5c9598761256e075c045815a82d749dc7c18f970a463e541e7842b091e01a403983bf047e09a47bf816b1f0a09543858f9b0c1e51bc902954d290a3e22134c1ad09f6141a0b5c00d00d6025c02881e9006e0f7c7c1800b1af235dc8468eef1f1e420447e948302d606bc3078e711f1108fe7c183bf069208fc12a8f85048f0144905423f87962c5a11cc48f0856312211bc4471f06148c7ca848f010648ac90581f11f16036406d8f91003e00843ec92b3055210ac12088170fe651542fc944483a73e4c1548f83091e01cc0e98f872a6617fc7c292c70eea4bdc41f87930cd20b3441d85850c5e0a0c7c7922d1f11074e22381d30f264acc0f8c48f010648ac90580d91f22007c21583cf048217e421141d39f06244c41d83b3077e3e3c7c683271a99001e7c980db1f0e001c7c281d31f3654bc768870b0105001e152806900e6122c06d800d001654cc7cd84a3094a3e547cc808f07a61854aa293170e2a4adc91a871925661084aa384f706163e5c0038de31da1074e15284a31f2a12947cc8615011e01cc245883d1da200fcaa28e0c82ff3e6c2518f95094a3e6430a83d3011e0774034807309160034005822903d207c47c28f8905460a14aa29317256e20643c092b3237e108421186332a8e140427e85030f2a3dfc1bb954a825701cc15e82b7057e3e3c7c48f9b037202346f441279f160ab4130808d2a9a03ec185806f00c60034005812b04ae049c7c2954f03d205fc11c807503a63e4402f8236847301bc006803900823e4411bcc6d1f2a12547c9417f877205fa0e9c42f1f2505fe006800b0e321c7c3dd8761164e074c0add53f1f0104ae7c4954d06163e2c08b800d001604ac7c783b902b605fc195832d06463dfca4a8737167905fe7c5812b024e3e3a0adcf8f1f12024c7c08379119104ae151808d2a9a0c2c08b800d066a0c9c19b832f1efe3e3494b83bf025621cca4a412b89160c2c00587190e3e49cc3b0815903b213d42d285810b423e62093cf8b1f1a0efc12d83870792267208cc251022e4bbc03c4027893a3e5c1548117086a009c7c4808d014a3e1ca9b8268814b3e5c21a925721023e3c1958f7f09f606e4a8740278552045c01392052a6e3e1a013c43504d224c2012c16502c6143c28a9430802b06bc8dd40118362499a006cf93091e3e0c00680251f36) (ReplayFast.packedGroup 6 0xfd22b5c56b09421d22008c5ad00213dd606e83ac9e8707a402886211e85009e23780268d731af435c4f6d8a9613ca7b5d18909e1253627d84f922b91346268850309f245e2268d17b09f645f2267c4d1099e00da1efc3df12993d0ea4082409e4713a40a54efb9df606ac0d990549df73efc8284ef99df63c2c0d68ef89e2b194c2ee82770c893c4e25194349c6f0d7c71b8de491b3025446c4011891a040c0088738956b07047034aa7886641fa066c0cd154e2ad2693c5c1040e179a67dccfb1a4d3c0e8fa86da9ddf0c447914ee394622bec768c203040e2db2755c6f714cd39c67da80069ccf0b4c0d34e53a36e229271ac08d05464ada717cca5147137f659e92d9289137a627b84f920ed374e0e184a123f600cc75d4c41890a31042414d7b840e44dc6bd4dcf8b82413a6d3c4c7028d3676a6786a71d2935ee1ab93569af317049dc4d7798d2313a6b9d42b006e17744604d4d803652b26a2d10d229e09248984d4189461192697c5932a49348e85c83ac8acb0b041d6437f8aca0dfa387c2b7057a1c3a689c0df2856344a635cbb5156a04cc63040cd819a2a9e6358aa71579344e36b926b2a4d2a9e1ca8aa699e713042754ccba5ea4792654c387193d325652b8991026627a2635c38d07122ab2624c6a90efd30f637c8a20985f1bec53d432385b20c8a611c2d91f4d0c961928520846f0fb411b4bff97fe288a603d29305e9300e2c685b897ff26ac1ab89e297e72fcc6014bf98d3e1a5c35286ab02b92f9609292c88d731afc35c8c22972730cc69148cf8356233a302c6c10c092dde0d58ca896e3040ca8d449389265152338c64d0ce1294e0188a52967b12549ac4b3788e22dc21afc48f06bd2cae32f9458964f49748794b238cae120a567c6e5159d2c86079948e962f13dca274add8326511a382c6d90e092b0e32694b8957f1304a5e41bf837e489255bc02f249d01ae03592a28ebb19643ae40d589920352558c2e5287d2a3e32c829e90d712944354a53803a2f92518c2e92295258637390fe8e0b1ae4382493b8dae503a3ddc7bb280124c6171933691fb195c70042cd8ade0b3246bc05b23d1233e07a94fc9193051c0a5805d1d9d22960d994a890e701641ec847d082d21a62b791ac90b30aec31f8e668e1f1a7471746f5837a1bd4387426984d210c4617426984d210dc21e8f6a84d309a48bf4851828204ec7bc4843857a091241fc5430ea62ae241ec6591bb120be0f5900c9033196439b829e83f708ec0fd48178da6130428d47ed8b824ea23f1c3ef218e49e43ff46038b82180a3efc6e709864bac67c47db8826106402c84848c0b171c331860488c3035423080ef0b2f165c0c147d9a99a1ab23dfc62701911eee3dd853328051eee517852d14611eb6635938f149d1e6627486408f2f0174a7d47958b9a4bf23c0c521023636e23bfc34106860af40b54775882e1b7c1ed476b86d61d8e180869f0dc51d562e091448ea7130474e84eb00ba105c01983dd07b2146c29081c72462058c6fe807b1181098e16e82628e970b6c4244741891e12ba39fc04707e6351404f473b841220843ce882f0bc91cde10f82230cb24d1a38bd0e7220e0c5c82e471186a22752346c51325b514260d181a70a121a3438886b30d6a0474a3e81088e23068c0d38a9f23a914260d389610a11192e247864a8e1706b40ea468da12a362a336c513290d19ae9a885df23a6007c0a346698b821b1c346464385b24ff2318c60f28dd0c4e2508312804f1264013459b8b3618c459b464180ba3f5420c463d81320a1c7ef463b93e20d4450b4633803e00c40a446319646166c1f48b2a8c2b04fc09c8f788c2701746b345ab85fe489a2cdcb21164516564c68a5302662792282c1330a0916161c483951909160e5558b93190d160624b922e8a53074c24793308a470fbc9d3451582423f0a283d4cb0e2e4ea21bec63725160df2280c2dd129a4f5a27ec65926f5138673f821702fd11b608e818888af015405b4427840e4bea212cbef17fd0fee6198d2e87af19449b143d58d1e1a648c843d1806a09e413f82bb1e050cb6103832d05ed0efe1df83d11e2a093485e43d184ae092478943bfa1623c4412890ac876f011c07a8195242a05ea1dac65918790e6e018801d04410e2e3728da686ef19cc6bd433ba86e0c1a19bc40d09e10cd6a3d945a865f0b741808ea5042a057c01b432d926a179a191c2071f4d0c6632f829e86270f6475a42cf99e6160c68942bf857e29e452b852914c90b360e1859a857f0afc9df8a4e857f14dc60342b78d3a1aac1a042718d624cb2137c0e9048109a661784391ee9089632682252932190a006c06f001908fe16c820929c2099c499819705e908de09992f509c108c617081391d5507c620184f282ff19742fb41378e7e04da0bbc16d1cd105d61f285ea82e707242d0415b842a0514183412b8cbe332a093c6a90d360cfa08cc491037a1c5208bc06b088614ea068c47d26dd01ce0808072814b16545fc8391072a280a036c1031b9d009e1e89222804b0164636400fa4a631dc5584007801e0424003400d83d247da003c0071f25002e02084390b55001e7c580251f0e0a940078ed104a2045c005952f000e10cc2478f9b001a3e2404a82bb01de01b47bf80d110d2009a006c0251f0e003c7688f8b04a20a9424781170866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e2998d331129d4ec629c8a58a74f1bdc8fb4c5187da0fac6284eab8a663aaa9c4d50110fa4e2473c4f7581be3dd2940c6e72502132483f539b80f64e461898524a67f4f5419bc2df23d20cdc82c42bf8a4e16f415f533188120fe48f4902310213bbe1f28eee9e93050c43e84f104364cfa2c7c54b1d9e3d242c7933107f2119a40bc541102d4a2e3e88dd899f70a945bc4cf199e233ea602c65924f12fd65fa8c0499fb1a9c9458e7e859f0b3c2bf8cfca71f050c9e6453799d614dc6944061806a00cc010822100c14e2620483f920b14dc601984cb1b714db635582e11b714d9e615853718394d8e1808309027e41629acc8ad20b20c0a0e2c3c70392071428e48c781b2035c46346f586aa280224fc49f0de94d5e1cd830696e70c04181839b16e5423616f908c8fd31fa423c534d8cae4dea93cd27905314cfe1099022a66f10442008036a3bb0b6c13391dca66348f475c532f8cbe3762996c593186944de3599136a6372c9c1e353178f02241a97fc65b28b14bf60a58006a5f71bec65d4b2996522cca97ac6f70dfa30aa976c6fd16a9304660c86f918214b9608d8c6ea5b3481414c52d3a8360522968c0ab09094b2602b805b034d257e3d1895e9a6f133469b4abb91522aea912c40124494a8e37b89b2a52f048462152938ba2174c8f452258b9a10449124d2f898214fc6975291964e01ea945c13b09e14a0e08483769a6f1b5c69b45658382159293cd0cf053549de1ba8342a3c705941a04a5fa3c6297a6b5c6ff1ad549ae1fc853aa4cf00d40108220a4cb1bdc37e8d28a4c70adc0b552538982149267dccfb1a2149467d184a12479165e2648596a49f3ab4a458fa2a47b130ca44811d0aed486e90d8342a46f035c9cd52358d661b9c26186aca45f013c27852258d66408c604522385a60a7255bc021156d487618191bb1859486e16e832902ca046c18152158a6626928f4c14523d11ed614c87b50535422687887d099e742242764abf957e14fc20b8cf2a3ef299c2968a588a63299c2988a7aa3eb0d94a334d738dca35ca8aed15d262547a609e8036a3c714b452851bb82360d0a558cab106b146561d280ee980f12e40998c0709b935de265907e990704740a44c69a9e2320a627c53f19e530d629f85b497fb195ca2c481b8dee1bfc64245858dee313a1c4c38917fa0e242c28c34871335dc1c48c6918311ed602b82228f670d5c4eb423f8b8608fa2f4c5c30f661ed440d86f3106217a449984750c7108fe11f85e4a3131bf4519517f85ae3b128bec05f204545760b89390a297207c41593b0a26f130483f50ff8d5613aa464d4bb119143ee0968337006d43ce2788889098e131410a820f006d436635986ad21ba138c24150bd8c1e1824a6b50b985b24eaa578d1b104452b865708af0a15b437c1e3509586e20f2a570c20915c1423e0e081a09f873f0c4bf508d8c660c1a12ec203200a0b1c12e4f8d8cc24ea200cc0191f193dae00c8f6a91b3006446c44cf8032133a6b9c0191ae5235e00c88d69a270064689485180322142230c01908c10cee00c833a89c30064270432f80320cba28ac0190a293de600c8f78a0ff00649ee461580321852280c0190a010dde00c8376804b0064012507b803247da83bc01923c5418e00c9526981300646044e7f803239fa2bac0190ae9417e00c946097cf00645f340d580320352636c01918d9098e00c82628a77006429d5059803250da82ac01921f5414600c942aa09f0064a0840c58032031255bc019156d362e00c8d8a81df00640774037803200da811c01923113f2641693a8875f17041d74fc38266275a7dfc65f250d3ed6357838a9f631ad41c54fa1865251b2757ceaf27dd3e1632f8cbe9ddf02cc70481a508964dc26fcc5d51bf135e66bc908a9dd3197c059829c9af33e144144caf8e621ab2470c1d114651cc600c8730915b006409f9438914f046c0b248a1a87a059238bc7171dde3e8482f489f879e0fca44ac65b250d22463289286911b0b64762488991c20c1a43ec14311c239e243cc1431cf21aac2764877a16616b488748718492353a073c657250d01be8178ee9049a408a030c149060d00669b6862b003100a62a891ea80334bfc4448caf00c20064453835510e10066185834901ce01bc01480190d5e25b46ba8625082e227c44683eb0c3e4bb491e913a80c3423c43c8889195e0d240308fb1114e21dc456887d12da47ac312854d05b22254293861f113e224436184b91af222827d8d2e5114d32be9b6862b195d3e960a184f09f37093483141cda7ca0dd2030c061069232bc31581cc9a57499438c8944924f0454493492d891e1082493c55d02f5238635584f0919b19746ec48839a560bc2268c4d120f50ebe4129144863302cc18c40e583620752071c14309e21aac1814061839a505444180e501c618ac1d788790c3e01841c888e080c323349a68060919b01bc49391951199238649688e106a20182792c24f1e493e6636686e29f2f19649434f9584ae3cfa7c9c4d120f108fe40f88290f5e1e343d1823e9f23130c5544bf985722fe27c7d0fd0dc244127c6c6b32836139c46b4f8b8cea52fa7c4c6f724c52bde5728af691bb23747d8819903263e927c3c0f9020a3f9a7c2c78d05193e0e04d80069f030a147e44f439e86091a7bfc477008e10ac1e782390f92) (ReplayFast.packedGroup 6 0x1e2216fcca507164854293841126d60b7a208c6e717060f648d685b485bf37847dd8eab139a29fc4c88a470406026c21e8ed68417174c83c83cb06ca0dac10584e9082208ce18386a50d3e1aa416f9287203a521a105c5d320f2236c1198f97041508ce6f0936b1a01082e2e9907920060f2c0cd933720f20f2c0cd948f11b637842e98fbb20060dac1d986b505d218b42fc838b19e64a1c27680370cfa0bec1ed94770c223e5482681df04661db497b87690f26244c105827f1fc922263378df88bff18c433f45d387960dac2e985270b7a32922e9d0790796222400f803520aa0d9435a94950716174c27e8a8f1f2e11ac22b921100f5174e9a786b5111200d483c83cb003e4154134836b292a0e2c16f85d30c5a13942ec85f926ee183435b861114fa522c53e801f017a0d2436d8857104217fc1a492c68ba719542e985f691130f2c0cd9079291e222429384ea91131ad4444838b0eb922261e5836b20f2066c8b0862d291e400c1b286b5071622240a282fb1ef2525405e93fb292e37643be87d50e9e09fc3e0828917160fac5d054978c5a1ba4356861114fa522e4d88f4b9e96522aa4ad34f1ae94fee1c580bd27f637643be874f04fe1f0414491fea7f702f41a4862d0d721b6c42b88211ef217e4374867d0d5a184453e93fb0bff17fca458439049a17aaa45d48104923df29fdc3490d724b1e36d885710424fea8b0c6550bee1aa42e8948a84674b1c11982a522c117fe2ff8f4b88663b7a2ffca7d1dba17fc1248f4b1efe3d329fdc6f716b22d749fd8b38a91f1aac262948ba3d20c1aa25c42b1ec54956a259254a90f19f4a8f445f88be03baa42c84b1e6d3c16352936a9c5f3c1421c8e2ea8c3481c1e14f0794ca29bc2c48a8c8ed71dac8394e2f88563c1a652cca51c5d3ee62758fb92045513e53e824f28c23df290ad21513614ee682c93b8994b3294a274f39887a10dc79c530d848e020ca2d88c6a0f33ec483c46479f66191a92ad16f08663d72425c43322591cc63d6884a8c8f191432380970e6143be1b583caa0f341e4a4288f9151e4234a2390f101060dac18380d70aae1eec703827f24a9407680e83c69f2b3e549868f2f04a244127cad1271f2a43baa42c3cb06d6155c9d2c7bb11b64dac9d254779e5e10cc88d53a587960dac2ab87bb11b633fc9d280e708254e961b593a480c30bec02e8061083150ee95189b0a74b155c1345255845a3f944ba51ab80ba106283cc24707960dac2ab91ab00be41e28d5c3cb06d6155c3dd913b1e7e41e62de9078972b04345ca513b91b6085c67f947704d141e62ab826920d141ce1348cfea0d346248d54f3f8bea4f42594c0f524a9212e594817982f2212c12782531ea1212e79f825b224d0c464258f3e861b41a4186943b20e50c36188830d20f141a68349138a09b3cfc219913e94fb44ec8264a4594aa29f453693a514894f469e88418a1cb12242344981806600840a4456d845a15b44bf898307d22602425d13d085e44fa165c0fd054a0b2c3c992ef25ee212a799d07707b2084c20c4f2984b6096412990e48bff3cac7998ed71e423ca42ff8f7ea9033cac2158f28a8f7506c6164fe99fd2422aa3bcfbf08255186129913b887210cc89d4edd9db610ac76e4f7d9e9610ac7a641d981f60762489cf5112263df20cdc36503355156878824727d222229a7c7d508561f82208c5f1080210442fa928720aa13a446d4315862a4d3a19bc4e907fa0cdaa27ca790a5e299282ac36503364152a25c43d08623d62a23d0f1048e0c22a22c3070d5613ba90dc36b28b60b7436883a3074a49c490d53b9a3d20c0a6afc6c31abd4cee2e193b8862b4cec18a52df81da4b7aa1fc3010606016c8d1539587da4e8c6fd50ff8be617c487f83009e2f3c5c78e4e7f9cfe41444604cfd9f72102c67e51cba35a16e27f8c2c91f72102c32d8ff10912015c7b594f7016a036c75a91ca8c6b208441990e3272a18d2a1ec4c322920f642bb5439a39e3de460451e58d0e137a296c52d1d5d3bbe8f28c39025e3bba14ec09501220a729d4c5c70cc64ea2a1bc659012a544aa1acd9321b603baa18cff11112104482a542b91f20a7a19dc20f067550562058eac866f0cdc1815149898645247d144e1842e101c27044d589aa438aa08c20722453f167e280c8a81f0bbc34286daa6db156c9b6540391f243c40d34e979d2e286aa00c24327fb007c90553f9a8de19fa67dc25119f54fbe3738f96a4eb09448a64b65a6c231b40954aefa4ea2bbc1018b648e9712ec3a553dd8dee32229ebc69f26d94c5e36984c10a7e4c5a68ac1031a2906060b3818102d14a4e74a8fb925260b22270d00309c205fc354815aa13b262c84e8a22866f1aac19b53d58cae19fa7cec6e70e3936060818d809f13040c7ce464b81f6192a433cf8910cd3d26a808f48a52f139c94b48918dca2242529c03314a52f961988be4a78313149ea4cf580d233d2283c6c90a0d20fe367883e884f0d6c21345018d6a1402616c2dd1859045e0298116a67f1294aa141db81f6076a230c4c908c11f7e35987de8a5310cc2944101820254f2036c1b100d91d4607e87509b03123c6c04f9d8362530a270cf9d09c1494677493f91c1148f635582fb267d054691e846701d6054492853bf80ba106a51ec3ed07d628f2927c0eb249d4ece35683db09ce)) (q (ReplayFast.packedGroup 6 0x3562cb845f01a90b3e1678d1d0afa3422298c2cf1a510fee61983fb172615f468745118dee14c2286c6a5081f091c878830680c34c34030415d852e0a7c329815c86234d8c107821526b10b7e37386e90dca01eca5f90e4838336240e042658bea18b2105d44f0629066e79c831080c301841e540e38416290a030c0e306ca0dac0cd826505be018219bc1ab035a1d34910877085bf231c2dc8cff0b224d3ca5f8d8b1c51018616f826500c20dac071840f0ab6050c35184f11d060dac0648336881f39741dd88da85bf0994030836b06ca038c16f9243019233fc209934e85bf1b9c35186e50d3215b403d86e70d321ba4351867f0582419c207426581ce0184132836b0191099603082650826038c16f853f06d62c3a132c36500c209941b580e30c12156c1e386b50b72143428894db0b1a0724376819b1d96231c80b862d290e437c900861526ad18262608fa48ba736e401994568adb298c019846a84370e544c9417f80be4f42030c06106ca15b410d821702fe0f1c98d92110169166e33189b28adb066c1b5836501c618b40bf86a30da60f1c9088e290582362c207d2170a4905fe35a8d7502fd0b2e165843928950b2e7b0843322e905fe030817f0436085c05e931b0be64a1a0e0c6e50baa174a0bfc06105fe038c0e0890708260be40cd836b0d6a18b40bf820f042a196433f86090ba64d3c67f417f81c607041b582cb02fe33fa165c5910b7105fe03090eb0d6a07042b6836b078e0e6c91892670a4e038c17c840f05fe241c2098365241e07f41d982e908ce37cc86f8a7d02fe166c165825112ea262c5228d7912f50b2e7178ef90595166e2cd8a9715222a649dd8a928adb16f40e0c36b038215b42ad83bb11b64daa327c22f131915b603081c1043617d410982ff03363daa0e0c06105fe0dac1b280e3076618b436983c70c9e156c1dd913b0826483c1cd90eb0ada07040c484c91b71193e071836b0c5a1b4c327806105f2066c1b286b50e624d749e98d0120f613f4308473181c6130403082ff09e105fe5d78ed5085e3ebc003817f032a402a327c6e500c20be41b580e30d6a103c32792868ba73c346bb8036881f1b9431686d31586175433887d885973b74922933301ea3b4c0218b94846710e4219915682ff4064217901a80c3038c030817f1122225432d929325fe1a8c34c86a10d4a42342fb8307081e052408d939100f61674a63417f80c205fc165823287ff3b941248ee68597038c1658f05060d0b2e32a853f238617dc350936a846701840bf819b06ca038c32a82cb0bee08cc8e193d7060d08ce32a932d2862376439a869929fd01861b586b5046642341ff8d750d4a38a43168cff060e2c749a784a700c10ffe1b583650466423480e8cff082629f47a5943a846705fc071836506d64c5c316417f82fe08cc949908d0cb64bfc1b592930ab6066c1b280e3059617dc1ff840f20b200dc33f83070236147483383c685971a9c354869b0f020c1a119c36501c608cc183869f06d605fc0cd923d26d908ce165805d04660524170c03308310b2e1b582330ab641ca119c17f028a0f1c9a283c706ca1ad432b8de10716516413e93390efa48443e18b2725be0f0405a81051c52129c3ae82c120ce19eca41935b03ba243c2fc87890fca125c6ab420b8dfa291a0bfc36b02fe066c105855b286205fc1b583650465082e071817f060e0b841e3869f0d5648c4290417f86ca0f1c398836b02fe156c0a2900301c613041e382fb0336082a0bfc3c7268a0dac1b280e30766174c1dd908d238640747ca82cb00aa02f414187510b364dd40bf47519ede44f48ac9117054a1d42165c36b0776470c9a280e307660b2c9ba876b8caa17da165cf950c5a166c2fc8f6f227a45647fc82ca8ba70f1c1b285d30e63484422b45d3828a400c07184c1078e0bec0cd836b04171ad4593907f26d618b2071c0e32806082a1e2cbdb13610b7e2098d4d1a02050c43c917d09d9038e07182df21de082c2ab8143034e032402c83c5066f050c0d095011bc20ff419b91972336088482a43c58286068406486b526ba0f149e98ecb248e0f1a1e2c0c90286069c02c841707ba5174680901d1cf21a9434f94871bb10b7e071820b05be0dac37186250d321a7c96583030286104a16fc0e3041603249d2814310f21db427640e381c60b7c1b5861f078a486c5cc42df8416155c0649501028621f427890f30d3a1a8c35392c9250e063ca4340e384ca082c07185bd0ed609a4839861f233e4204398426584d20b7a105d07928aa0f2c0cd907904160bfc2e982650a4e13b4279876d8d46131402f87699bc2105a2e9c2130bea086c7b542658796082c17c82ff03360dac1b290790d6a18b42e9805f0716099410784fd1f2e408c13e861107fa43ec7148fa11f1518469b7807b24ba48448674265a0f20f2c1b2836b0416174c02f839b27a6063c7d9816708de195c6f080810f121f04a2c818d07821d3446d8771055606cc2ac85a50fc2123c06582648ba70f2c1b58cff20f20f2c10582ff1d5a0dac0cd836506921ad427890f30d4637841c584b70ba629fc7838a89151a27fc5098a6f1322170c9f391da8ba71ae436d885710424b1c37b8a81139e4f84524420b84160f2c16fc36b19fd082e83c83cb06d60d9435a85d30416485416f94751f2e1f0ca418411a5e6) (q (ReplayFast.packedGroup 6 0x13f436d8dd90a4e1a8c30884ea8a73254c5e68be31d5e188429c4bb395e607f42e0918b103e1f1410f86590cfe2ecc7c68afa8a732f0c29c8bcc99633b9414f45638b12158a656c6f71d55137e1f784de98d705c4a494c3784060a3a581c5d518112bce61b93f28bc70b5c2f14a9995e60d6c1a78b028573193407482b915312f7e1f5864297571b6437e8ad115a62f7c3414af397562bca61bc79104e92d762e08c3681ab00bc06a4b5188163ee219dc01f06752ce61a694108ebb09443ae41fb8bb207ea562d23521b12a9e9e090fa94631b5485e495fa612529a24fc2b5093d2326081926e8bd308242f4475d891e2a9a1dbc1ab076d045e1fc81168d0b232475c45bb8dee3cb2213c1a3034e047486f44118a721a0a13ad2691f4a1bdc342842704ea2c5454d8659151e376427e8e11292605c45a842758d0a09d420884279ee609d437b82d5084e2ce454d8b4116ba04cc8a8852312be20a2213c5bb158a333466c81330b86109a2ddc20705d216ec67685c31e5a109a2ddc2e907de17ac41487a31ef1163e36c82071bfe1bf45598171274109d616a82e90d0a1b642c794090d2651d41e390950ce209d41d28c5c8b1f0b5437b868517223dcc2968b39158a315c6668207228224d4656452d8a5a163c10389b28b1f0b643218ec519620fbc3108cea8a5b0ba458a8c6b18c2081c1f78ef482a335b474282571c61031e261858f02a2031c3ae42d5a4d21a1451882d4870b395c0d142d592aa1bdc3428f7300c2540ca3a806125520aeca2d8621270e09849f78a8f078e0ec41c380d70392115c2dd83070a4e151416a86db1be614b442b8ac719c605c43d883849f4b28c43424f6fa5523d2e330938a88231964a3a8a8f1bb2354470884110f852e4635994089463428432c83c70b72436c6c592a88d0b1bdc5248f4b1ee61bdc51886852a561bf49768b9110521e8c9878c7297231bf4518918b27c234a431091888d0b1bdc7b98f4b14620f847b7945b1722273c39d88571f4a20a43d182ef0d0a3df27d2c5eb0bca0f943408c4f0db63e2ea8185329efb53b436d4f4b8dee3dbca2d89ea97232e445244cada31617ac66b83ed0c4232b25c8d1bd13d628c44e7873b10ae2e4441487a305de1a1436d8f4b1da52e462f58b9107de2d027bccf2d05ed2e466cc8cb107de18845c84f6fa4d24a8c7b78c5b1ed53dce37b83e115013dbe1f086f71ed62a044e7820300c23ec49f586b923ee1b6c42b88212116366466c83ef19d93dae36c909499630fbc1f58cb09ed315144854f6787de17aa7b0c6d90dfa4bd45ee8d291ebb28c48bf4f4daa0618b27a5d3eb23ed1dfe0af877e9e8b31bc2db43e18dee0f849f8453394ce14cc51d4f3b8972508a79cc4bd2845312635386a118910f8631383e09daf05040d343e18c320f826d1c7c30efa1f943b98789011e0cdc24692f88ebb054475641fb85c607ea176c27f05da48221f0ced71e8e0f8432e829f0eba007ca1980b68ed7368c2d043e19e8e37741f086550d623ce43b586a10dd93ce69f48b8326d50f8632a8e0107c13c360e38fa28d0704cc3418f450db52eae1aa8baa985744347ae8257229d05469a8815097bf2f7c1a78c2a97eb1b647b94425884a0e2420f8bf49e0b1b5c3568521065201ea77cc06127e53b9614c845701b20a0276bc6d90f7d3b4e9d88a3a9d574a145154e5d8a7230e2704c38b15112226326888897032e048834df98dee1bd637a89b29be73abc5244ddd94c64fca5c8cceb19d22e445a04db397de4fca657c6e5195d2e468028b909b2b04e416e86b5041e22b483d83df1c1136264d5835d144535e61d581a088b706840d3805708b5230e1ed8ca48a0302447ca88c2899f133c2804d778c164b4a0e0c6530381230e7f288c29aaf00b401785de9a3b1ad467c4d1b85ba0c1a687c2d305352d7e06b937c889b29bc2268a4686a70d4c5af4d099dbe3cec1248f4c9967452c84543e987d2107c7fb4ca5a3623772631c33b006d317632c943498b7540c0304c59a316314e7b487ec986f1b24117940d200930ce16d8d9497df18840304b4389762d0a5edc243210253425ccc5c328163f22296c52d0db6215c5cc84bb1d5e21242e08c54973331745cc8c588a5b316c631852d18a52e860ad8301041e4ee25ccc4bd27692e56a0a8ff0857b091415e83c68c8f0e6c3234a9781d6061a531c62700c122d60d38a63034108ce1198f7c90ff1ebc8ee487b85822a5a063c0c726ba5222437c87b10de22d443f4b939f5e3eac0034b8b85f64eca58ec48900aa02d424180db1f51074e01f81d2880310048f44b1b9ce24082587d43301692a661bb8644952f3f8c09a8572952711142754a91826a3a92531c05908b51cd63288734948712942da4947a48a10e44a3498d8cae25c620184888b4712942d147d98fb22642489c981235523860a2905e8da7244c47086d2922745d47b0843522ed238621d842d1ec522569c688948bb7431421b843122e9031e9b79479249e031a298c971099e15ca22dc1a70172035c1d543d18bb60f4422d4425963610941ca8bef186d0b3e1678530912b3d9c219917a90f3408c99847d994f20744514471d8dca1c723b6cf65086645e23a8c8e1142d1cd63728dd88e6314bc4fc46d39eca10bc8bc4609a656346a22dc45b1b65165e90692df20ae149222fccb30ae5) (ReplayFast.packedGroup 6 0x15344d14ced93b60d5c50d4ceb934e277c1ab8a1e85670acc9094ce3840e4e52311c2dd0da201846be862304dd33660558108968f1b043618b4699af26cc666d41713d52b9e4f3820715cd18ce16e8c2f0c660c141cd8cad86b2481c938834101d20592617c2dd1ba247c409f8139031e0d625dcc791177230bc5104bb98e021e445dc49b593760d5c4da46338c6609be13793df23760d62137c341067e09bc45346f58ee61df437a890e991f26a44cf84ab13412b9e4f3820915cd31ce36886af24c60cf2614c0071ce20a2c81d424b849630a262cc9a107de268a614cf291e4a3c82125c2550496096479a4b09961230a2629c50f1ac530a64ca8207136930761728d34983741249994bfb9142474c0b2487f8a8221fc204c141081213c25fac54d23d52f9e0a38eac97b31a9c3558ab088bf4b6c786845e978b0fb45e245e79042462a175c4bb108e30e417587ff104a179a5e6d24109bd08fe104823e976b510c6474baba22a10cca404b9f83f20a625cccac1197a2dd60b88c4c88bf130c22f4b658c1e0cf2584c20927592c0e2c4914295f7195c0548e3e95df444408d835895a7178457745e984ce17a4a704ac78dca2c0a267c6e7099d11866898ac681ab118406a8be6958f0eb409a8ea6955b02b476b4aa386920f2c6564a9d8daa0d248f882dd0d6a50fc61691110c1e182c714941a95371b5c6e8820f05ba19645488343067e05846914a9985ba00ac06e8f7523c50f7e372865307be387a548d4290cfd0cbe36b82dd0602083c8f88981287e0cbc545d2070685049e7ba860b024d292609c8b64948b16746a8833e9487537c32486790e91264e6d48d3b1b42062c6d2495382be2a4475948d38d4a1a5c37648c7803600bc20c8486912303a4075867a856f0eb415b487fa4d6417a3d4c7a91b4e07c2420c2d527e51ae664e82d59bf23dac03086d905d20a3c0c8926918b64fac7d886b90b720afc36d88570796231c41081d705aa07f496482ff2116069c05c93ef1081075e03085a508521ad41d9846f0cae2ff46ba8e3f05a61dcc065833703ae4f3c25a48418bc2291241ac0b30cbe3efc66d8488903b3b843e147ed8c424e120d9c1b320a606ec85341b3836606dc83a478d8d7e235a3a5c44126c11c7632b91d08e271a648ef46f58b5a2bda35fc0351f9d1846680935d0049163e9a28f09034114de10f8274851f1bdc37a828e89ab19441ebc66f0cfd0f5646983d6851f4fcc37b828f0d7e2802147c28f0a6e197c26a80610db21bdc1ea86fd25ea2cac5aa8d17255219843108d290b822e643f68c99105a1cd4569874b18e50f5614785370cbe135403086b50dee22447df858f07aa14e6201878c87ab197c35a8891083a464c0308fbf10820f5429c92a910b6188495f86db0a4e47dc2da8a430ba6362ca5f8b228b1f2b544a991a08a6f1b6426a86f7051e14dc2c786fd15664bd45cf8b5517fa22cc9d08c7310fe207a2c7c53709aa018437b828f0db21bf464c92f50c422e7c5aa8d290ca2401440f87c50c2114de26a828f1122018435a865717fa35d429b93c908822c2229bc6a50c422c3c02a8057060d135614784d50d6614dc37b86d90b1e197c376841d0e3a1c4c16b86bf1f4e07f4359865f0dda170c29c8e2928ea1e7c40e866104c23f1c1f288348e271acc32f86ed04fa10745fd8aad0e2630a238ec27d0db22a8c5da8bd90e2705c41b88df08b1f1c4c29b86f70b1e2dd485c8bfa8e270a3c29b86f716da195c5da826715f63b448768cb289ab13544aa85370dee3074a6e8b4089ab255429b86f709aa1c7455644d58dee280416b86bf0b8651ac341879f0f36209426a87128e3b537454d458f85ae53749d58aea8a6f1bdc147858f0cbe14dc38e8ad50d6631e44a9c6ed083a4c640b88d208e3b1c7429bc58f12a62a2c37b828f1212246c1eb89930db21bf45698bab274214d425d862116aa4c2c29b4993955a4d9c3418c1c87af197c22e8f9d0d2a1a4c2b8857707ae070c968837692a7163c4f386d917ba24269548673078e555c2dc458f92a624249aa86f7051e3d8437e85d50cde30fc63992ed07ae09842c749099212254c37b85bd0a4e14fc35c86db10ae1cec4e749539212279c38ec6b30e3a0a3a484c90912a61bdc97a952b0d7e1cec42b86db0db23d84310853492a72abc484c9090dee27ac52c841129e218845438f5d1401242637b8aa31212215c4bc86bf1ef924263ce873b2a46242454e478da326253a29cc65f1edd0a3e2f0828f24d114b61f68e5c851f0a3c37b8a48851f4fcc1478c5b0a590a3e37b907d0a5a2bcc0fe828f00c24aa431086610a722d0462c8cea8a730fbc2f58a8718a626ca147caf30a5a499ca8b86f720fa01840fe8953139e14e46768ac72116026c414878d051e099c63045398c4214e24a9c52d00c22bcc93395170dee41f40fe864d0c422a1c8c5881f0f8a14e45a08611a1da1fb229cc3ef15e6420487589cf13662a1c4c9809b045e3f62296c52d1532254c29c852d15e607f430882d70dee3e9c66c495395e6254c3378bb3a552087a4a9c52d153214e42968af303fa184416b8ec50dee335a308c6f7183514e629686f7179514b637b8bf50dee14e4579852d043e2e4427e86591bb21a8c308884d09e114e637b8af303fa2ecc10f85391722279c845882510b62e4457989530cb2)))) (q (q (ReplayFast.packedGroup 6 0x1006a41829685c3007417043e985a60a7a1abc0610c4a0dca1a2c6b517150cbe1d480a50da50bae684910085930b241f04263888e2a4a10ad4e51399084e34e8bd882c318fc33d40e180fe3814917409b8136038404b807b01a6024400d91a5164d03860b08213042a038430e809b042a006c06980dd02c2084c070826305ba0d2436a8a990b9a1ac467382b7285e221c6e891a50bea09a4468835d1255098e070861b02c1038616e809b01c2037c06e80d300560d249478f7506890856197821382c2026c015834906ae018410990a1185a152c87f928684270d5c04d8349005a0bac44e895a8137026c30c816081370584313816106920d5c04d91f104c60b7436b8a631ba2016c1378625042608540648c2d0802238429f87730b3e0fa43c4824f0f850fa63748a9084df46947a19203067d098e1ab834902c2026c6e891f100b6084c265826282c3026c0b08349079616dc4b68c968137026c30c816104de026c30f85b684df0d5ca2e806128b6026c16e83490f661f7204dc35705ba0d2404d8dd123e204e465686d10f221efc2e8409b8136189c301409b86920d5c301870f0efe1ffc875806104de026c2fa86f70dfe0fa204dc60306ae1dfc1a4870f0c661ffc13790eb0f76155c4e6809b148d09be1ab86030efe19e41a4821305ba09bc34c84fe8fff0d241ab86030cf21dfc10987fe900b018464d47ff8cb60b74389826e813728e45328a851322107c04d8ffa8ff3516c64d477f86ae0d246e843e9991a328c6488abd190a4c141f48c888e1f085c6e846338c060d5c1a486328cf31fe41ab46338da20b748f8826f0426374230acb590dee2d5a301c3570f2217460b083490a4616de6c48a7e8a470b74368863323e204f46568dd0885b2e4c2158bae845b2e4c116842d175d132e35886a70d42174426545158b763252265c6d720a21dfc01b446182be0f7c689824088b31b9c7c242b78e1e0ada1efc6d718390d5e3c8832f865e1894660432f8f2205845ff40bb939a291c0a58c9501763e0c4c842b396660d6c5e14215803a00cc0af84cd08c2418a0e0c81d0ef9058630185e102c200b400d83491ba2246c110416186ae180c16e82b30d6a2a8c2f08349065e1b541ef821528ce37448f88139027e185494081610622083c0e084cb278e1ba449d83cb148a0eac68787c10e9a116411e833f099f0b0430b4459875a413c03d87450b2211641ec8c5f254e32ac3ea4161a3e2185409f81391ba21b5416e86b524ce063c888833f02c226d4267931d0759133e36a88d7285e145c2db421587be0cbc1ab86030692133c9ff8dd1042a47c4107851505ba50fc7b480611302344c4a98c2c899f0f7c1ab860305ba17841a493ff16e50f7e19786d50c060acc55185e106920f7c29194671ba247c409c813f185e07f4107812f099e2e145448a49100a295a291c32f0daa180c16e82b315460d24291867923e21f746e8823d1e8621e4a1f83410ffe1b9c09a8f07121d1ffe1a4860305ba1b548f88dd1042a1ffc3ee48798c0619e41a48dd1042a0b7419791f10fba3d0c11d852305662a8c1ab86b5174204f443c8ab7099e524c4568a47142e1f541f58b98942f13a47a288db0fc22ed427d8770915b0ff45918459243119e630182dd0bc20d2433c8b72900b2f3452347ff8d6a35da33cc32f0c060b742f0834923e237443ee8145031d148e19783570c060b741a4833500c251743ee823b10f22a721efc32f0daa180c16e86b50bc20d2437285d515621ab411e823b0a4637448f88139027e30bc4568d95099e194c1ef8a430cf20a44827918f0345148e19786e50692180c35a82dd0daa1754558823b047a148ca3d91f08a471ad437285d50d5a408c0ad8279187d0cbe1ab860306921ffc4da832f28ce37448f8813f025e201454d86d70c060b7415986b5154617841a4818f067e2a2452b852323f238a2291c5e119f235d425b8523148d0cbe1a486030ffe0b742f08a17065e2dca50bc35727fe1ffa4dad3eb00c11ffe15986030d6a2a8c2f083490f221ffca3391f10c6604bc34c88051aea2a245238c8b2a322ed23ffc79106ae1ffc40282b31546180c09782dd0d6a0d244da8dd1041e09bc34c865927de35d46ec8b851512291c2918c8a936b0acc30182dd0bc20d247a68b72900b3ec430147ff8c061fe616e834906051f7636a8aee8f671884a304623a19617aa301c2b30a171e44660435785662a8ca7342eb8c465172159c6d10bc20d245dc896d0dc61534159861f0c650ace17586e729f20acc5dc83490da21b8c2a6879119da15443d983ed0c3e25b44da8d99103e335c1ab843f8df627521abc357144a287450185c10d823cea159c3490da22ee44b686e30a9a187c2a885270616268c4cf89ad07da17049a4881f104e20143e287dd134a12e420f86c7267a10fc28586070c0603fc0dd82b285d70d243688bb90dc615342a8896d0bc2187c31982eb16861fe41a483cb0f671ecc50b47f9a3ce149c1a483ed09b61ffc3fc8825100a0f2c6758ccd16ce277466189e496cf0d5c6938a24968f081c1018b6696870d242f086d1177225b4371854d0c3e18cc17583cb19d918ce16e863323e209bc1078dd085d70d245dc896d0da2187c68b8b430dc6154429383cb19d6267c4d68cd707da17045a384db05d61fe457a88051985345e1a486d10dc6) (q (ReplayFast.packedGroup 6 0xbae1758f9485f70bec7c945db86b62eb22ebc34d06aa2f4a1a7cb49069e2bd22e8c56f28c916162748c428ac330a458d453b803e37121bdc37b086610c478e437b9e3610f4870426da62a41320f1c8ef0a1103066c580910a11009e2ae859880470084019802f006a1b9437380230b0a0dec29d878900ce158403d87e50752484496f859d21be023c3e183b300c21f047a094c703c61afc8fe8283004e0b046c58dc9121e49ec082849724fd009e14187c1128609b42fa86250f061f5406480c1004e30122b0c021006600d4636934e8a771ba42ff437ba9e200842c286e70dca00cc01a853b19fe187c12187890ba2175c6098b01182e306460a86630d82250c981900d0f8647ec3e082490e9a0dec7a98fe90ac2303a2ebc0210b0a00d412187890ba21b942eb8cc5165a332466383950e8a0ea403094dd177d175e2e886e5045e2cbc5998663072a38b433287448ba32fac586822f1895161647c807f01b6484416f453b8dce189465e80c915822dd43729493284a01fc30c92be8a67542404d89f0899f133c5de806125f631f2272c3670035133e65d84e5099d0df61ca837c89cb13943128cb48a63215c0fe88ba89cb13941038b2489cb13946238531111a32da272c4e5164914c665d86f70c3e32e2272c09b069a3032267c6f71971127ea3b843d08623caa24ec9d10e22265a159c6250c4e0acc1f08a388567189c31282b30b0a3132159c49d0bea07f431286270c320acc313862514710ace37b82b319921aec78190690a66313c769449d8c4a189ca7a8bc0843305c499242118432084401b445b813640da187cf9f061e0c5c7eb43fd951a0e5450943e381f601e21b9c2a5049225021a9c7f706e50bb608d83db11ad0ade04d835328390abe0d381a3023a51f20fdc5210a3a13248dc412b82d21524041920b01ae00740b14117849623b206ac8410daa035206eceb909da13cc26388b481ab035409588410bc21b6406e945d2706045c1cd87df08b5045e06a80dd0ba22104a2e94672a0204ac359865921e61bb435086e726de01ec914908f099e0eb206ec12b1082026c2f0811701ba09d402f86bf0c42105a06ec0dd01aa210404d86d906ea326c3598ecb0d461f4455688112415045e06e865901aa1acc47240dd8db204ac420809b0bc2087c13a837501aa1bfc56986211cce206c79384332215035606a84e70d66210404d81430db2178409580dd06ea0bb4498811709d2188492a881a822f05048d2920b01a6045a06ec13b0282050c35982af0cee19d40fd40d5828604ac420809b0bc21b6406a84eb0d46037413a883d043d037627584c509821a8c09d814102861acc1ba8213047608f429d91b301a6037494a82b681ab1884420809b01aa050c36c85e102560abc1ba90f1062a206a176c62121110abe0a1809b176609d206ac6b30ba221040a0813b09ca050c09585e10db219dc33a81fb02860dd433a867709ca04ec0a0809b055e00d42eb80d501ae34f45b288a7269615041f190f108d214c40ce810881ab00bc33a867702821acc8d287d105da1fb42eb802f006a035423483e285db03bc37683b5038616e2157c4e5214204ec0a086b310a2414401b8c0904762dfc8f9911083f7026c13a9001043e1e3435f881916fe029c8ca412b8cae4dec38e82ed1d0617442f0884103f6378415786210256482c1108b82855f3a0c04d846f0bf20ff46a886210c1e482c3e087d10fc2250c0468327065601a424e82af0e8a1dc40dc849f269e4dfa24fc7e100d20c4c068890f0e9e03e424f43fd8bc2185c3108f570cea3ad47e583fd2782499c43e90f10efa4d3c5a38ae083f71acc01a8931047607ec75a84858cea185a0fdd19b0136195c03d812b090a4f6c91c88f903f61f4410f82ff03410bb632b85d10d66178435186ab264e22dc420902304760bb486e861685db195c99388b720461a8c359812b05da07ec943821e8ba32104372883d0daa22222dbcf5b1ebe157c787435786ae33c46834407880e3d22280c9cd04ce284a268c05717ee0882265c1a10169103e246847110c108e611c87d325ae37941018f7e86e710ac3a0435799e218220b4c16702d20074a94432fa2be253483684f720d50bae175832f06ae092468484fb1dfd0d5e79584fb1df90cbe76f825704a24c82175c2eb09f6416c7cd8f0085f737a426842f995fa2bfa0a2c701163d03362188f62803701841b9861f00c2006c352840f07521d1421287e0803701841b986e1019a05146eb82ff2a02006c905802d0486025428085bd0f59051606680dd00c2037c1d3802b02ce00b4121886f00c20dcc370806106e618940308373019a00b4121801b24160be40a2888a85f3037406f83a70056059c00d814910dd033603083730dc2033417c806106e60d5c35a92cb05f60334123826909950bee9ae8d010dbe41ea066c0cd00c20dcc17d90f127d21b84a2242fb80c20dcc3708061065e0334265837306ae051475c85990752029444a41458d6a0bec0a2826925961dd2197c06106e6528c066c357019a01841b992cb0826500c26586e104d1033626580610b6e0cbc04182d327d2482c00e80d7030e03641d383730dc210b406685da8b9b193c4bc432f80c20dcc37084cb06ae018435a8d7508260cba2dbc06106e61b842658357122643c413444ff8cb20fa2265c0612a19) (ReplayFast.packedGroup 6 0x440054393891a44ba112c225217d0de67208e430dd908960558f3700760014898800b080a16c4432871b0e3e1c8c96b87610fee233c84c837922560e4c237847304490e4e20280f101ae173c04f84ad20621234306437981563cdc00291310076101443287230fee1c6c96b85b10016035c23b8863081e173c333410b872640c2055d12d020e3f5c85f80052262002c0698e41015644ac029837908de11cc89783d90ad651e4a5085d10aba42640ca81ab076e05ec0858115195e419428c8c6e876f1d5c3fb8b7086f3123c85f81071fae0014898800b080a035c6c087f30fe24acc95d92d70b9e40c40e78009084213d427d8378839f041c7eb90bf0b9e40c407880d7013e073c0c881950aba0cde2369098815742fc0838fd7080a03c423b80471b021fcc3f892b30f9a4b5ca26889f2842027c83284d3206206447ee4005801644b40558fd707ea12bc895847722421014002913509261fc496b8336800b01a42478477076e44a420280f1000a419c9f185a509ea12b48ce835e876f42fc890808902021c9419b400588ee0f3c2478069080a15741db90990ade44bc6fe84f500090ede0238477217e448420280f1032a24541db873f054e042c08784d3225240c40f1804f029112be91583f4800b42fc247840501e2035c91b93e30b4a157425687f124be4aec96b81cf167a173c002912f206215bc1c992e521323bec0bd43f5815644b400590bf07433f5c79b848f080a03c41fa875f0fe636ac89585b3095a233c2378473073b4264112d4a5225d073e07880d70b9e027c59e8666815744b4005840501e2041c79b8011225601640e781d300ea00f4818844109d2180c0558f3e839f002c89680112256123c20280f10e321c8c3fb84af096611bc0e7420d89ea144c3259064839f16943d5877b00b242fc8908107080a03c4220820d226a0f2c0e7912f10e617d41f08625022e2cc20e7c2a90f5601a422594911c9e08942fc81cf18fe3212106c40501b60e74897923709ea5122050c387077204041e4891c8023041c79b912d080a03c402080750e321c8c97787f70f560d7c27a90bf2242123c034840501e239047219469096644bc2d282cd2132022c0d5810100e638d489491350742447a005c00b226616b485f400ba26644b40058fd7217e004404480690922101407880db0362028403692b726821fbc1fa92cd095a3cdc237847308ee44bc895912100a611141ce40a18022124420291210546447c38e87f30fe24acc95d92d7014244bc1e98473289216042298503213215740df9064814318fc05090e703d6083231fc46f08ee3c4c1ec912a802344d400891208c37157495c43f5880a186a008c08900d2101415488c9217d002e89680692266101489090bf001644bc0478011226a0aa44644011a25e0f4c85f9121020e3cdc0349133080a1984008863f225500462488041081e11c449f87f30fe2004412b87cd25760a8c1fa8cb3166d18fe897808f217e448403484050c7e19dc88f463f80b2041c31f81d305223f6a0e9cf37022e074c873400b801618fe39187f70c7d002e248840501e2002c259463f880a1244388400ba17e041c79b840501e21ce489080db05520a8c89a911f0c7e002c23380350419002e89082a3223e0aa489a81071e6e02ac23e88592256045c0054741832a426239cc0630fe61fbc977806d000601d238ec4050e2303c4259470f886244b2333d0310c1b0e4c89744878332365c10e440588525214896842b27d244aa1d0c63f17f2536430692be873b0f647898467082e447c31785f5237e439a0f3c053066e11bc239912f07b2079c20a84e920610cde050870d21cd079e19b81e70bea439a1c9c191032a426408e894886f3229c8324337882e1e5c23785cf20610cce52781d11305072e3f789288353123c07f84ad0fe64acc9778332834b0b64104908b04ce3e9c40f83490f5e53541e14177834a09840bb40d1863220bc7e540cb84de1f4204ac65d019602542fa82910911025606586d304fa0f0435286a10d321a8c32e85f7080a50aca49829f0dca35443c48067012a1b9c23780d1015601ec3f287c3091a041415290ed1286362c3f0890f07a616040db93648197129c32e85f5091202ac3508df5066e1b4c32e86a11bea06a40558283039617d42418393073a4ab48d287c329261f043a280cb0fc21e241bc848f27850e763338f431285072e2fa8483039638a219bd1a504230cdc3b941cb8dce1b9416093f4835319742fa86e70dca03ac0d480331d6a120a0d4c65d0bea121c3508df50da608440d483c7074a189c01141a98bea03ac06b80e9090e09f41e0870f074206a46e4952929261f043e18745121e1dcc1dc839c835309f41e085f5074206a406b81cb07520c2c8d2827d07821f84a4987c10f86243c3b8849101960a8c93043a181d6035c37386990d46166482b81c709ea14841d08de30fc21f543a294c50ee6123c807835e8e1f035c074846f0b4a16f42dc8de3038e04d43f087c30e8a53149a787730196123c08087388da718947e246bb9e9e47ea33dc14321e519e640091e48cef0a8c46446759b3e1bb2332c09b13fd193e54792c9103118ce07d8c928bef1ac42fb86e90d59188e8148841192918765d4884117e503363b6843d0199186e9778b208c133f0c51746038bea104a2ffc1330c45))) (q (ReplayFast.packedGroup 6 0x44aa04ed0bf013a44ac0858121032a01843a8897e832b0484051814a8243000494e8f37024202748958191032a217c7eb41958002390c0ce8129876a32fa090c1210146156a090d13101460eec804913101461eb204ec121014602743d69130824302740518552813b02740ac8f37013a44b421990bf015644cc2d68a32813b13d4896913102423cdc04e846f217e123c21a8d810fe64acc97784210012219204ed12d086a028c00090f907b244bc04e94491fae1f5c723819d0ec242fc0c8909903562aaa090c05d000201fa051c0a3226204840948a330146038c8984129800210dc21e912b1e6e017403f41218242028c898912d217e16c40698a5c824310a4051913109a6000427a912d118a381479b88bf101214f4071c5b1217d034e27b84fb22664b9483240a389a60004274912b0146034c23780e3023f2fc479b40e38216047a051c12108de028c2a180e2824313a4895810b09a6000494e8f37023f0104a74871b0f96227c896410b885644b2071c4e9225611dc7eb88f91e6e0f2c21c8c6881a7153c07184e92256000423b8fd700aa115c85f8191033a426406991a51e6d034e0d5810329d21c7c3b085b303a9028e89684e9225610ac0008e43145a156423b8fd700aa53e405c40a1947e296a04ec43518ca2c82036c14b028e0484275404582361612012c0f92652027a008c0012349002e23b873e800b44c4001c447010600060008fd7020e3cdc8908003226642fc202800b223e0014148811707c60d8c391400b80c6023433b4005800a03640fb82788003000c89990bf0b5a124420280f10112004425687f10fde1fd496b876100163e2404f800100da448416180a28017009481890bf0016035c0c88195066d004623b8011225500960019133217e16b4248840501e2010c0cc800f225600449e2809e8023002c06d846f08e64ae4897400b8006001435585730016064400280d71c0d002e00590be801f11dc9e288628017000c89981b10b5a03c40ea8003226610141b187648007001420280f1000642fc035800f2256027479b94e900821c6438f807d0ec2002c84c8011008a509a008c0251fae003c008912a8017003c895809d1e6e53a438c87c70016001406b812903121ddc0e74025801e44ac04e8f3729d21c643e3800b217e001406b8195004a42648978129031215743f5409d801642fc00280d7020e3f5c069800f2256041c7eb800b000a000c85f806b10c61c9403e809d17ca2ad49f19065124e426204ec1071fae003c89588630e561d848908005000642fc03580f118e244a2005c00b013a041c0d1409d801642640c8800f2256001400190bf00d610140788f3729d2010438c871f284e01f43b0804583aa44842d283b916be44a42ae8be502f60454832400b8322003c895800b1e6e217c0088fd680170644007912b217e1014078810722423f5c23b886300161cb4397927d0fee124c89a81e322520ee411a400f800a000c85f806b080a03c40078f37020e44847eb8089008a44c4221912d00d2123c085811f02b240c40cf80430016027439280a10e2a44a415485092269056622190f0823f42fc0078f37020e3f5c02291310216110c8908003000a101407880d701b2047c5f28ab520ca426461d81e6823f448485f912907921d9a085c00501ae042a022c00f1e6e041c7eb8005217e035c022810b8322034e0ca8e07213101160078f37020e3f5c0028003217e01ac55587650fee034c02283d9225a44bc2398d8081a742fc002800300d616c40078f37020e3f5c890820d127101ae0d781ad22522f948324045820e3f5c002869f0d56034c7208e43008a010c8739031023e01aa012c1990215003e85f822520ca06b40388063000a03c4896848f07420164890815925de38d488f81f7001e023c045912f213204a4012400f800a01c485f912d07424484031822520ca06b424780f100b205649778e35223e07dc00186ab01ae0a1c8948073226a2fe499f81291ade003a0acc071000a1014078807503a600f40f685f502b10a1e85f912d2242123c1129065035a018c00183b902021d6c0ec85a5246d08960018005024a31ba106c00501b20a0c145828721ce447c0f68278839f15740e7400b800a1a7c35580d91c820a0c143820c800713d4001912b00163cdca7487190f560d7c89641cf8fd644ba005d12d000644ac0838fd7008e11dc27a835f0fa64aec96b81ce8007002c001420d92be447a001c003226248ac79b80ab217d000e0018527000a1a7c3558521000a1a7c3558331024a36e2001c003217d056611182fd2061000e89481591e6e0f240018173a45644c2001d12107720a9c0d780031fae16c40448881165105660d780031fae022427a840501e2018c01d80ab226216c400a88650e321c7c93987150ec20e3c46788f102b242640c88e0f20c9000e20280f1020e3cdc89090bf077206bc0559131002a000c0e540ab841a44b200ac5b108a22192002c0050017123c8964005800a44c40558f37217e16c46dd801509ea089489590bf01563cdc00580d31c82390c01e803f2062439c896864b20ca146428b82ec802b44b42478005226202ac79b90bf2242002c202801510ca000c0e581732251072e0318101039500560029131217e16c4890800b01e21c7c3b08173002a44a20b9c0db0b7a05ca112c2251fae) (q (ReplayFast.packedGroup 6 0x2c001912f225a125400490310b4a040c2388011095a3cdc3f892d70b9e010e47c8fd68027000c89792bb004e1faa007d12d000644bc004800f2061002e220800a801f13d42899449009e4192005d12b000644bc896810308e2111c79b94e906a61c8a001c009206242fc001800b1fad000e08f90bf002644ac081800f0942000a007d0bf002644ac00780092062013402184f50a2644b4832848f085635fc027d1b70439010e896804d001239040218f371c222dec0d094090ade4e5a021c48f002644ac1e78069008601342bd90bf020600248188049089653a470b87190f5601f41af86c7009e169416690990116043c0d581930e7a05ec3998703230612f416c85c923b1013e009912b29d21c7c3b0848f00d2013485f8103012e00248188001013a03bc150804f02de4262027c08b0356064c319404da17e040c009912b000744cc0d885ad000607540c88e111e6e10e403c88528007004c895875f25de53a479b8003001d010e009810b2255004e00490310026010c7eb4013801e110402c800108fa2cd41ec8e43082a2334439400f809e3f5c009804d01ea44cc89880092062000489684f7001e02dc237847d22560d7c3e49420801f03d48999131225a13dc00980092062027c84c810f009e3f5c0c880ab2256038c387800e802703d4009913281eb03d40278fd7023f11fc1bc40f5801240c407a912b0942027c84c804f1fae44c408f8021009a119479b855d08762ddc85f411f81ea44ac0278fd7000202dc0c890bf001240c4898809f2132043c0d5858281eb013c7eb80011c822cd4a049478813f027c899856f038603d40c8924a81eb44c40278fd7013e44cc250856f257a44ac004903109b2012407a9065217e16c468a40f5813e44cc2b781be81e71f343f98d80813f44c42d3809f217e06c408181d50eca1fdc3878852813f013c7eb80132262169c24881911c2211bc23e912b086e027c25687f325662c5c896409f820642fa027c0092062010e00590be804b0024818800b8332002a009d131001240c479b803d2569002e07c80092062010c0279131004a44ac21b84d910c6002c3948013026d00960279131001240c4021912d0862123c0128473225e0f6485f848f001240c40218431004a11cc897846f01f216c45b887f50ec2075446781b1213217448994085891e0212027d12d001240c4021848f009e44ac042c47708560092027c04f0002110c042404f81f2002481880431e6e217c89594851642013c38c872308de11cc03e87f7225e027c896848f096616940799133059a528484c855d15ba42fa079c853217d038e07180091d3a0024079805908fa0f64313841a81c7000423e8e4708823b1c30885430191027e220809f01ca3cda04fc0f901c644b424780092062010c1ec84f500ea1c6439187ab0fee108400980f520ca144c89990bf001240c40cc85ad013d03d645f91b5091e2294377909922661d1c2e840f39d3a3b1a072c0010109038e896843102e65212069c10d0a060c6c37740ab962e4e4c643409d801240c40e381c320ca42fc84c81930e150046a748c31081d003e22284ce8013003c2de8008801f00040048bf11e6e1694721912d013a521424780ff002244ac274800f08de06a425685f90fe64bbc59094b51fae439c24085f5197e18b2007c011225603fc00780090b4a000472390f91fae0f64590912f0e4611cc0ab409da25a00045f88f37091e0484008c00f001216940e794e918622182007c0090b4a06440078fd700aa067485f909903560274895810303aa1d7c97794e900223cda04ec0090156027479b40ab801e3f5c85f819d213206ac00485a50322040c0ea875f25de00047208e43109652d414a90e6814711bc23e83930959003e00481910b4a003c89580a31e6e42fca42809f81e62c8404f871f22661d8407240a38012003c895809d82b216f2007c00f01ea42fa007c19100121694000809d253a44b4214848f001d02760c8885f1e6d013e59080f31b7d0026055913101c6013c895809d088a42fc0519133009e44ac02e80ab226202742148f3701a6002408f8fd68013040c000809126be115c237847d225e023c24684ad0fe61fc497792bb10ca52d400490e708aa0a447db91211b16072c89440d39e6e42fc0519133009e44ac04e84290322027c0698fd6813f040c01d8b210e361c7c96b8761013e48cc467846f0739034e0c88f37015644c40ce909903562aac3b0912d117e13d406940a3815644c400080a30322065483288371e6e42fc0e984f72259074e2d48761117e44b20cac0ab226213e40a985a70af60652051c0ab2262169c2bd804f2256017405191a320ca13e40cac51d14b9047e0518c830e82262203cc1b102061fcc3fa873925de1d8403c81d9058a4482027d0bf07ca02ac04e8001009e419441b8448809f047c79b804f0021047e05591310b62040c04e842929d21c7c39187610fee1c2c0c881cf096901ce0008073054e44d46c5912881570004055811e8253394c1af40ab832a42fc0558128839f0004237847708ae3f5a094d12b29d21c8c3fb8103013a10a400081291fae115c2d9846f096904a6a7487230fee040c2148dab225902ae0ca912b29d21c7c3b090bf0206028c0008e430322217c7eb819d213206ac0ea85ad226602ac0948554832b110404e41218882) (ReplayFast.packedGroup 6 0x99ea1d827913560a544d0826713461f8c2e082a884cf50ec14a828704f226ac14689ad04ce17040bd883d0c56003c10f8e03133d0aa630f89ac852b54144d992a313620a54143807504f226ac4cd82d9056a265400782a905de1e7c412861f231626b215ac6af133625cc22c8ecb134e18ac13e8171041a1d32154c28700ea09e44d58209254626c437c89a913360a544b9834912da18ac4d2823f133e26bc9ca873513450a5614a946328750a5613c89ab052a266c1438995135e069403a429584f20a1c059864e81970b7404d80e706ca0cd4065945a851b187ca1d4287850e0184a8242878c5650ea13cc10b0c4a0f12133c54d0a9e323a0bdc6e50dce26bc2cd817a84b70d9c29142598dce1aea12ad081080108a634d822881bf037c15c4253813618ea127c02d067508d6222942a84531a4c624408580be3cca023c0470109089601f8d2b06e508762088a4e841b091c27f41b5a1022844a3a40f7898221fa024c2090b860b64133930f1bfe1de43cf879b00921bcc41887af12660a3431b86391aa603dc0cb8475056a12640da92c483ef0b64104930f0f3e1e6c41887af25421bc4a0241ed86ca0f2a0f3cc77282604bc0b68c9e83c723e49f4848883bb081c2f5893505e50766a0187e083ab0fac1038ef11671074e1b386d105ba026c35a93e90fa2184c91f8304839f081c2f341cb8dc21f420dfc621150901e62a780790a96539a0d8ce9507c1027e04d82d5056d02768fa82d480f31bf42a593d880eb27ac03a8079013a278a03cc95513d218ac4eb895513d21abc2f0809e80eb01d44ed89eb13b2255c04e89e3039627940df89dd00f237ec7b88dce813b042c03e407593d602744ec81cf00e902764f5926d0c56275c04e86b3021625544f4809f8c3e279404f899680eb275c4f5846f00ea278408589e3039625544f289e90d8217046e7883f103e27740d887c5083e2fd430389d1045e265a04fc38b013d073e315926c8397255430f89e8837f01f44f1895513d218ac4eb8dcf103e1f143578547132e1bec4ea91eb13a24ea41c589e6836310fc4f541aba8da0f1a0d4c6550839042e3588655083a042a0cac6250f7d042e08585b88303286c37d8a5882f726cc4d089a70ac626ba0bbc44d151105ce4bf8a2f0d06275a0b7c05b296105662d1867e821718640858f470caa0f1c089c0030cfd042e7a3865502164e5c30c942c821718943df85b91e8e195435881130c32107437687130d461a8435280950bee0c4c08541139e8e195435886ed012a044a0abca47291a264209bd2751ea9048e5c48663170d048620584030c59047e36b8102823b1ac43ca41138cae17d430c93c900ae2c3a088cb6115da2b6c1048b06821f3b8c5ac8ba304022f82007cb09001d042e32b94331881040e1ba833e81eb1b0c25c88f681e751c40c040e58df22802071cc9525f9010e04d804281a34b2c9bc8412815723e415740a380aa04740ce8146813f027c37389eb0dee4b2c4f4409f8cae19fc21485f9257e020c4ef89e713c627ac33186570c6a20b430286f7045227a44f1809f2596274c068949302e225da04fc21f1612045c370849e813b01d44f0407d8df2278203cc62b13ad01d637c89ea80e71894814406b89763bba027c0b302ee3ba2026c3a9009a32044ce404d809a0ea4027806b06920ea4026931f061a2414605890317d20ba40398397073201d4893810506c2123c89f4075920a240c174824f21a2040c1b0848f22b501ce89c824f22a901ae1d48c80809f029489c82531ec901361d48349056e01343b1804d009e520c039911328ea01aa039c04f05f101ae56c8adb06962b7a026c2b706920132027c2b70692013c12d8259009a4412027c349009e3e641218245003e0364315807e809f0d247a882551e5e01367cc9080808740dc24e40258ed24612004c5c70cc60022008caf504062da2007c9c713c608044d5400b95d22d6c589821521562be2004c26705b60df2002cc092561000600090be800712949c040018002002c0d88025020616b47eb8011225600142378e4703220754001875e800b010c001c00f004a3f5c896800311f25212001c003225e0f4c97792b302060024818892d000a2c2c79b4043801616b40818003225e1fcc8d34011801e00947eb800b0b5a000c89780110099003e8968429004a3f5c00585ad020606c4001912f00020f4c021912b088244c427b892d0fae4acc3b087f3001e2aaa021c003225e0f4c00585ad0206125c2388011095a3cdc3f98005256624b2002c00b09ee0012005c003225e1234005400f8322028c723400b801644c400490310b62003c79b803d1b75003e0059131000644bc0049031225a003c895847101e6010a007c445001d010e2389420801f0094021400b8016003c01280432909004e41d81010f1d003e00490312266013c79b803d01f601d438c92ef225a00947eb800f20ca06b4039400fa266004c0128fd700b20244005800f099e44b4001912f092a0f4c0049031009e3cdc01e80fb00ea1c643d584230d8e4bbc0348527011e00047208e4300e606ac03581af213244a409191af1b160ce489a83db0bf600dc0ee87030222044c40384be80e70244001912f092a01a4047871500e64482027c01300160392026c8f91e6d004e001912f001e44ac02680130fe2040ca34404da256))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae405084ed098e06341e584f308160dac3518f85043e0f9400391eb0c5605ec1a48735197e12040fa81cf16c240b484b8fd3032e25e20fac21f04f2095410c800f0c8640b484b8fd3032e262a050c0a109da13cc0d384812331028600380a128c618ac0bd81f5045a09e412ac52f14e6537453b422d8c56071446d92ca83eb04bc0509463079618ac0bd800706d60d248f581cf03362d8417b879f104a27ec84589fc839f1cc413c419ba65e1a8c46d90e921e104963158412819b48b41e340b7916218a41a540a191621a8ca674073a28a1a1c26f400782f6187c003406f8636087a011c1f100aa1ea2003c62b00460f2c1b591eb019a001c097806f00e6091c05b80a10bea017c39b40b780e604bc1e5836b00ae02dc2fa86bf212102de1e5836b00e6091c037812f23d6028675085950c1253bc117819a80e704bc9db807300de0f2c050836b23d6165430494ef02a61b3c1e582d306d60d24357822f0f120f1c1c3923100ea0c7426681250f4e1ab40e790290bda066a039c3cb06d61b3c05b859523d601d46a486c905ae08bc1a483c7070e0c7c3d381cf00e5028654783cb06d60d240fa8219066204bc1169523014201d2116c4cd09d907d636783cb06d60d2405b952300ea0864050d4410f3e209405040b789821482050c595200a01ca037c6cf07960dac1a491eb28de28441219081048a007c018803503ea036407480ed00de058c12a8521253e132479685952a460c844c7807521ea0862003c0cd0d9e008c1e5836b069247ac0038a1104864204122801f006214ec06c80e902c6148428e84b7099215ec03782550ac201d410c897522ba270a037c0b5094e02da003c0cd0d9e008c1e5836b23d61abc00380a1045a1dbc03782951b721484092830c852b47ac1e5836b0d9e02843b786af0d56130413691eb07960dac36780a1052901be8f583cb0d9e0dac050822d00dd0b0e2f982c2866348c41e3430d9b7217bc8544295983609e2136c5f5247d08b69f488f90106482c06b801d1b7213245548279045a173210dc21b12f1001e066802304da001a145c43d04f109b61e593e90d9e0dac8f580a11dce40e481a81d9886a09e2003c007033609e2050c2cd0295001e47c90f1048e40bc00380a10516407a066c3cb06920dac03a91eb13ea033453086c9045e0a548f589f5061a299a066ca6123d60f2c4fa822f004626141b58075099e04bc0998a4b03b247ac4fa84cf04da210c53380cd061b0e5410c41d9a7d223e404184ef01ae3e4421641c5a7d243c4279402387960dac8f580230c3e07145e88c1f03b2333c31584cf0c4a0c320ecc62b03b10c360ea8d02838b18ac0ec81c5078d0b9e1348278838b187c0e286cf0a42517c264862b079618941b5883f21be4e7a0eec3310d160772008c2e700222f3a173c207061903761c282968143001c81a8e372065008e315835303b2008c2fc80dd0d9e18948f581c50a4212dc35180a1146a16f49858c10838b1abc1c586250d9e47ac0e28163099a049452991d306c21ab206ec6cf23d64dc2011c1d907960dac8f586af099e008c06e8021241609a436f82e681bb0764267802301434daca0194f904d2104c98380dc804747ac37286e7004611aca0180a10fc9076635786572596518c20e919906960d84267843103b10d861e591eb0d32174c03d858f0a410d4e1e5836b00e90d2ea0188da867742a42d54339845e0d340004337a21e09347af433388ce5222198c3ef2746137a18dc2d300a22062189c10b0c590c361008b9685fb144437b8f8b274d0bce9898a0a80df01bc1ff825704a2407a176c70d21e23a6a166c4c10f0107464ba89bb03a22712162c33314350b0e32c821e8573026c1d442b7aa0219ea15ac0ff24b50aa604d85db18410a5616b87a484330a5410c8a030df6285210cc17b0c560aa4506861f141e285437c8a0b04f2018403a8219040e281c8c59395105228243d1896d16720da44f6421984322834154c2a90c4a284a154c6fd0216282a10cc219052b284c37b8a14843301d450a86f90df6282c5018bf50c3e27b4507817b0b822ce4103894a80db01b4279404384f2010c174861f139205ec5848219052a4fb44e0429585d2178410f841f0b7a1b84885421981360d344db404385d208641a483cb00850866a5186af0bc20ba410c8ecb052a02cc9b08641034d0a562f08279147a104ca0187d4843305ec13c82070bc20aa410c8413147a0ba40a58295208a409c3708247209610f4776429585520ba474b86fb1e5908660bd8207052a0b647d382b51306295450d83d514b2086452642b5840e0fb43214295940e25ec1f6829485530ba40a58659041a05ec1038acf197e1f443b78369131e53747d382d913d90a56099828d840e0bdc19686790f4109e613c8a370c9a1b94a788cbf147109e651d950b140a09e451a817b00c201d41038533184509e63128cfe84cf09440bdd43b0552099c293828d0dc60d2414a8279135605ec62c89a313420a1c03a85c10eaa207c413882910021e8c44184d7224a26648f59504851b0a5413c89ab02f631644d1828700ea1adc36686cf0da226b44d289990b8212e42f1417ba87618ac13c89ab0c3e26b42e082951342267c6e7881f0f8a0a344d2817b197e19344d78d5f13650a3613c8295107d099ea1d8267134a26cc37c93ed1351) (ReplayFast.packedGroup 6 0x374408a80fb1b2601b208ac6d70dd21b9c658829926de09cc03d81350652149207dcb910336049436b84c10d66230432c816881ef01549e686b31722045436b8055024a130407d819b1182355ca2d866b01ee04860fc9474822b516c02a854117221b5c04d84c10dd213b42758cf3032e04ec86d8521106e051a07dc0550a8236140928b9101361304359890b102e057c07d86a10dce13b49cb8f0500f6028c901883681f701542a084c11216057c09286b301f633cca1c40fba8b6066ca1b405580aa05f407d86e9053e0c2c04d811511f253243e841158dd20a0c1d98299053e4cd447c87890efa1f0c1b982a525e6041492640fb8cb203ec14c4113920e326a07dc29d019a0494460860b09821acc4988b91022644dc02a890702fa2e4414f88f900b202b40588af30b3a03ec13c41138dae057c2ce8346819b066c0be862c80ab19646ec8055285604846278b91061613d43be87d50ee2012c03280cd079a0a7c98083c10e9a4aac08a87430e0e077c0f08789266a1f02066c6e7098206ac06691ad022601ea0d5c09b0fa21b5c29286e70d421b5c8d6807b064e419c30b41218dae1304274852080db130435988c1287221440364055853a066c0be812517221b5c04d84c10d66057c02a84e900ba50ac0a383db2872048420b41478dce028c1ec945681471f44918807a80ab057c02a84c109d6144ca15814724620cac15b8283053e028c6ec83c10fc2243c3c492ad0e8a1f0c3b9821109360ac408292f3044d06965d584392901051e04d928a80ab051c02a829e828f313c0af829d033605f4092942b028e01846e8862d065644dc3b987890efa167c12487c2833709c404d86a11bd6404463d8619033614fc80886a11bd604945c884f5035601ec19383290616482c3f281a50ee21e240478a9f0f861d341088105054a04549748e2909164e020d5c19b012a1b9c32e8b9111d24dbc10b870d269e0aca0d2c09b0fa201ec19387890fca1f0c15283290ee2023c373830b0ede0434108810525d238a424b886b121d066e80886a11bd60254373812517221304275936f033501fe782807e833701ec04d84c10d66066c03fc7d1240601fa0cdc6a11e0905f69db8543098233cc9b98125172205f40cb94f90d421b9c55c819b0166336a0cdc4c10d664dbc782419780da051a0bec543233d05a62ef8ca5173d050696e8222824b1a9441e411d889209e207dc947078e1f62079c6451a82192206ec31504f1033636b9252816f0bbc4f040058c160012050c4411a6d01b60af86d728be11040af80330dae01b43cb945e80db007490584cd02be0b9401986d701361ac40368d1307be1f4408e816a80db057c36b806d1e46517a036c15f0dae517c1b3810b253101269878a0a808f50bc75240199b5a36bc37640158c3e18ac8f5800709ea0f2c00c816905a601c400a85bd02f60dac1a493e921e2091c3d68a8f0c4a003c0cb911b222e3f4c0c880468033189400a8049024a02da00ac61f0d5e0e2c00c801500da13ac27981412142417c8f582bd259e1a8c6ec80cd052603741e3406d802a47ac00384f501e6527c03685f101423762036c62b23d601b40248d01039d01b6a4f8019002a47ac00384f501e60bac0bd4019803201b42fa84ea80db006435185f31bb100661e5836b043e006427586a3107900661e5836b20021afc10f801523d6001c27a80f30d5e017c11181ef0dbe527c050801917ee069a00ac3cb06d6005407d8051293e01b207dc01507960dac02480b700be17d435f862b082d02de31582e6802b0f2c1b5817d0d0a16f40bd800709ea47ac1d980b7271a13cca38819b002a18940d24015a0c2447488c90bb1e6203ec0d68041087600520d2c075040e4ef20cdc62b21e102dea4f83cb06d605f4342819b034a1b7c30f91eb0796001c27a80b70b7a01240bd836b0d5e514c1228843252e036407482fb2496391c9c68219065e086c76a825711b906960cd949f02f60bac003419b800e13d48f581aa82fb001c27a85bd02fa130c2cc417d87960dac0be804909d6066c7da943c8337001c27a85bd0b3105f60be8cf3212613b20cbcfff29de1654814822f04bd01261e5836b00ea16f40244167834a0862050c8db0ee213ec3f040498c56059c0248197014205ec00384f507960dac8f587ad0336187c0fa902d0b2a380c30441f58402548c820825704923bcca00903883370f2c1b58d3882cf116432f8049032e02840bd800709ea0f2c1b591eb1f0a166404a816703361dbc3be82072051066e32f82d3046a12220b3c4f52152059c05b82d3293e122205bc90f11b613e43b84049832e465c05080b723d60f2c00384f501e6518c0cb817b06d60d240cd800f04320b64987879b0f5e239c0fa84b90092271c7d389ca809308649de930f0f361ebc47387a305b219a4116804903ee22aa116c61f150507d652889bf14aa223c024419b843e066c7ff419781420f2c1b5814b016e065c11681f50692001c0bd812f03361df4965422d8d5e46440598cdb26c107d60a582d3055d066e100820715ca2d8c8c38b8e816f001c27a80b70c521eb20cbc14b244e392c36990a881430f2c1b580a1032e14ec0cd8b5100b636720cdc3cb0142065ca59862b02f6001c1b591eb0d5e09e40fa8207001e27eca048255033507d613c81c5093d073e30f8242832f)) (q (ReplayFast.packedGroup 6 0x5c45468a651e0e475c40a87b925ce07b44ff408f951a042c4de408d80f207c2045c061050e273452382031f622a24a73808914ae3f04413880127d6299415f90c681132a34a7386fb18b628a2043c0870dfe023c043808b011a022404d86f71202238c37e895d021602e41038dff123102260908087017e0222047c089011e298c05c408f8112021c37b808705aa516c0fe808f1f6225aa05cc0b9010d02fe16a80b98dee259a047d08b1d923992044c0870dee2492043c087017e02e404780bf010e232c04488eb0216187c49088a301be4ebc8024089811e022408994f8811f021c0474089810e0224047c9230df625ba044c0870112023a05fc6fb115d02e684f891e811f427c047409f839215d2047c91f0df62572044c09f159e53e40478089011a1b9c1e080b91b0e03ec6c840b98782466c37380b301721674140807b01da11a205cc3c12442023c0468dcb1cd61c9c6e98e6e813f023c046809f07824c247358dd30b71027e043862b013e03bc65f85bd0a8e139418485f3259237ba04fd3e5013e03bc0a180d0813f4f94a01809f033a02e408a80d5017d045647186fb1195035644282c710e902fe0448feb1db210bc7f640b9923a1bec497409f83464b2c07793e5280604fc04580b90b7a151c272810b0c3e05ec12d8bdb04164fdc1c482532145021e04f8087002a15442a68061017e02ac06a808f011a2b3c07786e707821f043f280fb9fde096205fc09f010e00542a8806101f601d400a855100c2149c05f411384fa0f0205fc6af017e107443687fd112d03ee04f8087002a153444940d581aa03be05f8cbe81ab02341e093090f81021e04f80fb010e25a473288390f72035206fc089011a30da043c64d01be23d47308089011a1ad437586b30d6223fc49e8963010e1e2c49940df9722194c49e80870f6e035648b808b011a239c1c0838311fe0e1c16d890d06ca0f0a043c087117a022c04780890eb2204c73a8e5b11fe51644a84087822604944b494090d26045447f83c7070e021c1e583490ce2245c06a81e7025e037c84780ee824b045447f812112c6399441c87b911ce245a090c10b013d045608983c7013e023c04486b518b620d4a04893d126e25a409087e708f20fbc2dc8963039209c411891fb0781044e04f811312d223d446f811511fe1ad462d893d0242207c0c8810b12c616e41018fc103ae24da090c08b011e202c4158e5b1cca25440d48962822b027c07d8089011a23ea089c8df11ea3d1c4b1820307960d24045808d1f6223fc6ff891681f7042c4b140d59d1e239a04fc89b0df222ba023c047150a027c0309248813f540c0239265150900ae015803317420e6a023c5230136467c368862b05da1f446e891f100b6011c35394f91a39011e16e86b5008e314c545409d81f61b6456886d9013e027437b81130dfa0354694409d82261b6408a809d1935045655782091d8a1bf416c8a0a82271ae464e81ed0dee1ae404d86d9155e082439d86fd10ae282c07b82d90a6a3b143108d2881f7064414786d9193607b437e86f716aa064414780fb1a5a22cc41487a301362784a208a0a81f71bf437b8b5504061b6464d8191051e026c50580fb1a52401441487a3261e07b44f040fb8dfa1b6464d8a0b0dee2d541018191051e026c14185e1187e1884130806113c2087c3218dff15e60f940b891c9274103de04d86db281e1a044a540ad85e62782049d25504f101b603681a1107a015426080930a7e13a437386990dca165c03d93610ad9024e37386990dca174c03d920d25be147c2de905680db01b409d80930cb2067402a829b23521acca048dd904b201ea036c0f700da00cc049c4fd215901b603684c109e24edc04980ad0192105a056c4c1015a4b74547409389823a0c059865f012601547e580cd1cae00dc0c2932f0dca3fbc03d40f7a76e044a066d347053d01b6036883c80ff00d432985dd00fd028e329822303de01fe13b80f280db150402a869909820b34276405589822e44092805500da36142a0807f07f2028c373846b00f61b5c290805f0dae026c0af8147065209ba051c0550d662e44092819b00da01fc36b84c10c42230a03fc5410dae13046278ecf0a3646e45f6844880db033402a84c125ba01b499786b300da049426091cf03362afc0be880509821acc036819b0dae2bc402a406d80aa066c5c886d70136130435082470fa201b424280fb298213c2036c09b00aa13040cd82470fa201b4a608327297e13c2036c09b00aa13045c88125033601b401982470fa200d437386a10dd21b5c30b900d1c760a6c48384f110e621ac051925280db130496e86a101361acc07b80fb16fe3aec036853f00fd03ee37386a10dae026c06d826b0fa21214193832b273503de35086d70136130462784f100da036c94e87d129821212036c6e70dae026c5bf8ebb20ae3acc9298247014501560cd812517221b5c26086b301f601540488d5726461ab202ac0fb00aa01b446283f9098210249e6813b271e03dc0be86d701361acc01b8115240a07cc1ba86e924461f4208ac4c100aa1504803805500da4e3c07b817d024a1b5c93b8b9100aa361403688c528f2130420483f9279a04ec01b80f70a821b5c04d86b30242051c03d8d3d106d03ee310805480db01549e680f70a8236140928b91098213ac67983f9032e) (q (ReplayFast.packedGroup 6 0x243a002c5f5001a017c17f93e9298a0b7435a80e301aa0a0c107809901ca41dc43983d926ba04b4563846f10d203b4a71823d000a1dbc5bf87450e9e4cd424584a3154a36f407c80ce81db197c2ce829a81ab017c17f82dd00c21ad40c7822124ce0d1c2ec861723aa2c9c8cd8d3d01a9039600685f501c60bfc9f482dd00c21ad410780e526ba41ec03d9291248e34f40d090ce81cb0b7404c8061154e0394193932f0d42159430b40e580f64cba071c05f00c200b404b8f751a9a088403d8fbe801b0b7403080e30daa44441a08f75060208ec36a809b27d21f4416e86b5001a09b416e92250055038e16e80e306821b44132830081c7026c9f487d100c23dd407180df81be18b2071c22905ba1ad4368834307b64f7c9039363003e0c148cf84e925a5037e6ee800881ab093c26540cb81b6480c16f40c587de081c0ee804d81be0134030862b018a0d54004404d818a0d5400480df018a0d440658a230692187c5128a2b0c5609e4117944701362f6c3c480d5009a1b8c2a38c3c81ab28946e08b5d1f2e26ea026c0c506a20d2430f8a25045e18ac06f944701362f6c3c482790196288c34f86cf0dba0c0c6e0804d16ba14ac41e89ba81a30fac5e240cb818a0d543128008818b031433280cb0136042c97a40cb818a19941ae809b13de026c062866505aa27ea062c62b01be03140308252818f0d6c06540c581c603442d280c5018e01d2062c0e301aa026c06286f71761038e21480d500c2026c70940dfa582032c03a40d181a2035604d8a0081a31be406840c586b60312068c09b13f1032e06280c7069a026c07240c788b60d3404d89f9002a0d3404d834912da15342a889f513e627c43128ce313f503161a68664817f1be453840bd94e2154405dc6f914d102be1e586e1002902660ad9022811f0f840578cfd0361022e287939881133f7c31e828921f901b68fe8e4b066500e65a7809b184e0d345eb40218042175c1a7402181360aa45824009a9ce0224004808f019600e40368177011627340ab8021192a052c05d80e301b2036c05e8469003e40fc815827b050a40f2010c10b00120224065803900da0084045815702ee291c0478a8914fe08542e190131fa2534c05f408b819601b453780391322023c04586590131008623580350066008426280c48133376413e821902e21d34708829e8117035452b80390012032c523899101122a2403a808b22a501b60048075021629fc045810b14fe002403a80391322032c52380891512454c0638a568073042c0658a4714fe00e403683eb2a0628e2036c06d025e440c514800900ea02640b6821907960f1c1a48ca88133026401c84c30196023c0448009034650f44a7827911f2069427e8214813302245448a7f0196291c0bb80d10346026487b40d1811200e453f8a8902da034484d880e81a30224065817714de291c544918d0ace12f42bd8c3514c900e6036812f14fe032c52380891512295c1f780390132068c0b680d114de32848f091cc81a329fc0658a4714ae0fbc004806d025e022454485c300ea2a3410c82d901ea300c532403980da032c0048fd5277e29fc5238a5707de04bc8818191011e1694044807501a2294c9ce947d029a3ef476d8fcd0072081c0ed40d1948e022453781770fd23282036c089151229fc2e180cb148e069c0d0809902da03440368a5707de03b4537817701bd03b610c8a8d1806295c004807505b2299425c86c3057e211a036c1a102da069c04c80cb148e01b405f8a6509fa02245448a4714de05dc25e84791cda463206fc3ef1d7e4732068c1a102da02245448a7f0196291c0048075139a17a410c40cb811e440c51480891512002403a80cb06322734085816714fd032e10c80cb139a264406880d5821629fa068c0891512002411f807481970344047800900ea197c065814b01aa1b9c20e827101bd03564c8808f001201d4537817101aa09c437680df94fe022c6cf40d584fa366a065c65f1322023c29c80ca81a3264404780891512002403a812f192a2e540468a7f043208fc4e6865f01974cbc9bd8a6f285631aa047c1fd001201d406588290f46023a065c10b14fe07f4044908b151102fe1f283eb1eda28e2047c2190a164c3a044d4e7001201d40858a7f0112023c0bd850b04324c3c3cf8825017227345c883d509aa295c2de8a6f0c5a149c3a58c95199502e6326900507ae2a12047c10b14fe002403a808b840e26c2044c10b14fe291c00480750112026c0bd8219040e4c3c3cf882521922a143108bdf04f10226326800900ea27fc0448a8527f205ec1b88338811327fc523810b14fe002403a862102f6075413c404f825e013a004ca8d247600245f78a848013023c53f8219050e17e42e0808928b627fc1fe8009151e06d4169824b0a0e198495440098112516c4ff8a8d04321ad44e680091c1102260478a7f0172022c0478a7f0172291c14381fd2316022452b83ef104e20042e08a8d0d8208649f78a6f255212ec6508661186604bca2e89fe8173018410c8a8d0d6a195c5fe8a6f0c4e29fc05c8089106a295c1c5871309762a2406585c30a0227fc36288231fc102e60308bfd14de264405c8d8501a227fc05f945a81a3361452b84bb043205c454683fd0df20dfc53c857b254d02fe03082dd06ca1b5c3d9921c81732ff453782191322) (ReplayFast.packedGroup 6 0x449e586af0d6635546b88d3f1ada05dc2488d6500d2056c2aa92db1ab216946a18fa1096606dc6ae87ef054e033a032d3cb0d5e1acc0b082790d5e1acc2ab8b9c80433ac42198d608023054c0f2806527961bac33f86b10d5e1ad40089001043e42a4115828302fa00840bf81bb028e054403580c50cde18b421480d30d5e1ac468286b517a61acc66e81fd029e2b2409985051a7636a46d083f119f5034e375867f0cde1abc34a85b907f6060c2b88377012a501a062c6af0d62341435a8bd31a160c8c633406b8d5e1ad401086b125e2198403586f70d66126c0dd86b519be2f5437e80d3018901ae35986b50dee2f5466888410152337c3418acb0dd61a5442b885b0ff620349c58d0d1d1601ac53841518d5e05420bfc6af0d6a00849e586b10d6635c47438ec31cb20a94219848f04a21d74a288b4516922cec3008eae82fb1bac33f86b50d62004410f828304564f2c35786b302fe35c47438ec31cb20a94219848f04a21d74a2881850bfa05f43f18b3e830b1ac435986b525821af436d885710421bdc5a0875516b105fe03281bb0a06051e73e8d651c9a05dc24882a504a2030a008c6eb0cfe1ac435786b5002205ec0b9860f240a0a640a38e330a0638aa0bec6b10d5e1852008c6eb0cfe1abc008860f02e60542008c6af00220546a4d8b4880231abc358862d00ca4f2c3758173240a0a640a884410022352c7198e1d1c3238ac71380ff0376124471a92b306bd004635886b5002105de07f81051aa905ce0b981771a96094470a417784ae21c20b9cd551c3a093471e416f8d621abc35a814682d30a7c0a341679cfa3a8c7058b6f1b1d05862ab8d6c8033056c35786b506e200620afc6b10d5e055c746415b8d6a1abc28540198d621abc35986eb0d6a052c00c415797521ae45f9414d842a367a00cc6230031051e0808214827f10cc749413d814a3a3209cc6b10d5e18b209ac61d1d1904b60d780d4824f4c3c10c41258a262282044cfdf01123e047f340b78f3a1bf405b4121972a05bc32d81b10592102c58e404980922782056c12f015901b626191fd1c9601b454b9148815b1bf4056411b809a05ea08cc6fb143d0456043810b2185025615d8e0102c1021e1e58a63012a0da403a808700110256531862506e1021e085809503fa026c05488570f3a4c3c04340958cba1ac457980950dd9044e315800c82031bdc08740f78dee3182054d3f30dee03dc93480a907960154085809b06ca040413a833b0216026c13a80550d7e545c037865912364aa41e383a50746044c3da8115280e03042dc4115a552196402a809b1e5a300c93c80db00fe4e043108ed3183605ca089d25905224a0a080c91b27d60f1c1068cd9013102a6934810b01ee026c37b80fb0a7e15140068537021e087c08085b90b1a164c95283c727aa02a406041018cae078c3be814b1e5a19d207dc5bd24d103de37e86f714f60bf404d80fb0dee1b6c35e870517de2f5407b8207169503ee08594aa810f1bf45054013810e004a07cc087020103d60438cf481df021c08c40ed810e3832072c0871801038e043889881bf021c47940d5810e244200bc087002d033e04387148193021c95b40c3810e4b52042c08724fd00ae043921e801b09e4002c00d000a0bfc35a80851aea2bcc00683670011001635a80850dda037c00680c3019e021401585a5000a1ad418585f30cfa482460d823309a20ad4064832b24ae38bc165810d128e0ee494640c98186001401580cf01be17cc04286b5001a0d9c33e920909a208cc15a86590736032406a830b0c2e29f435384f10aae13d42dc8c1b0b4a4d2c4a38e2f035a21142438edc81bf003401583670625035634e86d709e2155a061c00d06ce030a067c00d06ce018406740c9801a0d9c03080c9019f091c87894c88193001413440c380c25322042c50d000a4d3a015c00d06ce2012012c7d91bba0212006c00501360c541238dd0800b001430c800c800b003436a93e9000a0b7403086b50136009401587d11d36017408d861309ce1ab4093943880570014006802506ce0b7436a86b506520cac06183db0056018432b9307299100ae002800d0daa0ca419580c3250d009636a802b06520cac01280c38d421214a5f40258daa0b7435a83db004900ae02f86d527d20b7435a809b0fa20f6c1368a31005648240718036801b018400680cf0c4a042c0648ddd0fb2030a012c05f0049003600680cf8c5a0d9c0e98ab90a45003616e858a800b00341b3800501bd030e9f4929906f50016002800d06ce0b7403086d50186532406a94e30476186432c829d019e4c8c439807a819f1ad41ed80ce81ab0d9c03094c90daa4fa416e832700c23dd42fc86b50c32196406a829f10e6368c309932f0689035635a86a10bb20f74067d1e90c25030e067800501aa04e416e8e7900ba1b549f486b50186186430940c385ba1a8c0e080c329c503569f4806101aa186448940d580ba1b5416e86b5027a139c06183471eea0704a1c40c38daa0b7435a823b0186182c63694c70d59033e0028d1a810b02143ec40998b72362c9ea408583a2027484e402f99ee0902002c00d06ce001436a8264800b00341b3826500be003417f93e905ba018435a830b0bf217d400282e10832104c0bf8d67010a00bc32f87e10ee21dbc03d87e51a7a043433f8d8b109e)))) (q (q (ReplayFast.packedGroup 6 0x2b346708133184e0b5c01c8b9b04120bd42ff879f07da209413c918b037d00e60218acd0266309c01e8659007251ac3cf87a1104a20040398cd312124f547a58d1e80c7004400c80510086309c68c80631a322d3c5c894dd1a3d018e0218c27007a2e6c1048039169e448c3cf8825116602e468f40198022010c00c4051807a010c0088bd6808700f403a80150082151c52d8015008201442938063130e27dc16b8625180e29ac104804280c70054020854d149901663128a6a80a302f400a4041817629c201ec03f0c5600f201fc011001100f6030803b823229c2010c0110c4a0066085935280231bdc538400380061ac437586b50022014410f8e2503d6343a008c0190006111c9e5801100061ac435786eb0d6a38c41f482148033004400186b10d5e1acc37586b5048e23e4055829f192a01940a640118022000c375824703c62bca008c0fb088e000a005c43704f1000e010801927d61bac33f8011007607240058021018a18843488695094a027c160800320ce055423194731e260ec469e830b01360ecc01e8d591ce600040c58e62807b006401d84f500160ca408494eb007e00f473e8e7b1bda04a46e6403f803213d40058d651a7e35840948d42807b006427a800b018a099c7268e491b8e04a46f3403b8076006406286970d5e1ad401e811f1982016201ec03b1cee031472282a51aba03f4064802108521ac435986b507660f0c168879325de25146ef803d1c460cec6d8403b804200649f5868f018a1a5c35786b500760f1c081403b8d5e1ad465380ce8033002c00886eb0d2a19fc00c8577007607242d140198032025c375867f0042002c062862100221ac435a809500760b040e480031b160ec4691845d0616026c1d9803f0532504c42689930d5e1acc35a8514807f1ac435786b50a6e002201dc03b00221bac062868f0d2e1abc35a876b078e071c660834706de057a01dc15b018a008434786970d6a0f1c0e6833f0279006604b80110dd619fc010800b0d261a3c06286210d2e1acc35a93e30b32168c04a81c7112200ec6c5834701e600647ea81a0807700840ad80c50d621a3c34b86af0d6a02641e381cd068e04d2005c03b0022002c2b781c30dd6056201dc011001600849f587848017002c062806a8017002c00881c30d6a4d0c00886eb0cfe042446c400b8022070c0108693018a188421486eb0c92034c001800b1aaa35946a78d691aba01a415284950076018c6b0817708e204b46a3403b8dd6352c14c816e8017010401086930c420044375864901a6000c0e180630532002c0b78e1c801700440e1803b0016035201dc03d007600fc6c18d6f1b3d002e15286eb053203140b9802101fe05b421486b10d5e1ad403b872124fa0b441d98cc10dfe002a06ac0c502e600842148e451c720a9c70a803f050a2de2031c6b10d661ad434a805f0d7e087c85487372a2e02cca4483aa8083018c0108693018a188400886eb0c92034c00181c30852010407f844901be03947268e491c8a394424782a708e203540dc868d1b8d039601084290d621ad412882a519f625141418721043e49f416883b302de545206fc02108921a4c062862100221bac32480d3000610a473e8e7b1cee397c7408e3d091e0aac23880d503721a346e64041807a010401d8db51ade3632069c6eb0cfd033e35886af02ad031601084290d621acc375867f0c4208aca1493f9240a0a6400f8035013605bc6a58e1d1c5603fc70c8e2100c6123c151832b064e370c71181b91c6a0354977846f08364b0a04fc2c1013d01661b78e8c8043008413c843d004209e42188d64804300846b2827900b210ac6b04059804235b400886b10d660b8402c934b1a7d016609c86b10d66008435a805916a61ac435786eb0d6a05a46a540598bf21ac43598d550dd61ad402c94eb0cfe10646b4860f02ee123435f8d4f1a9603940d68d46804309e4062843904f21ac435984130041031613c80c50872008413c40c5813a3b0435986af0ab61bac33f8e7d0d661ac446382790022382c0628ebd07b253ac8d591850212363c6db94f31b16066412b8166818b004470585a50dd619fc73e80fd0d621acc17088c708de018c225848d234e1f6c3f987f10fde0f3494492bb01f2114c22a8ea30aba18bc6c581c902b22bec0c484f50a2637dc4528dd4813b10cc13c40658d661ad40a54011818a00440ad8d588023031403280111a7e35940348d71092205dc27a86af0d6a033c6b0835f25660dc4194832b013a3572067d3cb018a35b435786b308825482062c0650dd619fc358868f0d5e1acc34a806301fe07940ad80cf085210cc21c802108260b84237851b027e3b0c73e855b246212442d28ea3018a12c2067c27902b613d434786950a3611040678e931d2239cc1e780410a52095c1288e2104560002067c6af0d6a0dc4194832b019e3ac473d8eb71d3e392424782a7037a094407a40cf8082033c7618e7d1d46393424881bd054e094407640cf8082018c247835f079e4acc29480c9013a3a1c1288e58819339141288e76813b06f406f80c9054e38f2032c06501fe018c00893cb0d621abc35a869502b6033c7428e990b6a3b346ed8fa106e20cac24892db1d5239542b981bd054e0fec1ab8251013a030a067c6af0d6616e42aa40c58fde0a9c077406b82e605ea032c0650852) (q (ReplayFast.packedGroup 6 0xac41e404f851e00dc57980a910ae208400280950dfe4f7427e8047009e1bdc62b404f80220a3c0548857101a001404a8055006e013c5e58bc716062a82023c1fd0bc20d945f7918b008d013e01b828f15e614c405440059082001436c8c8b0152215c410804f03fa00147b386ff006e4f72027c03715e5001601b82750152215c3ce81fd000a013c37b8cee800b07f4002804fa96e5172002c0370152215c0028279228e0fbc3ce88210c42462c62a930f1791001605488570f3a00dc214800504ea07f48a380d1261e314201bc037012a197c03e4037812200dc42080a910ae20343d8879d10aa0c2c23780950022025c027806300f612f42e185c50dee1bfc56a817123ae39a498885690b0e06f4156839f08aa4aec3de406380c61bdc420809500aa299a031c8410152215c3ce8037012e4c3c10387fb00c609e4008852d16d5025e04b812f108200dc0548857210a081c37b8b14812f21040548857006e024441080a7040e028404b84f123260252053c8410152215c048882121161bdc63c40a187ca438c5884097908202a442b87fb00c609e4008852d01ed024603185e10db213543164063812a024401b88410152215c3d8879d009e1bdc37f806300563112048c023006e210405488570122421410392a281230ba42dd4037908202a442b88331042025436c80a71df20b740118073006e0fdc0488097130251747fa409787ee4d82048c5c3211607f41839251130100de0538841012a02a442b8821012e422c0fe88330b86438c1f292511df2008c84680730122197c14f80b1006e0b4c36c8b231656472c05c4097812a029c9f780a71df202ec04a80230db221040398091012e02cc058865f0142472c24140a180223be405488570ff602541f280a105fa30e469240bb8db201cc64c40b9804646b42248eb30aa902ce04a88410cbe0a7c24481fd0152215c4108174812f0c441b28ff48123025432f8091012e23549489286814302840a48c6280e71b9403940a7814e1b940318094814f2104054885b012a197c7b789e6812b1bdc9f982d50152215c3ce809b0bc202545be80a7021e4c3c5b640a7814e4fcc04a8ba70c9a0b54054885710421784a2d833503fa191c337918b1749025605393f305aa02a442b882101663be4a2d81fd231602543108d3281674fcc16a80a7013602a442b873b0f0e20842f0810f0a6e279c8c585eb17c60f949e48ce5187d029e9f982d50152215c41085e1211607f4a2d810081471a8c05140858ae20042040cfa3002101ee35e8f38807f00fc13c402b80f61ba414f82d300f61ba414c933505060ecc3e1878900ce0a949798211020a38a41de802a80f701ec37383c705a6109a03dc3cb0766021c040874500f6021413c80a710e64d3a053c6e9019a38ec0d340858fc201a437386e505061f0c1538105014e11a49cb848b154a0212053c6e70dca008c0598fcb1fde16ac0d340818dce1ba437282830766109c92b858f0422029c05982910f8602045718e29020a030448792af010a125c3f240158aa2005205ac2690239013e987931303fa013a055c4071df1000e00181248147000c109409f80062fea04cc00302d50256001838a811b000c0ae407d8006107203bc0031d9501ce0018d7480d7000ca534065800651fa031c00323210166001896080a3000c0f9404b800646c2021c0030dd9009600186ac804718ac31380252a06008c35c88668047540c0218d85004616641fd898d0096039a011c98d00f2008ca81898d0cae00940218d850b32376402583fb0d7206541ab404b85a6243a021c98d27b611fc9bd40258806009432f8971008602c422781150096088c27e92a91eae51d2025c043004a197c4b8840301624d8401890870d464cba021c0250cbe25c416984031b0a1884224854b0a9e138459585990cbe010c487928680870fec16783570152215c410918b03fa1fe2012d34d1b0a1cd4a818059004a263432b93db1d6a189c06d80eb008602349af938900d5010e1cd821f00ae02d40a18d78804b000c9e0898d098a0f3401a80590c56018c39a950300220c2c2018d8509a611bc21486570c4e499c310806500d6050c1b280250b3226e49af924b1a7a1dcc13f80d901e252bc02883bf0086012c1f987cf0e4601dc78d8f0b1c361c2478f406b8006166437a86ec80cb026c3e88de080c718ac031873527b6188447e9381078d018e00187350136018c02c898d0c4201941ba87d123a901960a192bf26bd018e39a840309e613c434e86a30d4e1aac32b8ac480b30b4c4c64051a15e42dc85d8f11216a420c85882a3079e03fc3844043a16a3c6486682252181010600186d7064a1ab201fc6d90dfa2f7410e8ab28043008401ec10b24d1008601093f2807735ac010c6f705aa2a02008c03b007a00fc0308a7100fa010401e803f002209e405f8c25004234440ea8b4c807f000c008803f002a149c01e8061008209e42a3854d13ee01d4526817b14b60b5c36591c70972200c3d191c513865024536933b00b10046520803d023600fc00a80112596500c0e54041807e00ec1b483ca807b18ac01f40398d7e028a00dc00d00350046008803a80530fb413c4019840e05ea008c03f008200440148279002a1534293809b007a189403a8a6b0432293411b898680230064028804300c6004468c93530086) (ReplayFast.packedGroup 6 0x4ff400d80372a0e02d200dc5bd000e007c01a802d0036414406880db010a035c01880ed0b422dfc07f8165068e00bc01d80168037035c01885bd008e003400d80d502c607ea023c0d701b2032408d80b3014a011a002c0550516027400240ff81fe3ddc03d8f7a81ff0a2c04e918080c715f42c48a7a804b018c162400980c60022002c0250009015602a8004805700ac00240fd80c6109207dc12b000903e60318bf281ef31cc00240f580c63a5a079c063213903c68378004814b018c05240ef80c6167a076c0631a79039e0318fe281cb25b400240e380c647ba070c5510009037e2a4800481ab1b7c00240d38dba0012068c6d10009033e3668004819b018c1d640cb80c60ea2064c063074d031e0318a18818b018c51140c180c625f205fc063144102f60318a268177018c51540b980c6289205bc06313dd02ce031836c81631b8400240af8dc60012047c063137501462a68004805f01440174041802e010404740ad800a018c17280310da209041a191f32831006e00d800c809f4fa4878804e8123018c00380908157018c0c040a982260012026d3e9208a01fc8234029809a00a414640a7804e05ec01d833681433bac04e9046812b003c04a409782462e32006c0050226003404b80a10df201340a2400d812e0134050800d1632003474440a1a1de001204bc0050c560054030916500c20054035809d1ea9018603083a8807700eca0f8a7a8077162404b4015800a43bc00281130149003601d8015001a029201dc015001a0ea4006803a808f3d548b381d922c90036002919f0aa2003201dc03b02f60014026861f21020004023862b048d00ee002862b000a187c0068061014a0184035800d07522f6c01d817a811b01347aa910704ae4532035d447000a23e400680610752006c123940321e2482c041850d0d9e007406c80d7030e0c1c355808d00d602947d688b912e9025e2bf8a5c810b187c002405d8c56001202dc0170109015e07491ec80131f4402b800901360be43a240559e2e01ec78d404b8b6e02748b890a50abe45b2020d30709d5001e0028543000e1b3c16693b6800f001c01bc6250009001e003800d0a82467c0024007a7fe00142a18007192e00149b98097006e16fc2e1805b0082279c6ad805c808300dc3448097025e026c002854300aa13042df82f10f3e20942e1937307ca2ae402586e50081012e57385ea806f00149b983e50a86001c04b812f00aa026c050804b1dee00dc56f40a1800a150c00380a1176d017609d805d00aa35cc1e883f9107d028600285430dae25b4050862b0ea50286002854326e634bc00386570b6a348c65f8591297d025e9db8004802b018400a8004812b442c04e8f2681231bec50e408f802e13b2043c6fb150d01fe215827880fb12a413c407b886209e2008c573002101ce2bc801080db1b9c0084003838e000a031c0af0009016e02e819680b3041c065400789ea001a02bc04d0fa1012e063832c809301342834047809a04da01fc26301c100f60268c2a807701345c04039809a351201bc6fb15d500ae7c7910b204a4174859910f0936043428180e2804b435437090e08047012c0a04021895609e2004c2b90fa100160028008802f130c00840058db200143df802a800b001408a8016800b001401d8057002e008c0108aa3000a02a45c888570f3a009457981fd20520bda012c0730041008e02b80051a621bdc02b80170dfe021c5dd401780ae008c00b80051a61008e02b80170db2042c5ee401780ae4a8c01e821f002e47fc10080571546001436c814b20520bdc81287a306e22174054401780ae00f410f8af300461b643168619000a00ec00b80210c9a234a00bc0170daa222401040178042135400b80370c3200140128a5e802f36cc00b80259722008200bc021006e175436a86e5004a12dc05488570dee186400287fb0f3a17e4010862f25462a8c4b28ce919aa31d46838be109ba136c16c82050d7a04c498783e7109207fc2e58016806f008401b80390baa1b543729193004900e601b86f70042194430c86e5250e02a442b879d154600140878be1261e31d201bc0210dca175402c86d5004a00842ea8ac30ce21d22010caa3004200ac01f80370156023c0fe80390152215c3ce8046806f4fcc015808700ae00fc02480210152215c3ce803900562a8c01b80ad059100de01f8ffd0dce008401c802b1c9647f4975806d1cfe00da024c0570072008405488570f3a00ac551804907c207f40234049809200fc090802a80af37740154049a7e6021c0154033806200740198460807f00ac6ee802b00722a8c0ca8627007d011e37e80488073042c01540378046130ca6786d90ab100aea558005800a026c4204005812a196401586a31bb20012015c84100560014054885710423be4023803715e607f42f583e5129e3272015c03715e6011c0548857104200ac0028037012a178436c81fd215217ac1f283eb04f2253c03d803900c6088c02b92eb00b60dd40c68aba8073253c02a840902820dd401c8f1503d2117c43d833c80f700ac0548857104217ac1f2800507d609e44a7908b15ae011e0548857104200dc13a8005008e00dc0028275005602a442b882103fa17ac1f283eb04f2253c2f28689016d018e00f803100fe083c5f3404f9d5a0042015c6ff000a00dc04a804f27ba))) (q (ReplayFast.packedGroup 5 0xe004801f0016154c068809b00360044001803105c60d6406e84e30131004600585530036002400f80130bc2034404d800d01d2015c06e84e30046004404f864d0ce619fa008c00d00161784004809b01ba1e64150852700ea00ac0bd40038016154c00d80130bc2003412080030446004400482410006002c2a9801f015a4b6c004809b18de020406e8c6d0095000e00585530036002400f80d1013600741ac86a901ba103402f801125b605940018081009603ac30d40118012028c04d8001003e03dc05380e301ce004200fc0090106482c06c80d7003e00741208165019a0cf200dc00901361a8c3e88059007d004e01b93bc8013017408d8013001603ec00485af0cda022c0428037001a037402280d300ca00040028021003621cc45485b90b9a03ba010c0dd033e0044439804a8037012c0394013810a004c00d8021004a1be405d40258026006c3808021804a02fc0bd89f90236008453a402582f627e40068075150e0ce44219081014a0232010c22f072200a4000401b82f6003400d8021006e002c169922b0236470400f824300ba4b8406c80d701b6484462e8025022200be885807f2211008601b806e8037004c005800d0042001c03c811b010a00bc47c90f1010648ac123920b009e3e1c06c80d701b60074a4e8959006e091445481b32422000454a801b00ce01f479e8877056209240078283018500be0058021023601e401784e901b900be042811b02f600bc00085cd006a07f400680750432029406592e32086064c8694035805e045c0bd402f80160084009817b001a01d401b80850236001c2938843048a420404682a100ae03e4015c2070055008601b811b00410096000822f00161c5c00d8317061e03c411c9070804301740428013001a00bc012859529de00841178001006a00a6421908101190096017800d029640540798025005201d2017c00d0296544407790148027046c0058051001a004c0178f2d00ea1bec07a403591f200345088f4301120a5ca91402f801a002c028801302960384026800d00160144009814b01c20282010cf2d29de0e4407a80748037458c03f91648027002c07094030236021406580e5001603840098f5901fa3d52009c0cb0016038404e80a522c9002e08d805d0b7a004c00d807b001645a200dd49f0125004e00980cf015d004e006803700ba02bc068914f004218c48b7848f012601a403f916b1c0a014c00d92110446435c8b380390025008605780d1004200bc0bd4021a2e6017401b800d11f219fc32c865705863fcc8868af70042193404b402f82f2420401e402d805a0a2c03d8f62805b3d9404e91788037) (q (ReplayFast.packedGroup 4 0x2a43a28a0104ba3e5c4e74003801e0012000c085000600040434003810a02e4000c001000600dc54040038df600dc06280018002000c03a817b017635ec10c4003800e01d40bd820700061bec3cf929b011d001e0058007025e465c03a817b040e000c37d879f075e031a005c075000e04cc37d80c0800f01d40bd90c900ea05ec10388290f460032000c001015500162e0804880030174002801114f6282c005804f000e000400980e3005a0e3405f4013802e0004275806d00b60f649b4804308f60102005c00b0002071405a400b8022001453d8091000e009c9f480010015001600081c50b660012008c0510b79003e00786610c9a19fa007c6630df602f2002c11b0009003608d82f6801716e403180fe801302a403040038236049c03a40018162002404d800101ca002c0708085003e1f4403b800d006e002410f800101ca002c0708085003e026c04a4001810a0004004800b0006037c04d800f048e0372007c001001200dc005800301be026c0068011001e00ba008c0090016037c04d820d01b900060018009006600dc000800b01be001c04d800d245616142098b531dd63c9c008800f232e40a2000c00b0006037c003800901360034038817b013a00dc06e841316a6195c885824d001e4b64000400380ba000a008c01900e9) (ReplayFast.packedGroup 1 0x5d000a00040548037010a001c0bd80c50172086405d8003016d001e00a8000800b0214043817b000202a405280370df62a04000800900d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38540 : (runProg 6 (evenMask 217) (s38540,get4 s38540 0) p38540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h80 h84 h88 h93 h94 h99 h104 h110 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,Z7054,(R u1 Z3 1)⟩,⟨Z875,(R (R (R Z4812 u12 12) u76 76) u127 127),Z875,Z875⟩,⟨Z1746,Z5435,Z1746,Z1746⟩,⟨Z2633,Z6292,Z2633,Z2633⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3997 u12 12) u76 76),(R Z7274 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1075 u93 93),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1969,Z5594,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6510 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4311 u127 127),(R (R Z7515 u88 88) u99 99),(R u7 Z342 7)⟩,⟨(R Z1336 u94 94),(R Z5090 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2206,(R Z5801 u127 127),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6753 u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z626,(R (R Z4740 u12 12) u76 76),(R Z7827 u99 99),Z626⟩,⟨(R (R Z1471 u30 30) u61 61),Z5245,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2406,(R Z6044 u80 80),Z2406,Z2406⟩,⟨Z3524,Z6885,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z7083,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z4831 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6362,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z270,(R (R Z4030 u12 12) u76 76),Z7337,Z270⟩,⟨Z1129,Z4941,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5645,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6572,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4447,(R Z7578 u88 88),(R u65 Z422 65)⟩,⟨Z1366,(R Z5127 u84 84),Z1366,Z1366⟩,⟨(R Z2239 u99 99),(R Z5834 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3357,Z6793,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z4757 u12 12) u76 76) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1579,Z5301,Z1579,Z1579⟩,⟨(R Z2452 u127 127),Z6118,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3569,Z6907,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z7124 u88 88),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z4851 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1858 116),(R Z5517 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2764,Z6410,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),(R Z4123 u84 84),(R Z7415 u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5691,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),(R Z6638 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z484,Z4594,(R Z7633 u88 88),Z484⟩,⟨Z1390,(R (R Z5156 u84 84) u127 127),Z1390,Z1390⟩,⟨Z2270,Z5964,Z2270,Z2270⟩,⟨Z3422,(R Z6818 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4775 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1626 64),Z5361,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2509 57),(R Z6176 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z6942 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7212,Z88⟩,⟨Z1023,(R (R Z4871 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1911,(R (R Z5550 u93 93) u127 127),Z1911,Z1911⟩,⟨Z2825,(R Z6452 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4186 u84 84) u127 127),(R (R Z7470 u80 80) u99 99),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5061 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5766,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z6732,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z538,Z4686,(R Z7729 u88 88),Z538⟩,⟨(R Z1417 u12 12),Z5193,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z3472,Z6848,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4792 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5407 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6234 u80 80),Z2560,Z2560⟩,⟨Z3663,Z6973,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7059,(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z4817 u12 12) u76 76) u93 93),Z882,Z882⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u116 Z2640 116),(R Z6316 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4002 u12 12) u76 76),(R Z7297 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4899 u12 12) u76 76),Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5607 u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2946 57),(R Z6524 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),Z4340,Z7523,(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨(R Z1340 u94 94),(R (R Z5101 u84 84) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2212,(R Z5810 u127 127),Z2212,Z2212⟩,⟨Z3320,Z6760,Z3320,Z3320⟩⟩,⟨⟨Z647,(R (R Z4744 u12 12) u76 76),Z647,Z647⟩,⟨Z1554,Z5264,Z1554,Z1554⟩,⟨Z2413,(R Z6060 u88 88),Z2413,Z2413⟩,⟨Z3531,Z6889,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R Z7088 u99 99),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4836 u12 12) u76 76),Z917,Z917⟩,⟨Z1818,(R Z5487 u127 127),Z1818,Z1818⟩,⟨(R u116 Z2706 116),Z6372,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z288,(R (R Z4044 u12 12) u76 76),(R Z7370 u99 99),Z288⟩,⟨(R u7 Z1139 7),Z4955,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2035 40),(R Z5652 u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2962 121),Z6586,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4499,Z7588,(R u65 Z430 65)⟩,⟨Z1373,(R Z5131 u84 84),Z1373,Z1373⟩,⟨Z2243,(R Z5846 u127 127),Z2243,Z2243⟩,⟨Z3375,Z6798,Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R (R Z4761 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5312 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2461,(R Z6126 u88 88),Z2461,Z2461⟩,⟨Z3579,Z6920,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R Z7145 u99 99),(R u1 Z44 1)⟩,⟨Z971,(R (R (R Z4858 u12 12) u76 76) u127 127),Z971,Z971⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5525 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2770,Z6418,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4136 u84 84) u93 93),(R Z7428 u80 80),(R u7 Z311 7)⟩,⟨Z1194,Z5027,Z1194,Z1194⟩,⟨(R u121 Z2121 121),(R Z5701 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z6664,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4618 u127 127),Z7656,(R Z488 u76 76)⟩,⟨Z1394,(R Z5163 u84 84),Z1394,Z1394⟩,⟨Z2276,(R Z5972 u80 80),Z2276,Z2276⟩,⟨Z3428,(R Z6830 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4779 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5368,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2522 57),Z6184,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3632,Z6949,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),Z7223,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z4876 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1921,(R (R Z5558 u93 93) u127 127),Z1921,Z1921⟩,⟨(R Z2848 u56 56),(R Z6468 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4199 u93 93),Z7492,(R u71 Z330 71)⟩,⟨Z1288,(R Z5071 u84 84),Z1288,Z1288⟩,⟨Z2177,(R Z5778 u127 127),Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z6737 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4715,(R Z7741 u99 99),(R Z544 u76 76)⟩,⟨Z1427,Z5199,Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z6006,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z6855,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4797 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5418 u93 93),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z6244,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3675,(R Z6983 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7068 u80 80),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z4822 u12 12) u76 76) u93 93),Z897,Z897⟩,⟨Z1758,Z5447,Z1758,Z1758⟩,⟨(R u116 Z2648 116),(R Z6340 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u12 12) u76 76),(R Z7303 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z4911 u84 84),Z1108,Z1108⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5624 u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2950 121),Z6538,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4390 u93 93),Z7533,(R u1 Z395 1)⟩,⟨Z1349,(R (R Z5111 u84 84) u93 93),Z1349,Z1349⟩,⟨Z2221,Z5817,Z2221,Z2221⟩,⟨Z3326,(R Z6779 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4749 u12 12) u76 76),Z652,Z652⟩,⟨Z1560,(R Z5276 u127 127),Z1560,Z1560⟩,⟨Z2432,Z6080,Z2432,Z2432⟩,⟨Z3546,Z6893,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7097,(R u65 Z31 65)⟩,⟨Z938,(R (R Z4840 u12 12) u76 76),Z938,Z938⟩,⟨(R u40 Z1823 40),(R Z5505 u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2735,Z6386,Z2735,Z2735⟩⟩,⟨⟨Z292,(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R Z7400 u80 80) u88 88),Z292⟩,⟨(R u7 Z1146 7),(R Z4968 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u40 Z2054 40) u56 56),(R Z5671 u127 127),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,Z4531,Z7593,Z450⟩,⟨Z1379,(R Z5136 u84 84),Z1379,Z1379⟩,⟨Z2248,(R Z5862 u127 127),Z2248,Z2248⟩,⟨Z3382,Z6803,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5325,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u40 Z2472 40),Z6134,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3591,(R Z6925 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,Z7175,(R u65 Z64 65)⟩,⟨Z976,(R (R Z4862 u12 12) u76 76),Z976,Z976⟩,⟨Z1888,(R Z5532 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2806 126),Z6426,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4144 u84 84),(R (R Z7440 u80 80) u88 88),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z5040,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2128 121),(R Z5724 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6713,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4643,(R Z7694 u88 88),(R Z492 u76 76)⟩,⟨Z1399,(R (R Z5171 u84 84) u127 127),Z1399,Z1399⟩,⟨Z2285,Z5980,Z2285,Z2285⟩,⟨Z3445,(R Z6835 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z774,(R (R Z4784 u12 12) u76 76),Z774,Z774⟩,⟨(R u1 Z1666 1),Z5385,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6200,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6953,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7250 u99 99),Z141⟩,⟨Z1049,(R (R (R Z4882 u12 12) u76 76) u127 127),Z1049,Z1049⟩,⟨(R u40 Z1925 40),(R (R Z5565 u93 93) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u120 Z2854 120),Z6492,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z334,Z4231,(R Z7501 u88 88),Z334⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5076 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z5790,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 Z3220 64),Z6742,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(R Z4732 u127 127),(R Z7751 u99 99),Z609⟩,⟨(R (R Z1444 u76 76) u84 84),Z5209,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2342 u110 110),Z6018,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3503,Z6862,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4801 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z5423 u93 93),Z1732,Z1732⟩,⟨(R u116 Z2598 116),Z6256,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3690,(R Z6988 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R Z7074 u80 80),(R u65 Z19 65)⟩,⟨Z909,(R (R Z4827 u12 12) u76 76),Z909,Z909⟩,⟨Z1762,(R Z5453 u127 127),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6354,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4022 u12 12) u76 76),Z7322,Z247⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4917 u84 84),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1993 7),Z5634,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6554,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4419 u93 93) u127 127),Z7543,(R u1 Z405 1)⟩,⟨Z1359,(R Z5120 u84 84),Z1359,Z1359⟩,⟨Z2234,Z5826,Z2234,Z2234⟩,⟨Z3351,(R Z6785 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R (R Z4753 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨Z1569,(R Z5284 u127 127),Z1569,Z1569⟩,⟨(R Z2448 u127 127),Z6106,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3551,Z6898,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z7103,Z35⟩,⟨Z943,(R (R Z4847 u12 12) u76 76),Z943,Z943⟩,⟨(R u40 Z1831 40),(R Z5513 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6402,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4100,(R Z7405 u80 80),Z296⟩,⟨(R u71 Z1169 71),Z4983,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z6620,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z472,Z4563,Z7601,Z472⟩,⟨Z1386,(R (R Z5147 u84 84) u127 127),Z1386,Z1386⟩,⟨Z2256,Z5956,Z2256,Z2256⟩,⟨Z3388,Z6810,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z5350,Z1614,Z1614⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6144 u99 99),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3596,(R Z6936 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7202,(R u65 Z68 65)⟩,⟨Z984,(R (R (R Z4867 u12 12) u76 76) u127 127),Z984,Z984⟩,⟨Z1898,(R Z5542 u93 93),Z1898,Z1898⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6438,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R (R Z7454 u80 80) u99 99),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5057 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5749 u127 127),Z2151,Z2151⟩,⟨Z3071,(R Z6720 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z7708 u88 88),(R Z518 u12 12)⟩,⟨Z1407,(R (R Z5182 u84 84) u127 127),Z1407,Z1407⟩,⟨(R Z2293 u76 76),Z5990,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3456,(R Z6841 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4788 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5396 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z6963,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3990 u12 12) u76 76),Z7261,(R Z166 u12 12)⟩,⟨(R Z1070 u93 93),(R (R Z4887 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5583 u93 93) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,(R Z6500 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4284,Z7508,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1316,(R Z5086 u84 84),Z1316,Z1316⟩,⟨Z2196,(R Z5795 u127 127),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6748,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z620,(R (R Z4736 u12 12) u76 76),(R Z7778 u99 99),Z620⟩,⟨Z1461,(R Z5227 u93 93),Z1461,Z1461⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨Z3515,(R Z6868 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4806 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5429 u93 93),Z1740,Z1740⟩,⟨Z2613,(R Z6268 u99 99),Z2613,Z2613⟩,⟨Z3707,Z7012,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z7055,(R u1 Z4 1)⟩,⟨Z877,(R (R (R Z4813 u12 12) u76 76) u93 93),Z877,Z877⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨(R Z2634 u52 52),(R Z6300 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3998 u12 12) u76 76),(R Z7293 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R (R Z4894 u12 12) u76 76),Z1076,Z1076⟩,⟨(R (R Z1971 u104 104) u110 110),Z5596,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2940 57),(R Z6512 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4317,(R Z7516 u88 88),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1337 u94 94),(R Z5091 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨Z3317,Z6754,Z3317,Z3317⟩⟩,⟨⟨Z629,(R (R Z4741 u12 12) u76 76),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5246 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z6046,Z2407,Z2407⟩,⟨Z3525,(R Z6886 u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,(R Z7084 u88 88),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),(R (R Z4832 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,(R Z5480 u127 127),Z1788,Z1788⟩,⟨(R u116 Z2700 116),Z6366,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z271,(R (R Z4031 u12 12) u76 76),Z7353,Z271⟩,⟨(R u7 Z1132 7),(R Z4951 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R Z5646 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R Z6574 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4463,(R (R Z7581 u88 88) u99 99),(R u65 Z424 65)⟩,⟨Z1369,(R Z5128 u84 84),Z1369,Z1369⟩,⟨(R Z2240 u99 99),(R Z5837 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1584,(R Z5302 u127 127),Z1584,Z1584⟩,⟨(R Z2453 u127 127),Z6120,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3570,(R Z6910 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z7128,(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z4852 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,(R Z5519 u93 93),Z1859,Z1859⟩,⟨Z2766,Z6412,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z308 7),(R Z4124 u84 84),(R (R Z7416 u80 80) u99 99),(R u7 Z308 7)⟩,⟨Z1184,Z5008,Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R Z5692 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z6642 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z485,Z4595,(R Z7634 u88 88),Z485⟩,⟨Z1391,(R Z5157 u84 84),Z1391,Z1391⟩,⟨Z2271,Z5966,Z2271,Z2271⟩,⟨Z3424,Z6821,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4776 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5362 u127 127),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z6946,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R Z7216 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R (R Z4872 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1914,(R Z5551 u93 93),Z1914,Z1914⟩,⟨Z2836,Z6454,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4187 u84 84) u127 127),Z7489,(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5065 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,(R Z5767 u127 127),Z2164,Z2164⟩,⟨(R Z3120 u128 128),(R Z6733 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4687,Z7733,(R Z540 u76 76)⟩,⟨(R Z1419 u12 12),(R Z5194 u93 93),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6000,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,(R Z6849 u99 99),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4793 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1706 u99 99),(R Z5411 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6236 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z6976,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7060,(R u1 Z12 1)⟩,⟨Z885,(R (R (R Z4819 u12 12) u76 76) u93 93),Z885,Z885⟩,⟨Z1755,(R Z5442 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2643 116),(R (R Z6322 u80 80) u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4004 u12 12) u76 76),(R Z7298 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1088,Z1088⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6532 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4356,(R Z7524 u99 99),Z387⟩,⟨Z1341,(R (R Z5102 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2213,Z5812,Z2213,Z2213⟩,⟨Z3321,(R Z6764 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4745 u12 12) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1555,Z5266,Z1555,Z1555⟩,⟨Z2426,Z6068,Z2426,Z2426⟩,⟨Z3533,(R Z6890 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7089,(R u65 Z28 65)⟩,⟨Z919,(R (R (R Z4837 u12 12) u76 76) u127 127),Z919,Z919⟩,⟨(R u40 Z1819 40),(R Z5493 u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6374 u99 99),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z289,(R (R (R Z4045 u12 12) u76 76) u127 127),Z7373,Z289⟩,⟨(R u7 Z1141 7),Z4959,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2041 40),Z5661,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2963 121),Z6588,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,Z7589,(R u65 Z431 65)⟩,⟨Z1375,(R Z5132 u84 84),Z1375,Z1375⟩,⟨Z2244,Z5848,Z2244,Z2244⟩,⟨Z3376,(R Z6799 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5316,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z6128 u88 88),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3581,Z6922,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,Z7148,(R u1 Z45 1)⟩,⟨Z972,(R (R Z4859 u12 12) u76 76),Z972,Z972⟩,⟨Z1871,(R Z5527 u93 93),Z1871,Z1871⟩,⟨Z2771,Z6420,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z314 7),(R Z4139 u84 84),(R (R Z7434 u80 80) u88 88),(R u7 Z314 7)⟩,⟨Z1203,(R Z5028 u127 127),Z1203,Z1203⟩,⟨(R u121 Z2123 121),(R Z5707 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4628,Z7675,(R Z489 u76 76)⟩,⟨Z1395,(R (R Z5164 u84 84) u127 127),Z1395,Z1395⟩,⟨Z2279,Z5974,Z2279,Z2279⟩,⟨Z3430,(R Z6831 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4780 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5372 u127 127),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2530,Z6188,Z2530,Z2530⟩,⟨Z3633,Z6950,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R (R Z7241 u88 88) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R Z4877 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1922,(R Z5559 u93 93),Z1922,Z1922⟩,⟨(R Z2850 u56 56),Z6472,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4203,(R Z7494 u99 99),(R u71 Z331 71)⟩,⟨Z1290,(R (R Z5072 u84 84) u127 127),Z1290,Z1290⟩,⟨(R Z2183 u110 110),(R Z5782 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3204 126),Z6738,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z545,(R Z4719 u127 127),Z7744,Z545⟩,⟨Z1433,Z5201,Z1433,Z1433⟩,⟨Z2332,Z6008,Z2332,Z2332⟩,⟨Z3498,(R Z6856 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5419 u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6248,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3677,(R Z6984 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7070 u80 80),(R u1 Z16 1)⟩,⟨Z899,(R (R (R Z4824 u12 12) u76 76) u93 93),Z899,Z899⟩,⟨Z1759,Z5448,Z1759,Z1759⟩,⟨Z2652,(R Z6348 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4011 u12 12) u76 76),Z7308,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z4913 u84 84),Z1112,Z1112⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5625,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2951 121),(R Z6542 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4399 u93 93),Z7535,(R u1 Z396 1)⟩,⟨Z1352,(R (R Z5113 u84 84) u93 93),Z1352,Z1352⟩,⟨Z2222,Z5818,Z2222,Z2222⟩,⟨Z3327,(R Z6780 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z653,(R (R (R Z4750 u12 12) u76 76) u127 127),Z653,Z653⟩,⟨Z1564,Z5277,Z1564,Z1564⟩,⟨Z2434,Z6092,Z2434,Z2434⟩,⟨Z3547,(R Z6894 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z7099,(R u65 Z32 65)⟩,⟨Z940,(R (R Z4842 u12 12) u76 76),Z940,Z940⟩,⟨(R u40 Z1825 40),(R Z5508 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2738,Z6390,Z2738,Z2738⟩⟩,⟨⟨Z293,(R Z4052 u84 84),(R Z7401 u80 80),Z293⟩,⟨(R u7 Z1148 7),(R Z4971 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5673,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6604 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,Z4539,Z7594,Z459⟩,⟨Z1381,(R (R Z5137 u84 84) u127 127),Z1381,Z1381⟩,⟨Z2250,(R Z5865 u127 127),Z2250,Z2250⟩,⟨Z3384,Z6805,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5326 u127 127),Z1606,Z1606⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6136,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3593,Z6928,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7178,(R u65 Z65 65)⟩,⟨Z978,(R (R Z4863 u12 12) u76 76),Z978,Z978⟩,⟨Z1893,(R Z5534 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2807 126),Z6428,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4148 u84 84),(R Z7444 u80 80),(R u71 Z318 71)⟩,⟨(R Z1208 u56 56),(R Z5041 u127 127),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6715,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,Z4650,(R (R Z7698 u88 88) u99 99),Z493⟩,⟨Z1401,(R Z5172 u84 84),Z1401,Z1401⟩,⟨(R Z2290 u76 76),Z5984,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3446,(R Z6838 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z5388,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6955,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7253,(R Z162 u12 12)⟩,⟨Z1050,(R (R Z4883 u12 12) u76 76),Z1050,Z1050⟩,⟨(R u40 Z1928 40),(R (R Z5571 u93 93) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u120 Z2855 120),(R Z6494 u88 88),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4239,Z7502,(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),(R Z5077 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2188 u110 110),Z5791,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u64 Z3221 64),Z6744,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z612,(R (R (R Z4733 u12 12) u76 76) u84 84),Z7765,Z612⟩,⟨(R (R Z1445 u76 76) u84 84),Z5216,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u110 110),Z6020,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3505,(R Z6863 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4803 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5425 u93 93),Z1734,Z1734⟩,⟨(R u116 Z2599 116),Z6260,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3691,Z6997,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R Z7075 u80 80) u99 99),(R u65 Z20 65)⟩,⟨Z910,(R (R Z4828 u12 12) u76 76),Z910,Z910⟩,⟨Z1763,(R Z5463 u127 127),Z1763,Z1763⟩,⟨(R u116 Z2694 116),Z6356,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z267,(R (R Z4023 u12 12) u76 76),(R Z7332 u88 88),Z267⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4920 u84 84) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z6560,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4420 u93 93) u127 127),(R Z7548 u99 99),(R u65 Z415 65)⟩,⟨Z1361,(R Z5121 u84 84),Z1361,Z1361⟩,⟨(R Z2236 u99 99),(R Z5827 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3352,(R (R Z6786 u80 80) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,Z5290,Z1574,Z1574⟩,⟨Z2449,Z6108,Z2449,Z2449⟩,⟨Z3563,Z6900,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R Z7107 u88 88),(R u1 Z36 1)⟩,⟨Z958,(R (R (R Z4848 u12 12) u76 76) u127 127),Z958,Z958⟩,⟨Z1833,(R Z5514 u93 93),Z1833,Z1833⟩,⟨Z2757,Z6404,Z2757,Z2757⟩⟩,⟨⟨Z297,Z4108,(R Z7408 u80 80),Z297⟩,⟨(R u71 Z1171 71),Z4984,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5679 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6628,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,Z4575,(R Z7605 u99 99),Z473⟩,⟨Z1387,(R Z5148 u84 84),Z1387,Z1387⟩,⟨Z2259,Z5958,Z2259,Z2259⟩,⟨Z3390,(R Z6811 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4771 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1615 64),(R Z5351 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6160,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3606,(R Z6937 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R Z7204 u88 88),(R u65 Z69 65)⟩,⟨Z987,(R (R Z4868 u12 12) u76 76),Z987,Z987⟩,⟨Z1903,(R Z5543 u93 93),Z1903,Z1903⟩,⟨(R u126 Z2815 126),Z6440,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4171 u84 84),(R Z7457 u80 80),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5058 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5754,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6723,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z519,Z4668,(R (R Z7714 u88 88) u99 99),Z519⟩,⟨Z1409,(R Z5188 u84 84),Z1409,Z1409⟩,⟨(R Z2294 u76 76),Z5992,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3469,Z6842,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4789 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1694 65),Z5397,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6218,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,(R Z6964 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3992 u12 12) u76 76),Z7262,(R (R Z188 u76 76) u84 84)⟩,⟨Z1072,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1072,Z1072⟩,⟨Z1956,(R (R Z5586 u93 93) u127 127),Z1956,Z1956⟩,⟨(R Z2877 u127 127),(R Z6502 u88 88),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4291,Z7509,(R u7 Z339 7)⟩,⟨Z1317,(R (R Z5087 u84 84) u127 127),Z1317,Z1317⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6749 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z621,(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z7779 u99 99),Z621⟩,⟨Z1464,(R Z5229 u93 93),Z1464,Z1464⟩,⟨Z2401,Z6036,Z2401,Z2401⟩,⟨Z3517,Z6878,Z3517,Z3517⟩⟩,⟨⟨Z859,(R (R Z4807 u12 12) u76 76),Z859,Z859⟩,⟨Z1741,(R (R Z5430 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2625,Z6272,Z2625,Z2625⟩,⟨Z3708,(R Z7018 u99 99),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7056,(R u1 Z5 1)⟩,⟨Z878,(R (R (R Z4814 u12 12) u76 76) u93 93),Z878,Z878⟩,⟨Z1750,Z5438,Z1750,Z1750⟩,⟨(R Z2635 u52 52),(R Z6304 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3999 u12 12) u76 76),(R Z7294 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4896 u12 12) u76 76),Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5597 u127 127),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6518 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4319,(R Z7518 u88 88),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1338,(R Z5093 u84 84),Z1338,Z1338⟩,⟨Z2209,Z5805,Z2209,Z2209⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨Z632,(R (R Z4742 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1473 u61 61),Z5256,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2408,Z6052,Z2408,Z2408⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z7085,(R u65 Z25 65)⟩,⟨Z915,(R (R Z4833 u12 12) u76 76),Z915,Z915⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6368,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z273,(R (R Z4035 u12 12) u76 76),(R Z7355 u99 99),Z273⟩,⟨(R u7 Z1135 7),(R Z4952 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5648,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R Z6576 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u127 127),(R Z7582 u88 88),(R u65 Z427 65)⟩,⟨Z1370,(R Z5129 u84 84),Z1370,Z1370⟩,⟨(R Z2241 u99 99),Z5841,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3372,(R Z6795 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1585,(R Z5306 u127 127),Z1585,Z1585⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨Z3572,Z6918,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7129,(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z4855 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1860 116),(R (R Z5520 u93 93) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2767,Z6414,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z309 7),(R Z4127 u84 84),(R Z7417 u80 80),(R u7 Z309 7)⟩,⟨Z1187,(R Z5011 u127 127),Z1187,Z1187⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z6644 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z486,Z4607,(R Z7637 u88 88),Z486⟩,⟨Z1392,(R Z5159 u84 84),Z1392,Z1392⟩,⟨Z2273,Z5968,Z2273,Z2273⟩,⟨Z3425,Z6823,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4777 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5363,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6180,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z6947,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,Z7217,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,(R (R Z4874 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1919,(R Z5552 u93 93),Z1919,Z1919⟩,⟨Z2837,Z6460,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z328 71),Z4190,(R Z7490 u88 88),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5066 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6734,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4689 u127 127),(R Z7734 u99 99),(R Z541 u76 76)⟩,⟨Z1421,Z5195,Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6002 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z6852,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4794 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6240,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z6978,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R Z7061 u99 99),(R u1 Z13 1)⟩,⟨Z887,(R (R (R Z4820 u12 12) u76 76) u93 93),Z887,Z887⟩,⟨Z1756,Z5445,Z1756,Z1756⟩,⟨(R u116 Z2644 116),(R (R Z6324 u80 80) u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4006 u12 12) u76 76),(R Z7299 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4903 u12 12) u76 76) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5616 u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6534,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4363,Z7527,(R u1 Z389 1)⟩,⟨Z1346,(R (R Z5103 u84 84) u93 93),Z1346,Z1346⟩,⟨Z2216,(R Z5813 u127 127),Z2216,Z2216⟩,⟨Z3322,Z6767,Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4746 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1557,(R Z5267 u127 127),Z1557,Z1557⟩,⟨Z2428,Z6070,Z2428,Z2428⟩,⟨Z3534,Z6891,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z7091,(R u65 Z29 65)⟩,⟨Z922,(R (R Z4838 u12 12) u76 76),Z922,Z922⟩,⟨Z1820,(R Z5498 u127 127),Z1820,Z1820⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6376 u99 99),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z290,(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7398 u80 80),Z290⟩,⟨(R u7 Z1143 7),(R Z4965 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2052 40),(R Z5662 u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2964 121),Z6592,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,(R Z4510 u127 127),(R Z7590 u99 99),Z436⟩,⟨Z1376,(R Z5133 u84 84),Z1376,Z1376⟩,⟨Z2245,(R Z5849 u127 127),Z2245,Z2245⟩,⟨Z3378,Z6800,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5318,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u40 Z2463 40),Z6130,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3585,Z6923,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R Z7154 u99 99),(R u65 Z62 65)⟩,⟨Z973,(R (R Z4860 u12 12) u76 76),Z973,Z973⟩,⟨Z1879,(R Z5530 u93 93),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6422 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4142 u84 84),(R (R Z7436 u80 80) u88 88),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),Z5034,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),(R Z5716 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z6690,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4635,(R Z7688 u88 88),(R Z490 u76 76)⟩,⟨Z1396,(R Z5165 u84 84),Z1396,Z1396⟩,⟨Z2280,Z5976,Z2280,Z2280⟩,⟨Z3441,(R (R Z6832 u88 88) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z761,(R (R Z4782 u12 12) u76 76),Z761,Z761⟩,⟨Z1659,(R Z5381 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6190 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3635,Z6951,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3975 u12 12) u76 76),(R Z7245 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z4879 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1923,(R Z5561 u93 93),Z1923,Z1923⟩,⟨Z2851,Z6480,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),Z4211,Z7495,(R u71 Z332 71)⟩,⟨Z1302,(R Z5073 u84 84),Z1302,Z1302⟩,⟨(R Z2185 u110 110),(R Z5785 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6740,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4720 u127 127),(R Z7748 u99 99),Z599⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5207 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2334,Z6014,Z2334,Z2334⟩,⟨Z3500,Z6857,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5420 u93 93),Z1726,Z1726⟩,⟨(R u116 Z2589 116),(R Z6250 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3679,(R (R Z6985 u88 88) u99 99),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z7072 u80 80),(R u1 Z17 1)⟩,⟨Z907,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z907,Z907⟩,⟨Z1760,Z5449,Z1760,Z1760⟩,⟨Z2657,Z6350,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4014 u12 12) u76 76),(R Z7309 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z4914 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5631 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6544 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4408 u93 93),(R Z7539 u99 99),(R u1 Z398 1)⟩,⟨Z1355,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1355,Z1355⟩,⟨Z2225,Z5821,Z2225,Z2225⟩,⟨Z3328,(R (R Z6782 u80 80) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z654,(R (R (R Z4751 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨Z1566,Z5278,Z1566,Z1566⟩,⟨Z2438,Z6100,Z2438,Z2438⟩,⟨Z3548,Z6895,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R Z7100 u99 99),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4843 u12 12) u76 76),Z941,Z941⟩,⟨Z1827,(R Z5509 u93 93),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6392,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4060,(R Z7403 u80 80),Z294⟩,⟨(R u7 Z1149 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u40 Z2056 40) u56 56),Z5674,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6616,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4540,Z7596,(R Z461 u12 12)⟩,⟨Z1384,(R Z5138 u84 84),Z1384,Z1384⟩,⟨Z2253,(R Z5868 u127 127),Z2253,Z2253⟩,⟨Z3385,(R Z6807 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4768 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1611,(R (R Z5339 u93 93) u127 127),Z1611,Z1611⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6138,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3594,(R Z6932 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7189 u80 80),(R u65 Z66 65)⟩,⟨Z981,(R (R Z4864 u12 12) u76 76),Z981,Z981⟩,⟨Z1894,(R Z5537 u93 93),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6434,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),(R (R Z7446 u80 80) u99 99),(R u71 Z319 71)⟩,⟨Z1235,(R Z5053 u127 127),Z1235,Z1235⟩,⟨Z2138,(R Z5742 u127 127),Z2138,Z2138⟩,⟨(R u121 Z3059 121),(R Z6716 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4651,(R Z7701 u88 88),(R Z514 u12 12)⟩,⟨Z1403,(R (R Z5177 u84 84) u127 127),Z1403,Z1403⟩,⟨(R Z2291 u76 76),(R Z5986 u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3447,Z6839,Z3447,Z3447⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4786 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5389 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),(R Z6206 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z6958,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3983 u12 12) u76 76),Z7254,(R Z163 u12 12)⟩,⟨Z1053,(R (R Z4884 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1931,(R (R Z5576 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u120 Z2857 120),(R Z6496 u88 88),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4247,Z7503,(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5079 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,Z5792,Z2189,Z2189⟩,⟨Z3231,Z6745,Z3231,Z3231⟩⟩,⟨⟨Z615,(R (R Z4734 u12 12) u76 76),(R Z7769 u99 99),Z615⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5221 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2345 u110 110),Z6028,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3506,(R Z6865 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4804 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R Z5426 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2602 116),Z6264,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3692,(R Z7002 u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z7078 u80 80),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R Z4829 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1764,(R Z5472 u127 127),Z1764,Z1764⟩,⟨(R u116 Z2695 116),(R Z6358 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z268,(R (R Z4024 u12 12) u76 76),Z7335,Z268⟩,⟨(R Z1127 u94 94),Z4922,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5637 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6568,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4423,Z7561,(R u65 Z418 65)⟩,⟨Z1362,(R Z5125 u84 84),Z1362,Z1362⟩,⟨(R Z2237 u99 99),(R Z5831 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3353,(R Z6789 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z683,(R (R (R Z4755 u12 12) u76 76) u84 84),Z683,Z683⟩,⟨Z1577,Z5292,Z1577,Z1577⟩,⟨(R Z2450 u127 127),(R Z6112 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3564,Z6901,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7112,(R u1 Z37 1)⟩,⟨Z961,(R (R Z4849 u12 12) u76 76),Z961,Z961⟩,⟨(R u40 Z1836 40),(R Z5515 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2758,(R Z6406 u88 88),Z2758,Z2758⟩⟩,⟨⟨Z298,Z4115,(R (R Z7412 u80 80) u88 88),Z298⟩,⟨(R u71 Z1172 71),(R Z4990 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z6630 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,Z4583,Z7608,Z476⟩,⟨Z1388,(R Z5151 u84 84),Z1388,Z1388⟩,⟨(R Z2264 u12 12),Z5960,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3413,Z6812,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4772 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1616 64),Z5354,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6168,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3608,(R Z6938 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7205,(R u65 Z70 65)⟩,⟨(R Z992 u52 52),(R (R Z4869 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1905,(R Z5546 u93 93),Z1905,Z1905⟩,⟨(R u126 Z2816 126),Z6448,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4176 u84 84),(R (R Z7461 u80 80) u99 99),(R u71 Z324 71)⟩,⟨(R u121 Z1265 121),(R (R Z5059 u84 84) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5759,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),(R Z6724 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z531,(R Z4671 u127 127),(R (R Z7715 u88 88) u99 99),Z531⟩,⟨Z1412,(R (R Z5189 u84 84) u127 127),Z1412,Z1412⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨Z3470,Z6844,Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R Z4790 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5401,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6224,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,Z6965,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z3994 u12 12) u76 76) u93 93),(R Z7265 u99 99),(R Z189 u76 76)⟩,⟨(R Z1073 u93 93),(R (R Z4890 u12 12) u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6506 u88 88) u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4299,(R Z7512 u88 88),(R u7 Z340 7)⟩,⟨Z1322,(R (R Z5088 u84 84) u93 93),Z1322,Z1322⟩,⟨Z2200,Z5797,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6750,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z623,(R (R Z4738 u12 12) u76 76),Z7791,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5234 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z6038,Z2402,Z2402⟩,⟨Z3519,Z6880,Z3519,Z3519⟩⟩,⟨⟨Z864,(R (R Z4809 u12 12) u76 76),Z864,Z864⟩,⟨Z1743,Z5431,Z1743,Z1743⟩,⟨Z2629,Z6280,Z2629,Z2629⟩,⟨Z3710,Z7037,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,Z7058,(R u1 Z6 1)⟩,⟨Z879,(R (R (R Z4816 u12 12) u76 76) u93 93),Z879,Z879⟩,⟨Z1752,Z5439,Z1752,Z1752⟩,⟨(R Z2637 u52 52),(R (R Z6308 u80 80) u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z194,(R (R Z4000 u12 12) u76 76),(R Z7295 u80 80),Z194⟩,⟨Z1079,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1079,Z1079⟩,⟨(R Z1975 u110 110),Z5601,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6522 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4328,Z7522,(R u71 Z361 71)⟩,⟨(R Z1339 u94 94),(R Z5096 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R Z5806 u127 127),Z2210,Z2210⟩,⟨Z3319,(R Z6757 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4743 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2412,Z6056,Z2412,Z2412⟩,⟨Z3528,Z6888,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z7087,(R u65 Z26 65)⟩,⟨(R Z916 u84 84),(R (R Z4834 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6370,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z287,(R (R Z4042 u12 12) u76 76),Z7359,Z287⟩,⟨(R u7 Z1137 7),Z4953,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5649 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R Z7584 u88 88),(R u65 Z428 65)⟩,⟨Z1372,(R Z5130 u84 84),Z1372,Z1372⟩,⟨Z2242,(R Z5842 u127 127),Z2242,Z2242⟩,⟨Z3373,Z6796,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1600 u93 93),(R Z5309 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u40 Z2459 40),Z6124,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3574,Z6919,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R Z7130 u99 99),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4857 u12 12) u76 76),Z969,Z969⟩,⟨(R u116 Z1864 116),(R Z5523 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2769,Z6416,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z310 7),(R Z4132 u84 84),(R (R Z7427 u80 80) u99 99),(R u7 Z310 7)⟩,⟨Z1193,(R Z5020 u127 127),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5698,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R Z6652 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4614,(R Z7639 u88 88),(R Z487 u76 76)⟩,⟨Z1393,(R Z5160 u84 84),Z1393,Z1393⟩,⟨Z2274,(R Z5970 u80 80),Z2274,Z2274⟩,⟨Z3427,(R Z6829 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4778 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5364,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6182,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z6948 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3895 u12 12) u76 76),(R Z7220 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1032,Z1032⟩,⟨Z1920,(R Z5557 u93 93),Z1920,Z1920⟩,⟨Z2842,Z6464,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4191,Z7491,(R u71 Z329 71)⟩,⟨(R Z1282 u93 93),(R Z5069 u84 84),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2171,(R Z5773 u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6735,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4691 u127 127),Z7737,(R Z543 u76 76)⟩,⟨Z1424,Z5196,Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6004 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4795 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1717,(R Z5417 u127 127),Z1717,Z1717⟩,⟨(R (R Z2584 u52 52) u58 58),Z6242,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3671,(R Z6982 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z7064,(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z4821 u12 12) u76 76) u93 93),Z895,Z895⟩,⟨Z1757,Z5446,Z1757,Z1757⟩,⟨(R u116 Z2646 116),(R Z6328 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4009 u12 12) u76 76),(R (R Z7300 u80 80) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4907 u84 84) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5623,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2949 121),Z6536,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4371 u93 93),Z7528,(R u1 Z392 1)⟩,⟨Z1347,(R (R Z5107 u84 84) u93 93),Z1347,Z1347⟩,⟨Z2219,(R Z5816 u127 127),Z2219,Z2219⟩,⟨Z3324,Z6769,Z3324,Z3324⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4747 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1558,Z5271,Z1558,Z1558⟩,⟨Z2429,(R Z6074 u99 99),Z2429,Z2429⟩,⟨Z3545,Z6892,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,(R Z7096 u88 88),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4839 u12 12) u76 76),Z926,Z926⟩,⟨Z1822,(R Z5502 u127 127),Z1822,Z1822⟩,⟨Z2719,Z6380,Z2719,Z2719⟩⟩,⟨⟨Z291,(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7399 u80 80),Z291⟩,⟨(R u7 Z1145 7),(R Z4966 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u40 Z2053 40) u56 56),Z5665,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4511 u127 127),Z7591,Z440⟩,⟨Z1378,(R Z5134 u84 84),Z1378,Z1378⟩,⟨Z2247,(R Z5852 u127 127),Z2247,Z2247⟩,⟨Z3380,Z6802,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),Z5321,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u64 Z2464 64),Z6132,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3589,Z6924,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R Z7173 u80 80),(R u65 Z63 65)⟩,⟨Z975,(R (R Z4861 u12 12) u76 76),Z975,Z975⟩,⟨Z1885,(R (R Z5531 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2803 126),(R Z6424 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4143 u84 84),(R (R (R Z7437 u80 80) u88 88) u99 99),(R u7 Z316 7)⟩,⟨(R Z1206 u56 56),Z5037,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z5720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z6708,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z491,Z4636,(R Z7693 u88 88),Z491⟩,⟨Z1398,(R Z5170 u84 84),Z1398,Z1398⟩,⟨Z2282,Z5978,Z2282,Z2282⟩,⟨Z3443,(R Z6833 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z768,(R (R (R Z4783 u12 12) u76 76) u127 127),Z768,Z768⟩,⟨(R u1 Z1663 1),Z5384,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z6192 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,(R Z6952 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3976 u12 12) u76 76),Z7249,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R (R Z4881 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1924,(R Z5562 u93 93),Z1924,Z1924⟩,⟨(R u120 Z2852 120),Z6484,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,Z7497,(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5075 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2186,(R Z5788 u127 127),Z2186,Z2186⟩,⟨(R u64 Z3219 64),(R Z6741 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z603,(R Z4731 u127 127),(R Z7750 u99 99),Z603⟩,⟨(R Z1442 u84 84),(R Z5208 u93 93),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2336,Z6016,Z2336,Z2336⟩,⟨Z3501,Z6859,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4800 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5422 u93 93),Z1729,Z1729⟩,⟨(R u116 Z2590 116),(R Z6252 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,(R Z6986 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7073 u80 80),(R u1 Z18 1)⟩,⟨Z908,(R (R Z4826 u12 12) u76 76),Z908,Z908⟩,⟨Z1761,Z5450,Z1761,Z1761⟩,⟨(R Z2665 u99 99),Z6352,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4019 u12 12) u76 76),Z7316,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4915 u84 84),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1992 7),Z5632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6548,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4415 u93 93),Z7542,(R u1 Z404 1)⟩,⟨Z1358,(R Z5115 u84 84),Z1358,Z1358⟩,⟨Z2228,(R Z5822 u127 127),Z2228,Z2228⟩,⟨Z3339,(R Z6783 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z657,(R (R (R Z4752 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨Z1568,Z5279,Z1568,Z1568⟩,⟨Z2440,Z6104,Z2440,Z2440⟩,⟨Z3550,Z6897,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7101,(R u65 Z34 65)⟩,⟨Z942,(R (R Z4845 u12 12) u76 76),Z942,Z942⟩,⟨(R u40 Z1829 40),(R Z5512 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6400,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4064,(R (R Z7404 u80 80) u99 99),Z295⟩,⟨(R u71 Z1167 71),Z4979,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨Z3018,Z6618,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),Z4547,Z7599,(R Z462 u12 12)⟩,⟨Z1385,(R Z5142 u84 84),Z1385,Z1385⟩,⟨Z2254,(R Z5871 u127 127),Z2254,Z2254⟩,⟨Z3386,Z6808,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4769 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1612,Z5345,Z1612,Z1612⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6142 u99 99),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3595,(R Z6934 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R (R Z7195 u80 80) u99 99),(R u65 Z67 65)⟩,⟨Z982,(R (R Z4866 u12 12) u76 76),Z982,Z982⟩,⟨Z1897,(R (R Z5541 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6436,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R Z7449 u80 80),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R Z5056 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z5746 u127 127),Z2140,Z2140⟩,⟨(R u121 Z3060 121),Z6717,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4654,(R (R Z7705 u88 88) u99 99),(R Z515 u12 12)⟩,⟨Z1405,(R Z5181 u84 84),Z1405,Z1405⟩,⟨(R Z2292 u76 76),(R Z5988 u88 88),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3449,Z6840,Z3449,Z3449⟩⟩,⟨⟨Z782,(R (R Z4787 u12 12) u76 76),Z782,Z782⟩,⟨(R u1 Z1675 1),Z5395,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),(R Z6208 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6961,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3986 u12 12) u76 76),(R Z7258 u99 99),Z164⟩,⟨Z1056,(R (R Z4885 u12 12) u76 76),Z1056,Z1056⟩,⟨(R u40 Z1937 40),(R (R Z5580 u93 93) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 Z2858 120),(R Z6498 u88 88),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4252 u127 127),Z7506,(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5081 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6747,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z618,(R (R Z4735 u12 12) u76 76),Z7772,Z618⟩,⟨Z1458,(R Z5222 u93 93),Z1458,Z1458⟩,⟨(R Z2346 u110 110),Z6030,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3509,(R Z6866 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4805 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z5427 u93 93),Z1739,Z1739⟩,⟨Z2611,(R Z6266 u99 99),Z2611,Z2611⟩,⟨Z3696,(R Z7009 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z7082,(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R (R Z4830 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6360 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z269,(R (R Z4026 u12 12) u76 76),(R Z7336 u99 99),Z269⟩,⟨(R (R Z1128 u88 88) u94 94),Z4929,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u7 Z1997 7),(R Z5642 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6570,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,Z7568,(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5126 u84 84) u127 127),Z1363,Z1363⟩,⟨Z2238,Z5833,Z2238,Z2238⟩,⟨Z3355,(R Z6790 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1578,(R Z5297 u127 127),Z1578,Z1578⟩,⟨(R Z2451 u127 127),Z6114,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,Z6904,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7122 u88 88),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z4850 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5516 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2761,(R Z6408 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z302 7),(R Z4120 u127 127),(R Z7413 u80 80),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z4998,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R Z5686 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R Z6632 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z483,Z4590,(R Z7614 u99 99),Z483⟩,⟨Z1389,(R Z5155 u84 84),Z1389,Z1389⟩,⟨Z2269,Z5962,Z2269,Z2269⟩,⟨Z3415,Z6814,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4774 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1623,Z5358,Z1623,Z1623⟩,⟨Z2507,Z6172,Z2507,Z2507⟩,⟨Z3609,(R (R Z6939 u80 80) u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7206,(R u65 Z71 65)⟩,⟨(R Z994 u52 52),(R (R Z4870 u12 12) u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1908,(R Z5549 u93 93),Z1908,Z1908⟩,⟨(R u126 Z2818 126),(R Z6450 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4183 u84 84),(R Z7464 u80 80),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5060 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5760 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z6731,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z535,Z4679,(R Z7727 u88 88),Z535⟩,⟨(R Z1415 u12 12),(R (R Z5192 u84 84) u127 127),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2310,Z5996,Z2310,Z2310⟩,⟨Z3471,Z6845,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4791 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5402 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z6232,Z2556,Z2556⟩,⟨Z3661,Z6972,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7272 u99 99),(R Z190 u84 84)⟩,⟨(R Z1074 u93 93),(R (R Z4892 u12 12) u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1960,Z5593,Z1960,Z1960⟩,⟨(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R Z6508 u88 88) u99 99),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4307,(R Z7513 u88 88),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1328,(R Z5089 u84 84),Z1328,Z1328⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6751,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z625,(R (R Z4739 u12 12) u76 76),(R Z7799 u99 99),Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z5235,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3521,Z6884,Z3521,Z3521⟩⟩,⟨⟨Z866,(R (R Z4811 u12 12) u76 76),Z866,Z866⟩,⟨Z1744,Z5434,Z1744,Z1744⟩,⟨Z2632,Z6284,Z2632,Z2632⟩,⟨Z3712,Z7039,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38540 ok38540)
