import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s14248 : Store4 := (node (node (node (node (node (lf 155653) (lf 11732417495893935505438) (lf 2023651) (lf 1130514567479771162)) (node (lf 10403111059) (lf 15638077641) (lf 3244303) (lf 1103509465611436106)) (node (lf 1581215) (lf 9002984002601856041108) (lf 102265050841116) (lf 8191291192222633558024)) (node (lf 103915728511141) (lf 15101272273) (lf 123159932829786) (lf 8560145025396877279270))) (node (node (lf 13221568645) (lf 14161584323) (lf 141303956299961) (lf 1103478676869480486)) (node (lf 1515671) (lf 5033730061) (lf 3522869) (lf 7231790284410349322248)) (node (lf 15235080355) (lf 16711885013) (lf 123156845821996) (lf 8781623037976501747732)) (node (lf 4228243495) (lf 128108474425541) (lf 1130494775062216712) (lf 7674728336952530599984))) (node (node (lf 94567664820356) (lf 125907571875973) (lf 2056381) (lf 1130514568553513002)) (node (lf 10404369013426501148690) (lf 1958095) (lf 3473755) (lf 7010510420318724866056)) (node (lf 15436464295) (lf 6510321755) (lf 123158724870216) (lf 7010555471708161441828)) (node (lf 106114751783085) (lf 7047274569) (lf 1103472078054785036) (lf 972891881070067792))) (node (node (lf 5436219409) (lf 1646665) (lf 17249018081) (lf 138001461477438)) (node (lf 8117414155484147122316) (lf 14295916739) (lf 3252619) (lf 936849886690279432)) (node (lf 837765199746654370) (lf 6510338139) (lf 123157785346106) (lf 8560289139485441769508)) (node (lf 16644571321) (lf 15906676909) (lf 1130514567077117972) (lf 8560226106682844512324)))) (node (node (node (lf 1597573) (lf 105565935485086) (lf 2056403) (lf 1103473179177041956)) (node (lf 5704491029) (lf 114912455598217) (lf 3227927) (lf 1103509466014089296)) (node (lf 1843357) (lf 1777753) (lf 119857237147676) (lf 8781695088973470040072)) (node (lf 6936768500368374268044) (lf 843875) (lf 136354475212896) (lf 8560262118987189125158))) (node (node (lf 11074183301) (lf 1859779) (lf 136904835801273) (lf 1103489671985922086)) (node (lf 1777813) (lf 6376005711) (lf 3350935) (lf 7674539163777948139528)) (node (lf 6778363941) (lf 16711885001) (lf 123157785346106) (lf 828753601236353050)) (node (lf 11879702695) (lf 9003056068993060733092) (lf 134702523547656) (lf 8560226095687728234544))) (node (node (lf 1433745) (lf 1026930679425286276) (lf 2105533) (lf 134702523875376)) (node (lf 981871590655615122) (lf 12396644407632502259728) (lf 3490145) (lf 8560036922513145774088)) (node (lf 7046750245) (lf 794717) (lf 126458467762266) (lf 8781442902787499622436)) (node (lf 97318457409680) (lf 136904835916005) (lf 1103478675124649996) (lf 999917876880851032))) (node (node (lf 14026940557) (lf 57730333745221) (lf 3318163) (lf 138003608961118)) (node (lf 4228112407) (lf 51133264076869) (lf 3219847) (lf 7231979435594699227144)) (node (lf 102266259726498) (lf 123710025195727) (lf 125357211287616) (lf 7010555472807673069606)) (node (lf 105015911211163) (lf 16040902830) (lf 1130500273559961622) (lf 8781623064364780814404)))) (node (node (node (lf 106663500726404) (lf 21475369022) (lf 1728691) (lf 134702523777060)) (node (lf 10537312389) (lf 6107521091) (lf 3227943) (lf 1103509466953613406)) (node (lf 1335331) (lf 6510288969) (lf 105564659515436) (lf 936849886958714892)) (node (lf 8707709974640019669132) (lf 15504007363) (lf 1103458883646619656) (lf 7674728333653995716650))) (node (node (lf 1188989885118226436) (lf 5704851525) (lf 9187586568371679461560) (lf 1103509463195516966)) (node (lf 1777801) (lf 7449862223) (lf 3547567) (lf 7010501413119470108680)) (node (lf 94569074278532) (lf 12765570287955625000986) (lf 136351925076026) (lf 7674728324857902694426)) (node (lf 12819226795) (lf 61029942616103) (lf 1130514566271811592) (lf 936853188446388286))) (node (node (lf 1695919) (lf 13893181635) (lf 1941725) (lf 1130514568956166192)) (node (lf 1286173) (lf 114912791167120) (lf 3457381) (lf 7010555456314998652936)) (node (lf 3288637449) (lf 761885) (lf 1867876) (lf 999900283352629284)) (node (lf 483379) (lf 136355080093924) (lf 1130514566540247052) (lf 7969876249829001691198))) (node (node (lf 1450129) (lf 48933703852041) (lf 3211529) (lf 1130514569895690302)) (node (lf 1564831) (lf 12544200348022960848916) (lf 3441021) (lf 7453367386077380771848)) (node (lf 26941055082509) (lf 123160269275294) (lf 136352864600136) (lf 855785095410728998)) (node (lf 9224218816401005428890) (lf 811091) (lf 1130534358420930582) (lf 8560289168072744091736)))) (node (node (node (lf 1409392645) (lf 12953526449) (lf 2007253) (lf 1130525563267301412)) (node (lf 152834129715218) (lf 14631395522) (lf 3309873) (lf 7453115184498247565320)) (node (lf 12013838499) (lf 136904298930389) (lf 8412580083304722071596) (lf 828753600833699860)) (node (lf 7449485359) (lf 1603338648727339044) (lf 1130488177992351752) (lf 1044936280431722544))) (node (node (lf 9887652997286160605188) (lf 125907571876035) (lf 3113052) (lf 1103478677137915946)) (node (lf 50029725442067) (lf 16040730831) (lf 3490133) (lf 8560027915313891016712)) (node (lf 1324114368627269666) (lf 9224371956933029675162) (lf 125357211287616) (lf 7969741127546529169444)) (node (lf 16040583343) (lf 9076870068535266394278) (lf 1130525561388253192) (lf 972885284000301124))) (node (node (lf 3288473613) (lf 126457663258818) (lf 7449862207) (lf 1103509463866605616)) (node (lf 86322065875085) (lf 1728595) (lf 3457387) (lf 8191147077034557440008)) (node (lf 1400875) (lf 15101305045) (lf 8043681238323460374586) (lf 8560145024297365651492)) (node (lf 20669939732) (lf 199018987405386) (lf 1130494775867523092) (lf 7674755369545411149892))) (node (node (lf 1543675923) (lf 14564270277) (lf 3195149) (lf 1103509465208782916)) (node (lf 14966841503) (lf 119311307415701) (lf 3359103) (lf 8560172030501967134728)) (node (lf 97318390292621) (lf 12986944728738600517712) (lf 9150611997831264501844) (lf 972878685722574886)) (node (lf 12953559213) (lf 2023669) (lf 1130500273828397082) (lf 12953559213))))) (node (node (node (node (lf 1161964990027153412) (lf 105565935583406) (lf 2023635) (lf 1130517866014703642)) (node (lf 14161240211) (lf 14027399305) (lf 3260687) (lf 1130531063375659082)) (node (lf 1843359) (lf 9003002018649834291348) (lf 105563585773596) (lf 8560226073697495678984)) (node (lf 97318390243469) (lf 9445746397716005191888) (lf 126458467762266) (lf 7674728331454972461094))) (node (node (lf 10000375941) (lf 15235326147) (lf 136905775456441) (lf 1130500274633703462)) (node (lf 1777815) (lf 5436383245) (lf 3522875) (lf 8559955857719852957704)) (node (lf 8338730055520019054755) (lf 136904298930377) (lf 125355869110316) (lf 828753600967917590)) (node (lf 7449468967) (lf 128108474179749) (lf 1130496974085505032) (lf 7969876242132420296752))) (node (node (lf 94568470151309) (lf 125908377182341) (lf 2105589) (lf 1130517867088445482)) (node (lf 102814874558611) (lf 16040845519) (lf 3490139) (lf 7231871349203642138632)) (node (lf 126455515504802) (lf 6241869909) (lf 125357748158536) (lf 7969786163542802956324)) (node (lf 106114751766673) (lf 8121032805) (lf 1103473177566429196) (lf 999913478834339920))) (node (node (lf 9731940489) (lf 48933703852101) (lf 17249018049) (lf 134703329247300)) (node (lf 1302559) (lf 14295916691) (lf 3408249) (lf 972878683709308936)) (node (lf 95669055742114) (lf 6510338139) (lf 109964048269376) (lf 8781695104366632828964)) (node (lf 34638576050203) (lf 1957999) (lf 1130525562193559572) (lf 8781587035567761784900)))) (node (node (node (lf 1335443) (lf 105015844126878) (lf 2056371) (lf 1130494776941264932)) (node (lf 10182981046450943836164) (lf 128106595131529) (lf 3277079) (lf 1130534362313244752)) (node (lf 1843345) (lf 6510288981) (lf 123155772080156) (lf 828753600296828940)) (node (lf 8707709976289488486564) (lf 15504023779) (lf 126459138850916) (lf 8781695105466144456742))) (node (node (lf 13221666949) (lf 14161633475) (lf 9445854497302812360920) (lf 1130514568285077542)) (node (lf 12416360585) (lf 7449747535) (lf 3408193) (lf 6125057697579801018376)) (node (lf 827429) (lf 1794139) (lf 125356808634426) (lf 7010555466210603302938)) (node (lf 12819243183) (lf 9003074083391570215076) (lf 138001058430984) (lf 8191327243009885143088))) (node (node (lf 1695889) (lf 8412670170696942895236) (lf 2007277) (lf 138001058758704)) (node (lf 981886983952629915) (lf 123709085573321) (lf 3514795) (lf 8781397851398063046664)) (node (lf 3288653833) (lf 6510321693) (lf 1785946) (lf 855785095276511268)) (node (lf 105564995960976) (lf 128108608659657) (lf 1130500272888872972) (lf 1044953873154637912))) (node (node (lf 1187977) (lf 48933166948361) (lf 3449251) (lf 134705745166440)) (node (lf 6375858207) (lf 48933972254741) (lf 3375485) (lf 7969849198544423469064)) (node (lf 1417261) (lf 123160269373646) (lf 116561655005256) (lf 7969786164642314584102)) (node (lf 9224227824150620029098) (lf 16040706222) (lf 1130514567211335702) (lf 8560262138778398425162)))) (node (node (node (lf 872488965) (lf 21475369008) (lf 9224480056518695862450) (lf 138001058660388)) (node (lf 14295474325) (lf 745547) (lf 3195179) (lf 1130534363252768862)) (node (lf 2886000675) (lf 8120967257) (lf 125355869110316) (lf 1044936278015803404)) (node (lf 8707709976289488437388) (lf 15504007331) (lf 1130480481410842632) (lf 7969876238833885413418))) (node (node (lf 13490004101) (lf 6778593349) (lf 9445854496202495295672) (lf 1130531060959739942)) (node (lf 1777849) (lf 14027448523) (lf 3342673) (lf 7231862342004387381256)) (node (lf 125355869642914) (lf 12765570287955624935450) (lf 116561118134336) (lf 8560262112390119358490)) (node (lf 16040452267) (lf 16040927463) (lf 1103496267042521096) (lf 972881985465417790))) (node (node (lf 113261375897744) (lf 15503794371) (lf 1941693) (lf 1103496269726875696)) (node (lf 15944730714125) (lf 123159329751184) (lf 3506533) (lf 7231916385199915925512)) (node (lf 7046832165) (lf 15101305051) (lf 1884262) (lf 1044936279626416164)) (node (lf 12550824099) (lf 128108541542600) (lf 1130517865075179532) (lf 8560199081786545356862))) (node (node (lf 1712273) (lf 57729796874249) (lf 3227913) (lf 1130517868430622782)) (node (lf 1826975) (lf 12544200349672429617172) (lf 3473789) (lf 7674728314962298044424)) (node (lf 1351106279510458404) (lf 122610177917086) (lf 8412724220483030745172) (lf 882806693175001126)) (node (lf 12953559227) (lf 811059) (lf 1130493676758532122) (lf 12953559227)))) (node (node (node (lf 4630683653) (lf 9445602264933595545776) (lf 16712130791) (lf 1103509463061299236)) (node (lf 10604437650) (lf 119860593516738) (lf 3375413) (lf 7674476113383164837896)) (node (lf 15235063971) (lf 15101272277) (lf 109962706092076) (lf 8560036929110215540756)) (node (lf 3154468903) (lf 13134550210374361710628) (lf 1103472077786349576) (lf 7453340386469849055280))) (node (node (lf 95118293049477) (lf 125908377182403) (lf 2105595) (lf 1130500274902138922)) (node (lf 50031738724379) (lf 1695947) (lf 3359063) (lf 8781388844198808289288)) (node (lf 11678310562) (lf 9224371956933029609626) (lf 126456722931776) (lf 8560036937906308562980)) (node (lf 1450033) (lf 1908841) (lf 1103509461182251016) (lf 1044942878038360132))) (node (node (lf 5435957261) (lf 15436677314) (lf 25636487262) (lf 1130531061630828592)) (node (lf 10537312397) (lf 696403) (lf 3285391) (lf 8560081958509419560968)) (node (lf 10994520702001000833058) (lf 15101304989) (lf 116560715481146) (lf 8191291207615796346916)) (node (lf 169328146415636) (lf 199018987405354) (lf 1130496974890811412) (lf 7969903274725300846660))) (node (node (lf 1812111379) (lf 15638012101) (lf 3244301) (lf 1130534361507938372)) (node (lf 1302685) (lf 121510330671253) (lf 3383707) (lf 8781532959386884407304)) (node (lf 103915460059301) (lf 1585320401457348696) (lf 126458065109076) (lf 999900283486847014)) (node (lf 12684992669) (lf 2007267) (lf 134702523695130) (lf 12684992669))))) (node (node (node (node (lf 1204357) (lf 105565935583390) (lf 2023603) (lf 1130525562596212762)) (node (lf 7748434236364146507923) (lf 15638143177) (lf 3293455) (lf 1130534361910591562)) (node (lf 1286289) (lf 6376071191) (lf 1277980) (lf 8191327221019652587528)) (node (lf 103915728511117) (lf 6913040483) (lf 125359358771296) (lf 7969876236634862157862))) (node (node (lf 11074117765) (lf 1663171) (lf 141303956185273) (lf 138001058676774)) (node (lf 1220745) (lf 1695823) (lf 3244351) (lf 7231799291609604079624)) (node (lf 1351717) (lf 15101272265) (lf 9150611975841031946284) (lf 936849887629803542)) (node (lf 7449600047) (lf 9003074085041039229124) (lf 1103478674856214536) (lf 7969930285327948841008))) (node (node (lf 1216014783430770704) (lf 1026937276696404162) (lf 2105581) (lf 1130525563669954602)) (node (lf 120409073885339) (lf 1712209) (lf 3318163) (lf 7969741112153366380552)) (node (lf 3288653861) (lf 761947) (lf 1638472) (lf 8191147092427720228900)) (node (lf 864788446912544912) (lf 7047258185) (lf 1130494775330652172) (lf 1044949475108126800))) (node (node (lf 1187981) (lf 57729796874309) (lf 3195139) (lf 138002266783818)) (node (lf 4228112411) (lf 14698569875) (lf 3449251) (lf 999900281473581064)) (node (lf 102266259734699) (lf 794719) (lf 116561118134336) (lf 828755801064947750)) (node (lf 1414164371814629418) (lf 909415) (lf 1130534358286712852) (lf 8191327254005001420868)))) (node (node (node (lf 1597587) (lf 1581121) (lf 1859795) (lf 1103478676735262756)) (node (lf 10537312403) (lf 8560262142083443753096) (lf 3195163) (lf 1103509466550960216)) (node (lf 1843393) (lf 5973385289) (lf 136349911810076) (lf 882806691430170636)) (node (lf 8707655931444491223180) (lf 15369789635) (lf 136354743648356) (lf 936849888971980842))) (node (node (lf 13221798021) (lf 15235375299) (lf 9445854497302812360888) (lf 1103496269055787046)) (node (lf 14563844233) (lf 6375989323) (lf 3440961) (lf 6493992579054663139336)) (node (lf 125905692565667) (lf 52232909840411) (lf 126456320278586) (lf 936849887898239002)) (node (lf 16040468655) (lf 9003074085041038983332) (lf 1130507969201946632) (lf 8560262124484747264048))) (node (node (lf 1433759) (lf 1026937276495052932) (lf 2007261) (lf 1130507971886301232)) (node (lf 981886983818403986) (lf 123159329751240) (lf 3375461) (lf 7231889363602151653384)) (node (lf 7046832167) (lf 761941) (lf 126458870415456) (lf 936849888569327652)) (node (lf 105564995944592) (lf 136904835915977) (lf 134702523580428) (lf 1071975470918910040))) (node (node (lf 11879456905) (lf 57729259970569) (lf 3383707) (lf 138004280049768)) (node (lf 1302683) (lf 12544200349672429731908) (lf 3391869) (lf 8191210127429340741640)) (node (lf 26941055131685) (lf 123160269373598) (lf 8265123239698251857992) (lf 8191147093527231856678)) (node (lf 9224227824150620029082) (lf 131407076245678) (lf 1130525562327777302) (lf 8191327260602071187536)))) (node (node (node (lf 1409359877) (lf 12953575609) (lf 2040053) (lf 1103492970386636836)) (node (lf 14295408773) (lf 13826089154) (lf 3244331) (lf 1103512766159634536)) (node (lf 11208532131) (lf 8120901705) (lf 1409068) (lf 8191327223218675843084)) (node (lf 3288719399) (lf 1876069) (lf 1130484879457419272) (lf 936849889374634032))) (node (node (lf 109960827576452) (lf 6778691653) (lf 2056411) (lf 1103512761730449446)) (node (lf 972878684649324680) (lf 1712335) (lf 3375445) (lf 7969732104954111623176)) (node (lf 125355399856260) (lf 12765561280206010400794) (lf 119859653066816) (lf 6494001601647080685604)) (node (lf 12819226791) (lf 15638257831) (lf 1130517864806744072) (lf 909834889216999492))) (node (node (lf 1187857) (lf 15503843529) (lf 1810621) (lf 1130517867491098672)) (node (lf 10537361557) (lf 1008921229322158224) (lf 3539301) (lf 7674638242969750470664)) (node (lf 7046733833) (lf 14832853205) (lf 2031736) (lf 1071957877390688292)) (node (lf 12550824083) (lf 136355080077512) (lf 1130525561656688652) (lf 8560289153779092930622))) (node (node (lf 14027202705) (lf 57730333745161) (lf 3326217) (lf 1130525565012131902)) (node (lf 10671579287) (lf 119311307530437) (lf 3506557) (lf 7969876220142187741192)) (node (lf 1351106279510409228) (lf 1843297) (lf 123159530176596) (lf 909828290939273254)) (node (lf 12685107373) (lf 679987) (lf 1130494776270176282) (lf 12685107373)))) (node (node (node (lf 9463472261) (lf 1614019) (lf 25233924200) (lf 1130534359360454692)) (node (lf 1237141) (lf 5436432453) (lf 3424565) (lf 6124985639985762959368)) (node (lf 11476983971) (lf 136903762026697) (lf 116559775957036) (lf 8560081965106489327636)) (node (lf 4228243499) (lf 1603336999258325028) (lf 1130493675550572552) (lf 8191210149419573297200))) (node (node (lf 774704907479523460) (lf 125908377215173) (lf 2056429) (lf 138001058709546)) (node (lf 10404224882845128286226) (lf 14966972619) (lf 3359067) (lf 6494001586253917896712)) (node (lf 126455515504802) (lf 9224362949183415074970) (lf 1572928) (lf 8781397866791225835556)) (node (lf 4362477613) (lf 7047274597) (lf 1130534357481406472) (lf 936859785516154954))) (node (node (lf 3288473609) (lf 15436726472) (lf 25636487230) (lf 1130534360165761072)) (node (lf 12684861581) (lf 745555) (lf 3482023) (lf 8781442887394336833544)) (node (lf 102816082665643) (lf 14832803997) (lf 8265123232001670463546) (lf 8191327236412815376420)) (node (lf 20669825044) (lf 199018987208746) (lf 134702523645972) (lf 7969930296323065118788))) (node (node (lf 1812127763) (lf 13490495625) (lf 3162383) (lf 1130517869235929162)) (node (lf 12953313437) (lf 9003002018649834406084) (lf 3408255) (lf 7674755336560062316552)) (node (lf 95119232770189) (lf 1585320401323098192) (lf 136353669906516) (lf 1044936279760633894)) (node (lf 1564735) (lf 2007219) (lf 138001058578458) (lf 1564735))))) (node (node (node (node (lf 1335429) (lf 864796144299262110) (lf 2056419) (lf 1130534358689366042)) (node (lf 1220629) (lf 15638012041) (lf 3195157) (lf 1130525566220091472)) (node (lf 1581213) (lf 188022797303890) (lf 116558702215196) (lf 8560262102494514708488)) (node (lf 130304007577741) (lf 827491) (lf 9150612004428334268512) (lf 7969930279830390702118))) (node (node (lf 13221601413) (lf 1728707) (lf 141303956054201) (lf 1130507971215212582)) (node (lf 1515669) (lf 5436465227) (lf 3309887) (lf 7231817306008113594376)) (node (lf 368677) (lf 16711950553) (lf 119859250413626) (lf 1071957876451164182)) (node (lf 11879702699) (lf 9003074085041039229092) (lf 1130500272620437512) (lf 8191291214212866113584))) (node (node (lf 1302673) (lf 954873085387358340) (lf 2105565) (lf 1130534359763107882)) (node (lf 837756402579759250) (lf 6510223433) (lf 3408225) (lf 8191102041038283653128)) (node (lf 2617548809) (lf 6510321749) (lf 1736788) (lf 8560081973902582349860)) (node (lf 105564995961004) (lf 8121032777) (lf 1130496974353940492) (lf 1071971072872398928))) (node (node (lf 11879456909) (lf 44535120437257) (lf 3285391) (lf 134704671424600)) (node (lf 6375596059) (lf 46734814781461) (lf 3187075) (lf 1044936277747367944)) (node (lf 102266125508770) (lf 778331) (lf 123158187999296) (lf 828759099599880230)) (node (lf 105016045559979) (lf 16040902862) (lf 1130496975025029142) (lf 8560262135479863541828)))) (node (node (node (lf 1597603) (lf 175926223028272) (lf 1859763) (lf 1130500274499485732)) (node (lf 14295408787) (lf 1663051) (lf 3162407) (lf 1130534362850115672)) (node (lf 1008911880251736208) (lf 8120901717) (lf 102266124582956) (lf 909828289194442764)) (node (lf 8707709976289488486540) (lf 15369789603) (lf 136354877866086) (lf 972878685991010346))) (node (node (lf 4899086345) (lf 1613893) (lf 9445854497302812229816) (lf 1130525563401519142)) (node (lf 1515657) (lf 7449731147) (lf 3522881) (lf 828752500516749320)) (node (lf 125905692565637) (lf 12765570287955625001034) (lf 1523770) (lf 8560145018799807512602)) (node (lf 11745452199) (lf 1892455) (lf 1103489669972656136) (lf 8781695110963702595632))) (node (node (lf 1695903) (lf 1026937276696404100) (lf 2007229) (lf 1103489672657010736)) (node (lf 981886983952621714) (lf 1008921229322158224) (lf 3424613) (lf 828759097586614280)) (node (lf 7046750217) (lf 6241820701) (lf 1835104) (lf 972878685588357156)) (node (lf 1466419) (lf 136904835899593) (lf 1130507969470382092) (lf 1071978769453793374))) (node (node (lf 14026940553) (lf 57730333810761) (lf 3178761) (lf 138004682702958)) (node (lf 1302679) (lf 12544200349672429731860) (lf 3416479) (lf 8560145008904202862600)) (node (lf 26941055131661) (lf 1008928926708908190) (lf 125357748158536) (lf 8560081975002093977638)) (node (lf 9224227824150619963546) (lf 131407076245678) (lf 1103509462121775126) (lf 8560262142076933308496)))) (node (node (node (lf 4630585349) (lf 12953575601) (lf 2007269) (lf 1103496268921569316)) (node (lf 954848892909928580) (lf 14631420107) (lf 3457325) (lf 1130534363923857512)) (node (lf 11476967587) (lf 123709622493385) (lf 8043618180232095678508) (lf 6494001592850987663380)) (node (lf 4228259887) (lf 1603338648727339076) (lf 1130485978969063432) (lf 972878686393663536))) (node (node (lf 3020136461) (lf 117111478853827) (lf 2056379) (lf 1130534359494672422)) (node (lf 1269787) (lf 14966989007) (lf 3391829) (lf 8191093033839028895752)) (node (lf 125355869642884) (lf 9224371956933029675210) (lf 123158187999296) (lf 828753601907441700)) (node (lf 16040452263) (lf 16040911015) (lf 1103500665089097736) (lf 936856486981271620))) (node (node (lf 1140957193) (lf 13826064578) (lf 9445858999802391134396) (lf 1130525564072607792)) (node (lf 10537361549) (lf 123159329702032) (lf 3359083) (lf 7969786148149640167432)) (node (lf 7046832137) (lf 14832853149) (lf 8043645209526441345082) (lf 8191210142822503530532)) (node (lf 20669939748) (lf 7449698347) (lf 1130534357749841932) (lf 8781695118660283990078))) (node (node (lf 1204243) (lf 14027399365) (lf 3178765) (lf 1130534361105285182)) (node (lf 12819095707) (lf 121510330785989) (lf 3539325) (lf 8191237149027105013768)) (node (lf 97318390292645) (lf 53332690018385) (lf 125358553464916) (lf 936849888703545382)) (node (lf 12685107357) (lf 203416228479026) (lf 1130496975293464602) (lf 12685107357)))) (node (node (node (lf 11074084997) (lf 13624713411) (lf 25233924184) (lf 1130496976098770982)) (node (lf 1237129) (lf 5436432397) (lf 3473717) (lf 6493920521460625080328)) (node (lf 12013854883) (lf 14564368585) (lf 8412724198492798189612) (lf 936849887495585812)) (node (lf 7449468971) (lf 1603338648727093284) (lf 1103473177297993736) (lf 8560145030894435418160))) (node (node (lf 85771571798148) (lf 117111478853765) (lf 2056413) (lf 1130507971483648042)) (node (lf 10404369013426501156891) (lf 1827023) (lf 3440987) (lf 828753600028393480)) (node (lf 15436406946) (lf 1810525) (lf 136352327729216) (lf 828759099465662500)) (node (lf 11215908654132681342992) (lf 8121032807) (lf 1130488178260787212) (lf 972888582535184458))) (node (node (lf 5435957257) (lf 15436726466) (lf 25636356158) (lf 134702926594110)) (node (lf 14832345229) (lf 14698586323) (lf 3359091) (lf 882806691161735176)) (node (lf 102815948431523) (lf 1826911) (lf 119859250413626) (lf 8560262117887677497380)) (node (lf 16711688377) (lf 199018181902378) (lf 138001058529300) (lf 8191291225207982391364))) (node (node (lf 10403094675) (lf 14564335817) (lf 3211535) (lf 1130525565817438282)) (node (lf 15100797085) (lf 9003002018649834406036) (lf 3539327) (lf 7969930263337716285448)) (node (lf 130303739125901) (lf 15101321425) (lf 8412724223781565628506) (lf 1071957877524906022)) (node (lf 4362592315) (lf 2056439) (lf 1130507970409906202) (lf 4362592315))))))
set_option maxRecDepth 524288 in
private def p14248 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6dc32b814b0c5d20b603e884081ff10dc43b80fe8c330edc028832d086a0a5c30c45cb80ba015c2e54619836e06b4253c651029618aa1f7c8450ca1038e220843d086e05940b48053022e038a1dbc2c107d500060008030833f06e410540ff82d218bc08b81470c31038e0348192817706cc1f5407d809a013c076807d00be02ec301885707d6129a05dc04f009a03cc42a83eb0176038c33f83d70d25038e05d804f10aa03c407184590c25038e4168437086a038c026804f00fa017c1f580ef0be21a2c18283650d1e0e042ae40e38176013402783eb10aa03c40f186130ced02ee026804f01760fac07980f110ee227203ec0bb009e013421a807d05360edc253407d817621dc071804f009a20b407780f101e6067c1f7804508fe13a424683b7086a0a6c44e889901fe01f406081e30c2522662f888990ced227631f889b8c8a1164323489980fa078c060482d817621dc21a80f101e620c4416861d0536218c44ac3d708b219fa431c693065a20ba0cfc863033a067c1db867690c721dc31f83b7090917de24285f687df013c026843507d60ac41f78200905f10d44174831886a19d414d832d0ce120b6431832d0c89184e1eb86708bef18fc0cf8676898b011c02681c8894f02ec43b80ed092321b43034485833a129a106c3b30cb5068e10681a3034a189a106c637034219da100c29b0cfd03fe1eb85ea81771314106882d034203b4071804f0296051c05d88470bfa17e42f9888b092208042fb40bb828e052c07980bb112a19a410c86568177013441881e3090a184c10c853501760d8c28180ff0a6d184e31e888b0c2520c621a843706ce149a416c4c5105a052c330864d04322262416c04d10590836418820d098a01340a5882d1133011c02681cb0c99225e21a829a90630834262883101e62256023804d0296072c32b484781e61812418c36709491316026804f1062131229ac4350a6920c6079862f009a20b422c86268c3b013c02683ea8c1f191c445861c87df013c02682af0d260ede1db83ee8bb30f5c33f44c587d618da066c013002a171406685d8894f069432342b1856220c2252c435086e07fc293449180aa015c2df821903060732242c4370c1e211c31d42018226121410081e308b2223c3034485894a129c27084c50922121409c8045075e0ac43ff88309127224c303488b822e222a449c1e30c8d224608b818e82f310dc0bc8164911f06b41f5488d804a05f408b8130911710dc0bb816688f7015c01c803108e611ea444c1e302b5081e0d582069103013444048878356062a109c1bd042522160ff820e9107069c0b44877886e21da440c047039521fe03881ca90fb0ad443dc21d04ad07160338183038921e60d481ca90ef04740d7816890eb06a409d441d883a138e21c84e309de13b2439c1a9104d21c614082d0896f13bc25b486f83a2075a410c437104120d607b820a9043059c0b2800b009a208206cc0f51069033621a843700fe0364066483380ca20ca243c48709d211c2436c5f707ae1802336c499107218940a2814b029a184c2d5866d00d6007c435c28700690db61b6859890d30b0c1f548678572014a305c1510c15219602783ea90c710d414d864090c302642f3405980ba01642c9485f828a052c2ce447389c211ca42ec0610089137e027820a899b02bc2d1445f88da117a1fbc39907ee137c266485b857e214a42cc01d0079215e1598855886a0a5a429c43506e521460058168909b06c40b4419983320aac2da449981e22132234c467008906fe0df804488cf12242708480837f119c2414199833221440228485037e11a424c485180c201742da483381b620ca427c1b5027521360da8840909706c4105446788ce122c04c484981ae032a1e5c3cb0269123e273848e908f045c0b4484581e2210e21b81ab042e081a065c437086a032a420c437041520fe274848689bf13ec26f483d815e16f241ac437086a20d241dc36f0d2504de41c866e826704cc0038136907310dc10ac215040520de1b98692906b02040674833804600f2418c435055a20be14d8684905b10dc078820a9057011c024820a905306d4413c1150275209610e825a9047002400781308513008414444f988ba11b627c846d09d713ac21c4821886e10d4067481f857e0dca102c2bf0705080e102804d0405048608f81210825205620a831d079a10aa24ec05106e111ae24e821108d612b224dc4f909f6126a25ec1d9097710e440a849c896b13ec25e4307860e12d427d84ba82c710dc0f681ef03a6058a40ec4e509390b5e0d78162859b0b3402582d69037105c1d2845105f905ee08c81171031058608b817b02c10a6e15d8225053510ce230843283e310dc0fa81f0903310dc0f848178872133c40ac4e509e1046e08c811b0825204e15d825690230b0c029480f883610c2191c3230865203620a843290170dfc15b82d49013072c403c04d021d2016036803490070a2c01a480180e208640e547ff835a0fb21b6c5b1065a16e21b5c36d009e0daa144c06f051200d21b7c0f306fe0adc1b747fd856a0a0c12c44ab8872083c27684ef09551fee1a28293065e10e425e84fb09d50f7614983dc82e705cc3fcc439092e13742794335868a0a4c19a4083810603223fbc1b702751fd6189830f0ae91fce17082e30021050e08e81af0285) (q (ReplayFast.packedGroup 6 0x28a1dbc2b50c050b2e028800100fa10d421b82b70c320af4301867d019e0f5c00581690c85068605f807d086a10dc165805503410b2e00082bf000602fc0d1805f00a201f421a843703420364067800b00ee05a414d820b854a082c022848109c2122415c83d7013217aa15cc0990be1082e152804508ce21820d0c001086a181c14d886d0c0205e414f85be826f10d421b807d00a903ae07485f10bd60f5c2f340e79092175a071c1a10c3d02fe0d683b68147000403e805700be174c424860280ab033c0058874805f000403e8435086e17fc31f8851019d000e07480eb0bda0364302400180fa000402a805d00be000c017865510ae0fbc0518495026d028e0dc8866805f2114001c00100be017407182b90002000c02f807d0a6a06a40518898800701f4000805d00ae017c071820b0a6a06a444f80bf00aa078c45682b7112a01f4000805d00ae017c071820b00aa14d445682b70d2600040018435086e00bc2ac82cb01cd14d605f800100ba015c02f80e3041614d433b88570c2514d605f81590002017402b805f01c6082c21a853508b20dbc2ec4535817e078c07186370006000402e805700be038c1058435086e00bc0a7855905021a5a05fc00100ba017c07180bf057322ac32688430cb902fe00080571162000402b805f1152038c452807d017e000402e805700be038c15a820b8caa19cc34588a708b21a1c1eb867d057a082a071c00100be017402a807d0a6a0ae444780e30c9a078c02981b70c46000402e8003086a10dc017814f0ab20a0432d45358002017c02b805d00aa01f432a8673114e06b40f18053058619ec0008003087e10d421d8437005e15640738325070512962528534840310d4100455f886a20ea071c6550c7606cc0714499837220b224ac2b5092a0f5c31d44958362038a000c495093200040a58838800300042c18495026e01f421b855f109618ea2afc43505360f5c32844958b0601f421a882f092a21dc2e7855f08b217da2afc583092a21dc2e780b70abd125642a889d10aa224c22c814b092a18ba449c58310aa052c31b482f8b0620bc43b88930b9f10d42e7489390ee160c05b82bf112520be42a882f113b052c313482f8b060afc0a5882e9127176422c855f9126157a42ac0010b06193432e88550c1e210a42ac001057e210e22c86568b0701f421b819f0b0619d616088528b070b0400085830d1e189a2c1c67510860b041f581b30b05210e00082c110a6188c347c20d07cd19d60f1855e8b07052c30f455f800610d421b855e818310d41f285828003000443b81a901820a941f582b100fa216c2ec420b90aa19f2060c001035201f421b820b018200040d4887700fa210c1f588990d1e19d244cc89d0ce5210e15f82c11086028c22c85d890870b0415a868a8d1f116402980750d1519ee16182b90d0d19d643b807d086a17de1b985d9886a1914349829b0bb103060608001035201f42aec07100a5030600081a900fa10dc10580c081cf10d421b83650ab9030607382bf0181039e0008877058210d407385cf8c7e19dc232c29b0c25039e0008877058217dc0228003086a10dc33d845901ce0aa60f1855e81cf0afc32240c181ca039c33a40018002010e03e884280030004021867300ea01f421a80c1111e19dc14d867100a6069c45b40c18002010c051c2b50ce5010e03e843500860a941b9843501460ac434982af0401028e152888e80871254051888f105e0004051888f034610d414d8043112a01f405fc4590d0e191403a80b880870394022847f09d2124c24680030d16119403a81e3022602fc0ad803701a205ac02185d68147000416082b50d0e11643454001800201f421a80a306e502e60d3805281470afc000c4350172028c000829b0ce2223c2e740a3886a0aa41538200800302e444781a3086a0a6c0728045000209c4459889501ca000c23f84e9091a2264051868e800311fc274848d08fa139c23780e5000622e40f18001018122e621a829b116722cc23240b9886a02e414d82c10ce2173e2e78676916f0f5c31f45cf87ae18fc14f81790b9d22d601682489167116433f864502f20a7c2ea40b985820a9407281a301720112417c62f08b218da05cc435053619ec22c8051017119ee23f84e9091a03940258003105e11940f1829d053e02fc33d85d701a203fe013803e817303fc05c867e9163173c0bc863e915f019c456c1a900a522ae21a836f0ca922a621a836f114f174c0bc8642914b191c0bc85d6841b052c0a7820c9147012c02881c891430b0c429c1b707d5186615b82c30d15183e03e88528007000c24ac07d10b5119632388770c6e051c3074291832e068431141a5886a0b0c1b94003886a0a6c30c84950d2619fc001805d00ae195c2ea80b902f3069c0bc40038c321254349867f000619d405c807d086e212a001c619092a1a4c00188770171000e30c84950d26000c05cc3d70c89000e24a862f0c321a4c15780e5034a0114001814b0cad000e23f84e908ca11f42738477092a10dc0d3817902ca05a42ea816b0222004c01c82910172000a41cc8390c49125644b8494913f0acc44ec07500a519de09b867687df01741f748418096072a24ac619065a210424a8671036a06ac25348418c3201f421b8495041620c224ac32d08b21a12239c4730929186630c83b7035a) (ReplayFast.packedGroup 6 0xd40838043050600f434285eb0cfa174407480990556016c2344043835a010a05ec0010b5501f610c80af094a000414985b0807b0a4c2524003817e000c33080bd0007030403e803d01ca02bc0b281b7094a21a400140e5807a03940ad403d8182078c072807d10ee00042208435087a10dc2d380eb007a03f42ab81bd0a2e062c08a87f681fb0004450836c807b01f43fb8007007903ae00085b101d616f201ec877026e019400085a7088210d421e8437036e1fdc08a859d031605b401e851701fa20441b641378002169c2d88441086a10f421b818f0b2605bc149851681cb01f409b80c101ca02bc0b2c66f07ae1992072c071035203940e541378cea01f2072c001043216aa060c07d000221dc2d180af0c7901f603e80bf8bfa0004057859880fb01f406040bd800202bc2d640a3803e00d203ec001017e01f4051829302f1028e072807d014610d405e836f026e05a40b2817d086e06660ff852e82cb05943254169814604dc0b483d70c7904de09b866e82fb02bc00084370b4206640b58167022e217a0b4c137015e03ae00083d70b4502f605e8001017d02f60758001017a067c2dc40eb887601f4220821b014602bc0754165800202bc2d34137800220f2051c137014606cc4324137887a110403e80a3036610dc0b28169022e064c03280428147187400080a3017f16c40578664814701f40518137017e05f421a836f065a067e057866882b7110421d80af043502fe21a836f017d04de21a836f0c8a0cb40bc8001099902f619684a4814701f4051813700fa028c0d280bc81c70a9c42e40bd8522039407181a103c6044c0cf8687054e01ac32b8061008a11fc274848d0926056c0b58859106603442f1807b017906860cf864481c7110421a843d086e063c07181e303420a7c32a868702de0cb428b41a18baa067e196817d815e05e6220843b04361292071c5c7053e190a051c29101ca00042d085b50b46169c03082a703c6044c022847f09d21234249815b02d605bc0b685930b3a009441980650b2a00f403d80d1017901f603e80a30bfe18743038459108d028e05180c180020332051c07d009a000420383ff086e030405185b10c561a14071864102d2082c1dc86830762154a071c43703c614ba051c07d01e60ffc060807d009a101c21b80e302b205e40b4800f014603ac10583b90ff903ae00085bd08b216e2051c40707fe028c10583b901d5038e44d81e3086a10dc29383d710c5030630e807d800201f40bc81a7018218042cc85bf00da014c14f83b68183038c21b807d034e05a4003800102fa16b433b806d00a6216c0d18831018105f6071843700fa069c0b4800702f2056442d817d033e01b402981a301d6080434240eb83420f94075420b80da001c43541a380da095401a41a18d160a7c452419f8002028c2d8417d80ea0ad40294137815e1892075c43505261522071c07d0582069c1f540a3800216d414f859280fb000403e84910146033421a80e30d0a116440f867e81c7078c21a84370a4e0cb41eb881f0d2503362d680af0cc1028e03e84350c7e191c40f84590c8901f600081ad014601f42cc40a381460b0442d81ad017e01b402940bf800210d421b85ad06da0aa2051c1ad0002168c03ec06d00870b04029402f805e06740cd8626805f038c31f40038cca0cb43344001886a0a6c000807d086a10dc01780cf001621340018001008619b4105404389320002017c00100fa10dc425800100fa10dc0cf81368007010c000c00100fa10d421b80030bfe033c006802f053219c2017c001000617fc21a843700fa033c005802f0c4e21dc31f83d70fee19da017c02f0006052c3264003886a0a6c05f800310ee04dc06c80eb017e000c43b8137086a10dc03e80cf00fe0034005802f0146121406685e1002a05f402282a505620dcc33f417d88fa139c237817c819b02fc0018877026e10d421b807d019e01fc006800b005e028c1058485019a011415282ad055e20da066c87708fa139c23780cd07ae176c00a817d8062098409d80e780a2095a066c47d09ce11bc2f280150062055c1308697076a096a001c00100fa10d4066881f0005033601784a7017e068c017820d01b2028c21a843700fa033c00580770342039c06682ad055e0a9c2af868a819b20840b58435086e01f406780770196034405180d9008a11f424084e709c211dc24482b90296033401c85c502fa182a15cc0990bd1039e15c860f01cd083600085f9029617d2105c6510c760f5c32e41a1886e01440b4820a817f0b04429802f058202fc03e8435086e033c00681a10c46097c1d981570c65068601782c1017e01f421a8437019e0034017820d04bd02fe000868f0be9028e03e88490b9500be21a80bf014619dc23280a3005e069c31f40a380fa028c0d081a90ab9068621a829b017e068c051807d086a06842ae8373034e000400180e70572080622c8200857310d421b807d019e01dc06c82af07ae179c04c848b09b6120c02280571092171a073c001000610d421b807d019e01dc06c869305720ac424584db0906039c02241a1800217d409b888b028e17ca073c05701cd04de0008490814706840518051017e21dc09b800100fa180c303889f10d9028e00081a10596000c02880bf00fa10d421b81a3076e0364067800b00ee05a414d820b056a))) (q (ReplayFast.packedGroup 6 0x38407d80ce8b271d9c25186ce8a6307fc29844db820a136a2bdc57b0ece053c367458383a214a22bdc14d02ae1afa2afc35f0705157602480470411145e0d5820886630cc42754431879a03ca1f3c39107cd09061dd83b881f3153c083824101f2152a0b3c093064203aa07cc0c503ee10c4208881902ce03e4220416786ae03140b380e288630d5c06281f70a2e10c227ec22904bd0e7611a839c896b03340168130866312d4198445b804e038211cc239019903c607884419032110407e417d82fa13f422d4295857a0a522acc7f50755155e22280ca8a930e2c0604247800e003c123420f837a083a29ac1d50079149e07e81d583a60754008451781b20af407c8370843f087c14a44ed86ba13b2120c1f70526090227dc3c900b111ee1a4847a89ef0d74049831f013113d60e781d685eb100c17a80f2895312a422e44f3824e075a199c3b902c70b0412b40f9809a03e40b14241868213ac25a817903660d8c1998241016e0fc41ef845f0923056424844ed864213b2278c32902c913be185822a89db024c04c44d38eee052c370449183fa01121cec39d0922134a274c36508b5139e24581dc8987130c0cf44e582f206cc1c483e507b1059e0b381f7018a01440278163020e08221bdc025007d0bc61fa82f084570d941bd822a85e710f4179449386ca124a271c22505760a521f7c43707dd1386027820889bb1054230845689b703ec029422d845a087c066449b89361172263c3c9098d136621e82f089af0f942bd44d1801204d2267c3f908ad13361dc83cd04ad04be09780be891b1434044857c890f03b4029447f834e072a23dc31307550ade15b848688cf01d4168433386820cca0cec19d111110be009847a85230d64246411f823e04fa115c34708cd06c6230829082c306c40b0401d803a11fa0b3c297052a003c115842f02cd132e0d481408993002c00281348273045409f4113822604e21f4c029012d063603681ca80c7018c0c643e78726004216bc11d05ad0df61f3805107d107b606b803e83cf07b41be416183ce058206ec0dd08ad131e1c580cc898707bc0ee44b98dfa0a8434d44b7828e1d32259c387073112c61c58136894f129c364437b896e131c1a3837a895f0f8422b42ed85b60bb2256c145028e1b5a254c20f041613fa253c1450db5129638e869f029e1c5a251c14b028e1cfa250c1f501f9066e1ae80768243048409d4139833604e223fc06300690ae615c828c873b0e1c1cb432f81e211fa173c3f105ce0e72120c34106c60cba11cc2390482004224cc7650eea0f5c3bf4497864e015224ac129073d124e0f6837a8923078c176448d862e01da245c1a5093d0f6e25d886e875b0eb41ed4489887a0bb2243c371008e0b4a242c07505a5120e078805289030b0412e42d1856a0b4217ec793034e1e8a0f6c1ed032d006e00d82fc88ff06c4029447d84d60bac0188487011511e6016801081eb0144025813d000e00d2040c0f50102026a127c2bb049d07360fe81590079071e0e68049038d11de40e84ac88d30c2c1b28467096e131c1bd446785b60c2c17743f7870a0fda232c35900ed114e03b840d019911060d8820885870b7c03b425985860fb2127c22504b109161228009049d10f60f1819688730d5416f80ea886708f404c4221881a04dc066802d0442091a218c357085f0314072442d847a206a199c363066510ae16f80d4883f100405f43ef83ea115a1dbc09301d50eb60d981788757138c20f41e9836207a441a43a9800a04c21d3c41702690e960108802845308a41138412855b008c1564379856a09620bdc17b02690106033804086df01d40e5433d80e20cf2020c18300810db610b81ab10fd0cf610b81ca86770d340cf4339857e097a19bc2bf04b90c8e10e8303857e095a0f2c1d103c90b3e15a82ce8603087412342ff801e092217ec2eb01150b2e10e825e855b036c15642b9856a097a0c6c01d007d06260c684530311092e10e827b0495010601280408563205c1ce4069804a01a401f42af833e082c10842238446088420942ad80ca00fa154c1b904110a960cb81ed06f10a6e038880885231054191420d89ca133a0bec4ef02f9082e25884ae840312c425141ef896212820f6c4cb099107ae26584c283c7132c25c41b389ba13620d2c4dd09a1068e27d84d6834312a4259419f89ee10e20cbc4f5087105f6276843882f313cc21c416f89e210e20b6c41b102905a620a843282cb1054407415b80e6202a09bc417074d03f621b81ec81e7105421540eb88320bfa072c4350671038e21a833a81b310d419e40d5886a0cda066c4170749032e20b83ac8183105c1d440bf882e0eaa04cc419060501f620c830080ef106417e405b882a10b202cc4150861015620a842e808b10dc0f7403d886e07aa01cc225102500be00f88048033137424b400381e60dc2000c0010cca000c00086608007000421d802f0882086c01e4001805e000c00080af0b6216b407680cb01aa034442480d9000210d42d3859700b2164c2ca819701d2006402a803908f213a423f80e3008a16d4156836f0b710156000816b02de20842d1402f805e000c21a843701da0152021c19100ce072a017c003086a10dc07680cf001600bc21b8882805f000c000802f019a10d421b80ed019e01dc00280cb00e2212406c807d017a) (q (ReplayFast.packedGroup 6 0xd420f1c3cb0183142c0f182c50181079e11e82df05660a4415b40c183ce0f1c11e83bb062e10cc06080870bf9078e0cb81e30a8e141404482ee83cf153c18981e68a170f0c2a843138626153a1dfc3bf0aa510ae2ad81ff0a650b4e12a807305a5048620884050242142a18fc7f3063e03ac18f842b011d15fe1b2857e84a70a34129824c826f04dc0c5463f80ca063a1a8c351068a1422317c3510a091526092822f0a910f1e1e3854487970d341e544e987160874199446d869211b427440cb869a0d242ba40c18182032c206862e84730f8411c463d809613c227bc23d09ed04de1bd818e8233103c08c81368c77012c027810e89cb0a4c272457f86ce15fa31bc419082610fc075439187260e42281c2e10a050e462068391011e03aa319c18b0c4a063a183c30701d511de4378477110918be22880768adb0d9c2b645958fe603aa26cc049100d12e61ae843901d60b8c2ca43f587ea12e414f829d0e1912e63da82a30e1d11fe25c829d05461a621fac7110f7a0a843db40cf86ba10e4075809905c60b8406783f50491010e021818a8017002c0af80ce80e301c423f4397828a167a1c2c385072d12ee20d805488b7054436243f58056116a0ecc4bb03b20fd426c4453879e08f418e80f3088a111c2294557879e155c1e7862b81e6100406045d180d602c425e8098885b1004201831d085915c61c78115026d15be2b883c3078e15ba2b8c5d10ae1175613e88248263045400f81310ba9141e0fa803c87970d442834131827204c409c801f079504c613e8115003e04d41c58130810b103404243cb822a0f2a313c2ab05910dbe00f813485ab0dbc02882d48c4b009409a45898fea1624185857c8c47012c02383708c3f0d3c04484c287370e14095839a83e707cc01e45d58baa00d216ac07505a9142e202840f07710ace18f82b287370ef41cd4503843a01da280c74f0f2e05143bc420588aa112415a8204812f003400480968473149c11c424b805a0e8c12543e78a0207fc2814085810a0f9a04ac34906a2142a047c08f012a0042159c355056512be1ac84ae880f0fec20345c780ae171a061c1f70185133620d84cc8adb0d942b6461980ca03fa167c277059d07b603281ec8c270d6418c84610705101e200840f080e180a0dac1b5028113c6165828c895f0c64075442b846e01da159c2c3056610aa245c417095d0e661e684f083b70e6424581da8b1f0f942c7460f806e0d443fc81748c1706d401e41db83a2076a303c12b0c0b05e40cf81a503de17ac1cc456b846a08cc2b542298452095a23ec07b08f901fe03f80c8807f008c01f46038452096a294c5290f161d8c0a387088a5314a436581550e7917c61b2858089070f8405f41b98372120a2eac0490275165e08a822288f306bc439819080df01bc23c40f5850e0ed407a825c8a77012c12b413d80a204f229cc00d04bd0dce195837288f30a0c2ea87fc8447088c23c44f384fa12f2107c20f08ee13ca296c15702a21d7a295c53903fe14aa288c53b03fe14b2287c50f0a2115ce0fa859681b7036c2b94587805a09322b9c023012d0c3e20b84150be215cc187812b0b0d17c620b841508320c2c18985f08c030c9c079459783e203dc01e457b8af6165a2fcc119026514a60a4814f0d75129e0ff8528894b129425386a302961c6a253c5f9029a1a72121c4a70c06090c30084a70c06090c3564603894e054c0aa81490d7918060a686aa8bff01b425ec02100690bc604482f1097917f609284c285df0b6c18782ee88670d6418b84328bf3053c0ab87168bef04ec1dc4243829e055c0aa8734825f0f84121812e8beb0644033803e8bdb105c2f6405d80be017432945f3915a0ee22f8c12b0af1147e09581270a3d17b60c181328bd70fcc0eb45e9882e10541ea4573882e106409585728b63017c2d845e782be07c217fc00705fd17961f08136894f179425386b88bcb17940a581470e8d179639d81510edd178e007800703ee14d22f0c35306b603222edc45108aa063a183c02b00ed0bb617682db060d176615a825c8baf175c3a98799028a1df22ebc5d702a605243b345d78e7e053439b45d5801200d22e9c5d50ba5144e09581270a2517561df83c30b15174e2c683bd0b1d17461e2858c8b9f0cac06445cb84ee21f22e3c01300610ace159821e800b001400682488263007c09a813107c203322e2c38b079204da0d7c11d035e04ea15dc06d10f1089615d822504bd16fe0d688410ffd16f60db81408b73111426340df82ba03e2063c0ed018d037606f80dc8b6b097c007813e88fb005423e43b786ba0eda1cbc817072d059e1ae81668a4f0f8429342c386aa0b0a2d8c267002e00c22d6c1c30382014a2d5c34502dd169e092815903110e361c6823b01990a6614c80008a4f0e3c0968136819f03b40674297852e0002061c0110186149a24dc1ff093621ba2ccc4590e9507960ac81e4896b12d43e841718eba1c540b887aa8a1f07fc28744b58fca11643f44119881e046425a43a980160ea218dc31b013111ae23581d68b271b8c3cb814b0ef108460ff82108a7f1ecc3e484590f9914c6298853e8947164c35784a30e6d164e2cc85928b471e7c377814b0f0116862d0876d02ae1b1a2d0c14d029e1b622cec7790e9e051c371459982a2051435f45978dce1e640a5877c8b2b) (ReplayFast.packedGroup 6 0x1dcc0ad82770eee02b43ba829f0e16186401380a90d7e09840158719002a017c0188471107e03440f6872900f6022c23a81a1054e05843bc830b0591006e0ad826101521afc0568775053a1ddc140877d02aa1cdc00d84710b8e1c2c020857a803700ac38c81610ef202a435f80ad0eea056c14e877705021df40aa873702e620fc150870b06f6034406b81cd003505860ad80ad0eea09fc13c81710eed056e0ad820b0eed056e056877502e2087412b8163057e1dec054877f0426056c22c87710af6128c18b81e9074600b40b0817a842702b424c415b8efe0afc3bd815b08b21dc20adc051067902a6054815b0eee02b43ba8171853a1dca0adc0b102e21de4141830502b5082e0b982d0839b01ec39440ad851e02b20adc15b0ef50696135854482e3027c39140a982e613ca01fc2c70a8900ae0b8803f0ee602a404e802b0ef60dfc0d28776805700ac1828778807f00fc2e58776807f00fc385829f015b138c3ba402b841602b43b982f9005502b604e81cd041602b201fc173015200fa105c325013907361c0877683670ad443840a98212027604e877b057e000a04ec0a9013906960b982a3007e1c2a056c0ad0a8905e615e8002813b1de404e83050e4500ae0158300815b099c05686be82eb09cc2a2417380e61ddc032870b02e60a7c3ba417380e61ddc02582a3043e1dca0b8c09d0e4504b60968527079e091a05dc3b9058202ea0b6c41b01e504a623084bb01e6106c24041038f0e1e940a586fe81ef0cac1b540e78266186c05ec12b024e1492000c00901ce02f421b8897042a0002073c437006a012c415817481bf118424b40cf883613ea02dc41b00b503261c583c908360ccc0738826810707340b9400b8642002c08184e505be03240b683cd07321114223844908f602bc25c822f047e0a6c18f834b010608ec08b843c81070dac07b834902f206940998203019e143c09480830929033e0998757055e1342064c10300160c8427284110812100c20c80df019e032207bc203038e0dac2bf852b05521e7206fc213015e139419081030016037c22a81710131037e19084110812100c20c84b9019318ec114400b82060b8417182df0822103400580f703ea03c405b80ed01920d7427680df04aa0144250832109ca0b7c201810305c2103416c83df04920bfc016813b041609042a282d70366160216bc3110739082e2a1839d0622161206fc4db099a037c30540f78016040c19082e10822103407c863b09b2133416b80f7089211540b6809905ee040c19084e507be05c616682df045e05c410542a988b615a20b8c2df069204cc0e3836b02e21e9c36c82710f5505c60b8845d0e0205443ad417182e206f41888566841704cc0e3836b0ada150c095820b01071d140ab86b68017040c19083e306360e7c17082df082205b41e6844908f608fc3f9861d0552020c2208535001603e21cfc46d0a810c6e13082e102c5084e19082e308060154077844707bd040e16f83590636084c081881e8427172c30941b3852606cc19a420b82560e7c26a820b0426158a272c32109c30b84201840d056e0f2419982e30822102420c80f308f611142cb85c4874b01ac1d242118416084226fc5a309be055c0a7876889bf1b440a686c089a304ac0938518899f06440c981a7031902e62248445038e220405c819089830f242f2437986f209a225fc34509c912ee1d9848089670c840b3840300b112b628e81bd0ac9129e25387590f3e054437744a7894e1b440aa87408427084c28d44a782a6055c35844a180a22102244c14d0dad06260d784cb031103c607884a088f701f404c8403088e03ca22ec2c70a41016e1e4805a88b706f42914453837a183a11dc23b052d0e3e0c8823b80e2064a0e9c29b03a5023e03b823b011d04b61f0838f025a02fa097c40d025e1fca21ec63f026d0eb61c483ac880f101c41280cc8867035c0c74385869a0e120afc15f0bc510b626483e887ff0ffc2674413801e13421a5c3450b020d2c28441d183a214ba15bc2b708a5033e0fd80ce87bf02942e84387836a090a16dc455032503be05a80ef013508360a7876a8247104c09187f283670e1c25f84c1041a06cc25985a707bd0216207808485230b6c1858290870b08d41c2441d894e14da1e5c4ff08b903de01e8209007a03dc40c42f380a21382173c17905e612240d282e6852f17d40c54233846608c42bc426d86d60d243e44175886a0a5a01bc03702e909a61e5826d04ea09a413786f2879709b41e5826b04c61c0a1e5c6f904e21f821d5c07708a202fa136c3ab04da0994133870684db1bfc13687ee878f118c25d43c38f8a1eec1518712877f002412d43ab8fce1f7413986f4873b0e7425686b502961d0a1cec76b08b61ce21a8c6cd0df60f5c378434986ce17c218bc05109bd0c4e1f2855283c70c4c084862f03c50c4e23d854e83a718640c9407f812607d404781d302be20642b9807e85e3096c113c22700ed0bbe0308626856f0f3c21642b388c21802148c34d0739078e04a841c8107020c22040958a16078c2a783c70692025427b855883cf1114224818a83c7042404a40c1878615da04ac0c1012a0f1c0f183bb0a160c5c219823d014a0a320f1c3bf0796142c1dd85470a0a10f40f14095812a0c4c1d541e38c3e152417840c18a160f1c06081e303ce)))) (q (q (ReplayFast.packedGroup 6 0x396072854a81c7038c2a540d981b2152a0f0c3690a950316062854a83bf0b942a541db86ae152a0e6c3550a9507261a9854a8037013400d41c3843a076a02fc34700bd03c60fa80f08203102c08041c1811213ba0d5c79b0e560cb43ce41a1857207320b8c3b5094500f6129803c828f078c2aa41318e5e1f5419687d282470f942c5412185be152a08dc01d005e082a06ac0d50a95044e353832d0de1043622882da802f005c091410b802e180a080c0170241039e00b822881bb005c2cb40c7802e088a060c01701b9029600b84fc812b005c1f74083802e046a03ac01708ad019e0ff817080bb049c0de8083095500f614684f104a2093200bc017015e110c225807500ce01741848017089a105c2278415083200f43318109050e029433581df091a0bac060407580ce09f400b4067802e019c1448417082a17a42b7854500ba105c20a84190cf20c5411940678a8a017420b841500ea17a42b7867904c61a2202ec017015e005c0588666807b0174335803d0c92005c333830f029a04c4308405d850e005a029c2630a89005e04a806700a6105c20a8419018e049400b805d0b3e04342dd83d501ce0a142db81e30afa0bac17484c281cf105c20984190b0e16ba02ec417082610540ab814b0c5a18c41ea82610c62105c20a841900ba18a42d8847503420ecc31a82ef03c615f4148858c80bb105c20c8586802f039c01e841700ce031c209809500a6105420c85a50c72188402e810d0cb20f5400b85870c9d005e00b8261075e00c4237848f0225039e029803d01ce045c44683a7005a040432985c90546193a080c0e7022e0e9c016888d00ce014c080814b0c5a170c15186288203014c073888d022e0e9c01685b30b220a8c2d740e780ce031e06380e70b36052c30440e782a20e5a063c03d0b4a18340a38620812b019c01e8417082a0f442e985bb0cb2052c3184067807a105c20a806707a2174c0a185bb0cb202540a8861a812b00f420b844f089604540734067812a019c1da85bb02a2042c30d409580ce00f41da865880cf00f420b844f0896040401e8067018e1692033c157007a105c227844b02a604042cd4053807a014c03380950b4a054c2cd409580ce014c01e8095018f0554306409582ae019a03ac41708320912033c05300ea105c20a806680eb16ec30d803d02a21962029c0c700a6049420a841903c2041c04a857d0c3e01d2086c03d029e05342d240c7818e014c140827f0d1a0ad405085ef060a1a441bf8002821700f420b844f0896040608a81af01cf18cc09940c7882e0ad405ec41304ad014e20b84150b52014c335806785020f52029c03d02ae192201ac3bf006900f601e846700a600f401c8417082a1064122856f0d021a2414e867880a700f42f4404787b6158201ec04710fe06ac1fe844f082a078432f8071007a078c29840478432011c14385a9020e085c10c8261089a105c1fe844f0886106422580530c2217b409984c903d20fa42e6816b018e077c21780d30bf5014e0868219008e0c3c1428666808f078c085804700ce070405e810100a502f620b841504aa08ea03ac4150a19019e20b83fb07f2105426288a30392039c00d85d2808f105c20a8047009601d403381c3048202f430b85c109c60a7c30a410b848e042c20c84150afa105420b8419019616342c4812b046a0b9a123c4a11102105c1fd83f9082a014c00d823b8ba608ea120c4170b5a04ca073c417082a039a11dc41506fa163c34a41b586b610dc0da407b80f61d52045c34f0115084610883ca84631fac3f8832d0e65087e0fa84d90c76121c078420d884a109c38341b583ee1372015c20d005504be09c81b4811f04bc04780ea84370c8403f421580b611142e2415f885a064a061c15f01850836106814b02ae1e22106c20d0f59084e03580350012095c25e801d056a0f0a105c1f306dd080620d83c9056507e6193807e826304c400a41f39122064a0eac01103aa179a0afc15f01f1077e2ee85df08ad008604c80210b2901fe0ef807e83db0454312409d813a15120f2c3a10c6d076e13d8302808314a42658040839b0de42a241b5835e132c0c541ad8286047c0da8506813b20941344087861a151203fc10d00fe151c23181ed010e015420181d908d2153a03fc1ed039a021c231880d0776015420183c708ca01f403b82c308aa0d241b581e50a8a0f3c0d680a5058602740928133082601fc2a8852f0712076a0f2c46505860dac1a4826103ca0b340f981f904d6098c38041f98fbe09c437b41f388ca0b0c13641ed83da118c4068551079e0f1c41241ed845e0734043839b0256139a0f4c1f9043605dc0f9413d84b60974007813c83cb029403e41d9867e01dc06541cd878e154a04ec09d0ea2051c37241ad836a132c10d419f828204fc028800f04bd021e083808701121412043c54708c601542018087087212bc1a4854b05ba1fea0c4c4b70dc105ee0cf82b103de17aa0b9c41b086105c625583db033e06ec092820103ca062a0b6c445071d058e09c818882c30e2c260415b84621512000c43500020a62068c363054902b61e4816c815306bc414818a811702240ec407b8b321d4202fc30b0925012613d882480830104024870902a21d8a024c15702a61aea020c7af0dba05543a4402b8d8a1224383401b809206b42f940158036) (q (ReplayFast.packedGroup 6 0x1fc00541298252051a06fc0df028d08b603f82a8819303240a3422b80fe1282110c07f110103c603f80f0819f033c0a3421b8c56051a10ac07f05a908262598146840f01fc179420380fe10720fcc07f0c7507c603f84d880e301fc03841eb856e051a0f2c557028d078603f83e683ab184c0a341d380fe14aa0e6c07f0a21063603f818c839701fc21541c780fe16fa0e2c5c5028d070e03f855c836f0bd40a341b189da051a0cec4c7028d062626e814682ef01fc43f416982d2051a0b2c165028d05ae03f829a82cf0ca40a34155864e051a0a7c80d028d03ce0798146829310940a3413d88c2051a09cc423028d046e2108146822b106c0a34111863a051a087c07f040503f603f810e81eb01fc0e540d380fe082205bc3c9028d02c61e68146810301fc29e405b80fe071a02cc3cf028d015e214814680ab01640a3404d80aa051a01ac07f0acd00ce213814680630c640a34029828e11841f284bf0392157c0be4013828e0c840048093096613b40b382e301de0a2c1ef400580261d340958147000a00a41e783cd0062048c3e34031828e01fc0028029079a004c3a685bf0f2a05142de801480531f1403f80130e9a054c0aa81490f2a1b8415d80148027051c0028399002602040a3800500521f141e7841306521f0401883390f8500c618287248053051c03f8005077606c409c8015029a1e542df888109421f1c1b883b100d21f0a009c147000a0e6400987c5005204e400a8031029a1e52018c14700fe00141cc8329002600a409c801500b210143e281c70b7e05dc44087c703e2081c1d885110f6100a60a3800500261f141cc874d02a6052405b87948027051c009874d000a0f3c1cc837d0f8e009609581228027051c00283cf08261324099802503aa00440888117022a1e3400982870009004e03f816b000a1cb437084d30f2a22040c182070e221ec402b8013033a11cc0184025828e001419487c10e5a00cc016802500521b843db871101a61c7c02b847c800b051c03f804d002a00d4002832100b6014402580a30dc200e4269814f0f2a1f140e2824b07e9016e02680b100b60972058c0bd006901360a38035000a0454193813b109e013402881b70f620dc43e384590f8500d601a8189002a051c058821501ea132c3ca40f58e9a054c0a281510f8a005407a86e081631d3401a86e102aa06243e28015076a0f4a01ac0b1000b051c03f80350836033c02a84450892001400e80d5099e051c01a80cf000a106c02a8445089203543a680df0f82078c28f40d5823604ca002c07f028e00d406781650f821b840d287b7000a03f406a887b038600e411a804f0b9e059c04980d7001503f60a3803502ca1f0437083b5002a06943db824b031100d63e0803501fa1b8201ac13d002a073401a874c839b097402580a2806b00d403681450f2903f60d280fc81ab0c8c06a419b8642051a0c8c009104a0bc20b9c07f0959041e0938514816f132c00a407f828e07e42a78107016e051c03f8309045502de05b8546820f02dc08381378112151a083c1070a0903fe1af836303b607aa07ec8250f6d02de10d8146814b078435440838fb20cb4398405b828e106c1e4805b09d216e203ec7270f9e0c143e6406986ca1532031c3bd0a5500260a3844700d220340e6835901e6106c202840306ba114403f800900c60adc203406381ee144c099807d038e0cfc22a82dd06ce1d14198845f055202dc0fe80fd00c501f61b3876080d3051c2238069056e01f403f817307760d741ac84d90c7604cc0e3833f0a260fb430282a902461d2203ec147088e01a40b9835d06b210fc03e8423001210440a3807f0c76029203ec147088e01a415b835d06b21154228807f00aa100c01182fb051603bc26481d280d307341ac80f700d20b3401f836303c61fb2034c3590a9d018e1de85108013051c004802306b21154228807f00fa074c0a3843f00fe04d404182ff022e106c21180630bb61284165406381fe01a4031863c80fb051c223845108aa008c03f835900fa101407983a303a501f60a3844700460adc1ac823305f601f405781de80fb051c21181e48047051c03b8455088e1144232819b001201fc011807d00aa106c0c882b7026a104c08b825f0096128409b4191828e111c02a841b032101f6053807c815702ac04e4191828e01fc31d825c804701f4156814700ee11440cd800908aa088414b4009828e01fc0048307088e06440b9823f00fa00a4011810d0942097a0c8c147060e1154228800900fe08b403e8029004604340c88257034e2102116c147060e11440168455004e0644110c10d034e01fc43f41df828e03cc20d809c81ab00e406a402183e6008206ac12101a90396026849c81b30f840ef80e5045a03620efc3e1081a077c11c8220847718cc08a81e681cb036414a80e483d7031407240ed81da173a069c7110e5a034c38f41e18dfa0cb438040d186860c2c06841a383c20e0a0bdc4c305d605ea0cbc3e5075a124427c4159868a0a4c2d5819709d620740f581a307b20f741f883f302b20cd40eb80b7024a01144438042846b1ef43e1832d0e5903560e680d4846708f416642298aa60ef42a842198432154a018c2610061088e1338544843b09bc2a242198782151210bc3c50a89082e132854483ff09c42a241e984ea15120f1c3110a89) (ReplayFast.packedGroup 6 0x6c011c527071617da00dc11501e60784223800d077212941c8813680070014009811501e6112405380a1027a111c001822b06da05dc0d3801b081e0e4428380cb0046035c0b6812507b614ba011c0e100760212001c005022a03cc2238449020a004c22280af027a008c06b8027001a06bc0548571011e07140ce80d9008a138c09d8125059e014400180250406160c2358034804b00940d5813102ae029437583770dd90096012836104621c140ab87aa804f00140538013022a03cc22480a10046035c01d808501f6111c08280af027a0ee405d84e3058206e40f3804506e2038c092802701d608cc015834109be074c1b085a10c0900ae1a28046804f04540798449010a02ec02281e7024a04f4065804709be00940154023822a03cc2238449002611140c781af01760e2c1c88005022a03cc22484450026064c0f98135005a04f4057802305a60a32012c30b0395008e002811501e611242228013031e06bc057813d010e00aa009c01f022a03cc09e854f000a0454079813d019602bc0098023051a08bc01282550006151c02d830b06ca1eaa012c36502e60c2c176402380260454079813d05a5004e08a80f3027a0b3408a800501e604f402d80af004600940b9854f061603cc02d843b088a00ac013820b02ea054c00986f50d6a04641d480dc804f0014079843b088a0834111852d0fce0ea42fc80dc804b016c01185470a9e0c2c3f781570dfd008e01180250f5207a436a402583fe087436d40238dae1e940ba87ac8017009c005401f8102007c084854f0a2a00541ba819b003e0edc090805b06c2049c07b87450f5604cc0f581e2803f020428a812708a61412009c133045a144c10b86b8801b112422281af047606a44398042800b00340b38013059a001401f854e80270554006c01f00260a04034819f001a01a4009806f0af50036006805a803f004c03485d880270034009811502ca02c4026805b00a5004e009800d003e016c01c401f800a004c00680490046028c41183a9003e089c0084023802605a41e98013027a0134200840300460eac19b807e804705a40098005074a012200ac1bd0a29004e006805b033e004c12f88230bae0a1c251401385820afc103819f001a016c0098059029e01542228401019a17542bd4013801a04cc289807a801b033c0178015001a004c027822b0136128c2bd80590991004e00680690026088429c809a8027005401780cf00d2008c12f400d802a01a4009808304be003405a8109012d0036034801304be00341658083044a005401280b501b612141fa402580d2004c12f8015005e033c011c57b094601642094013802a00bc025804f056a094401180fd016a02340488011004a004c0964025812200540178025041200f2012c02f077609ec0694023857e0ad4115813d02d208140ea838300b211441ad80b5055a057a00ac025004601b4017822b00d20b2c143814f002a02e2012c09f00d21754017802303060794011818300d2071c1108235045606340c2818700d601ec012807c80d703941b9813d01be07241ff4023805e0a1c01180cf0bad008e034806b0baa00560b4801500aa1004201814f088a049403480cd03b2008c1be841309920ce412f804f013601f4091817b09ad034e0d880cb01a901ae143802f80d2034c017803902d20f4c1f0806a805f02fc01785ff009a053c200848307a5034e03480490bb20012024c2c5009101a608a81650162013409e806901a5033e07481af01da067c08a80cf009a07b40f340ef80b20072076c221045622ba074c1af02c60454067804d088a112423c823a81ab181c2a840bf845602fa069c11502ca02c40268053827a00e600a8053059a001410e8213074a014c166801d00720fd2029c053059a0014024c0490139014e0748165019e014c0b884131169005600a80d301a903a6166800481ab04540268449088a059405880cf01aa0ed42c940d58f2e007406a874f032604ac11640d3802a05940588115009a01a61158215000a01a405fc06d005e007405c406990f6014a00ac0690f92188c07280f5017e1f3400a878f02f20f5c3df40158f2e050c00a80e90b2614040a6801f022e1f2c02c813480d3034c03440e98b26028c28040d386fa0d7c06987cb033e03a4103853e81d3097412f8059050e104c2ce40d381a60df43e683b10b6a0052069c051045605043cb814d002902fe072825880930124029c0bf00a607fc36f40bf8f72088c3714093812607e2056c10f0386081c197836d01e210cc10f407f827a0e0c228807f015e01ae035813d02d201341d280a3083d01fe09e838306b602b403f825b001a025c077407f817e04e403f813d070610fc056810a817f04f40ef407f827a0e0c1ad8451080a103c02680ad023e0724094824f04b6209412e800d017e0144025804f045603a4057837b01a601fc08984b5044611fa03fc07f014a069408140e9827a013c2f080ed034501e60748079037d021e04381e30ae9090609e82cc844f003c29d411380a607fc08986f6836b0afc041c00904be0b2c113407f81061f7a031c07f00c5010e03f804282b301fc0ac4147836a051a10fc07f043d08361068146840308040a340ad815a051a0b6c07f02d908e61598146846b01fc28b416182c2051a096c12d028d08ce2708146817301fc05c400b828e))) (q (q (ReplayFast.packedGroup 5 0x57401281770485001e008800d047204540aa805b004a0014121813f000e003c12681a0803700440068239022a006c3ac812b003e1e040a2879f038e007200fc5bd003b048c3eb401b847204541b68025070e129a008c005001a04f40aa821b045e04242a3808b0a090036002800d0196153c04080110aa2006c07c851503a2002c107401b81020f840b085e503f60c4c206806702fa03fc2974011800a032c303400d8a9e00142a381c10a09002e0cc80808013151c002c00b001a0a040888009000a03cc201827700ed003600582cd0062000c15a808280170014001800b06b200c40da83828017066c001800b00220642005c009000602640498082800b0014223800b0022009c04c4005888e008c00d800b003e00140168391001a140c199400584821114224801f088e008c005809d000a02fc00e8020805b008c22281eb09620e34064402b80be151a00bc6c101de1e02008c009004e03ac00f823f05c608dc0088017023a045c204802b00e2009430c817f0182008c121402b8012009c075801f047e0b8c11b8011002e045c13d81b7089205b200bc027001203ac2018277002e11140154017846e009c00480eb0806007c11f823d004a1044206840905b2000c00b802d0006062403a812f031602b421e80c30046049426f81cd03a6018c0e883f6802f0024265822b002e13c40c0802300e900b6224802b84f603ca002c0ab00090096057800480470524002401b82360012009c0570009002e0198004800700140538005000602c405b801b05fe015c009800901d6002c2ca401b800a000c02b80130012029c04c4013800a004c00180b1015e02dc12283b3076a006c011802b004a00b440081a709c60d440ff87e30f220f5c3ec402d8da607fc3d0402b8f0607fc3614025800a006c00180b1015e004c05b8245032a052c3798061028a1acc01386a100561ba410380248057001400180b1015e02dc122801300361bcc1d986fb0556028403c86a4804f029c0024025800602c405b80bc8047001400d800300ae02c405780b7048a0ed437a87850046052c3d14023800a000c05880b7048a0ecc00d80570fd206ec40082fd09c60f5c3ed401b800602dc058856b02b615da009c00300e606ca001c00501660454079813d0026000c0fc81f107d6008c002811501e604f4009800d0036000c0f881f902d6112422280af08760fac08083b9043e0e4c032807303261324063828d01cd006e08a80f3027a000c0f881f900260fac00d8023822a008a00dc0050036000c087811501e604f40b580af0026003426f401b800a0454079813d000607c40fc816b014e02bc009811507d6) (ReplayFast.packedGroup 3 0x49c2a3808903ba127c00c8081037a00da004c081002a041c1f28081095200241a68515033207dc0b7805d103a13d200dc0050036151a00ec023000d006e1de838480230f4c003400f8162001a006c059000f00340028007024a020428a81bd08ee14bc2a3861f06760d3428281ef03ee075c0e7805c801b001400381250102151c1a680030aa60f9424d852f03ea12fc0cb861f018a1412003c005000e00341ca8229022a08e4015854e801b001400385470aa2003410c837d0aa60c4c0b381e500820a2402f834d0052153a006c0050aa2151c100805f0a9d001e00d800b003607f40068239080a04540038507035a)) (q (ReplayFast.packedGroup 2 0x12a4000849b037605442458125028a005c0864005800a00742a383e1028e02542a781db007e0342009c005000e004c2a3808900120ebc00a83e107ca007c1be801b0032153a00fc3e500160844297401b800a151c18580270e41006600e809503ea05640e4401580361542004c0150012141200ac0050a2a) (ReplayFast.packedGroup 1 0xc00780008007000c00380b7000300042a9400380060042000c0810012004c00a801d000e0eec1f0800d075e0f9428281fb025e0014005810f0a5e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14248 : (runProg 6 (evenMask 217) (s14248,get4 s14248 0) p14248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5461 u27 27) u56 56) u91 91) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5503 u27 27) u56 56) u91 91) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120) u127 127)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14248 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1574 u27 27),(R u121 Z2955 121),Z6272⟩,⟨(R u65 Z424 65),(R u99 Z1850 99),Z3385,Z6666⟩,⟨(R u80 (R u76 Z790 76) 80),Z2186,(R (R Z4952 u27 27) u91 91),Z6875⟩,⟨Z1113,(R u80 Z2498 80),(R (R Z5820 u56 56) u120 120),Z7603⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1694 65),Z3104,Z6406⟩,⟨(R u80 (R u76 Z578 76) 80),(R u38 Z1931 38),Z3570,Z6740⟩,⟨(R u65 Z853 65),(R u76 Z2284 76),(R (R Z5295 u56 56) u120 120),Z7169⟩,⟨(R u7 Z1146 7),Z2589,Z5980,Z7707⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1754,(R u126 Z3199 126),Z6472⟩,⟨(R Z625 u5 5),(R u99 (R u71 Z2022 71) 99),Z3738,Z6809⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u62 Z2351 62),(R (R Z5447 u27 27) u91 91),Z7513⟩,⟨Z1210,(R u20 Z2676 20),Z6046,(R Z7759 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),Z1818,(R u126 Z3302 126),(R Z6536 u28 28)⟩,⟨Z703,(R u121 Z2117 121),Z3854,(R Z6843 u28 28)⟩,⟨(R Z1070 u69 69),(R u43 Z2402 43),(R (R Z5569 u56 56) u120 120),Z7564⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u126 Z2816 126),Z6148,Z7810⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1604 u91 91) u127 127),(R u121 Z2959 121),Z6350⟩,⟨(R u26 Z459 26),Z1857,Z3425,Z6682⟩,⟨(R u80 (R u76 Z797 76) 80),Z2242,(R (R Z5033 u56 56) u120 120),Z6883⟩,⟨Z1123,(R u57 (R u53 Z2518 53) 57),(R (R Z5850 u56 56) u120 120),Z7628⟩⟩,⟨⟨(R u65 Z69 65),(R u99 (R u65 Z1701 65) 99),Z3117,Z6418⟩,⟨(R u80 (R u76 Z585 76) 80),(R u7 Z1986 7),Z3613,Z6774⟩,⟨(R u20 Z877 20),(R u76 Z2288 76),(R (R Z5424 u27 27) u91 91),(R Z7322 u28 28)⟩,⟨(R u71 Z1161 71),Z2610,(R Z5990 u28 28),Z7725⟩⟩,⟨⟨(R u71 Z321 71),(R Z1761 u102 102),(R u126 Z3203 126),(R Z6494 u28 28)⟩,⟨(R Z647 u69 69),(R Z2055 u56 56),Z3762,Z6816⟩,⟨(R u20 Z974 20),(R u62 (R u38 Z2362 38) 62),(R (R Z5483 u27 27) u91 91),Z7521⟩,⟨(R (R Z1231 u84 84) u120 120),Z2694,Z6058,(R Z7763 u28 28)⟩⟩,⟨⟨(R u71 Z364 71),Z1832,Z3326,(R Z6560 u28 28)⟩,⟨(R u7 Z722 7),Z2147,Z3868,Z6848⟩,⟨(R (R Z1075 u69 69) u117 117),Z2429,(R (R Z5640 u56 56) u120 120),Z7579⟩,⟨Z1487,(R (R (R Z2873 u117 117) u120 120) u127 127),Z6192,Z7814⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u121 Z2963 121),(R Z6362 u28 28)⟩,⟨(R u76 Z477 76),(R u38 Z1876 38),Z3501,Z6702⟩,⟨Z811,(R u43 Z2247 43),(R (R Z5209 u27 27) u91 91),(R Z6996 u28 28)⟩,⟨Z1127,(R u121 Z2547 121),Z5954,Z7662⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u38 Z1723 38),Z3121,Z6442⟩,⟨(R u80 (R u76 Z590 76) 80),(R u7 Z1997 7),Z3620,Z6797⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2318 u61 61),(R (R Z5429 u27 27) u91 91),Z7372⟩,⟨(R u71 Z1169 71),Z2620,Z6008,(R Z7736 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),(R u99 Z1792 99),(R u126 Z3207 126),Z6512⟩,⟨Z652,(R (R Z2079 u102 102) u120 120),Z3780,Z6830⟩,⟨(R u20 Z982 20),(R u62 (R u38 Z2368 38) 62),(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120),(R Z7528 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z2714 u84 84) u120 120),Z6080,Z7772⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z1836,Z3352,Z6580⟩,⟨(R u80 (R u71 Z739 71) 80),(R Z2161 u58 58),Z3876,Z6857⟩,⟨Z1088,(R (R Z2452 u107 107) u127 127),(R (R Z5705 u56 56) u120 120),(R Z7588 u28 28)⟩,⟨Z1498,(R u57 Z2945 57),Z6232,Z7849⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u80 Z1649 80),(R u126 (R u121 Z2997 121) 126),Z6392⟩,⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3550,Z6725⟩,⟨(R u65 Z845 65),Z2280,Z5241,(R Z7097 u28 28)⟩,⟨(R u7 Z1139 7),(R (R Z2582 u54 54) u58 58),Z5968,(R Z7695 u28 28)⟩⟩,⟨⟨(R Z268 u5 5),Z1741,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6450⟩,⟨Z606,(R u71 Z2013 71),Z3713,Z6804⟩,⟨(R (R Z943 u3 3) u27 27),Z2344,(R (R Z5437 u27 27) u91 91),Z7497⟩,⟨(R u71 Z1175 71),Z2661,Z6020,(R Z7744 u28 28)⟩⟩,⟨⟨(R u7 Z337 7),(R u99 (R Z1814 u67 67) 99),(R u63 Z3231 63),Z6526⟩,⟨Z683,Z2083,Z3806,Z6836⟩,⟨Z1023,(R u126 Z2386 126),Z5524,Z7537⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R u53 Z2740 53) u54 54) u61 61),Z6120,Z7803⟩⟩,⟨⟨(R u1 Z389 1),(R u99 Z1846 99),Z3373,Z6622⟩,⟨(R u71 Z751 71),Z2177,Z3880,Z6861⟩,⟨Z1105,(R Z2475 u64 64),Z5777,(R Z7593 u28 28)⟩,⟨(R u126 Z1541 126),(R u121 Z2949 121),Z6252,(R u126 Z1541 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1601 u91 91) u127 127),(R u121 Z2956 121),Z6276⟩,⟨(R u65 Z431 65),(R u99 Z1851 99),Z3386,Z6668⟩,⟨(R u80 (R u76 Z791 76) 80),Z2188,(R (R Z4953 u27 27) u91 91),Z6876⟩,⟨Z1114,Z2501,(R (R Z5829 u56 56) u120 120),Z7607⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1695 65),Z3106,Z6408⟩,⟨(R u80 (R u76 Z579 76) 80),(R u38 Z1937 38),Z3596,Z6746⟩,⟨Z859,Z2285,(R (R Z5300 u56 56) u120 120),(R Z7217 u28 28)⟩,⟨(R u7 Z1148 7),Z2602,Z5984,Z7708⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z1758,(R u126 Z3200 126),Z6476⟩,⟨Z631,(R u71 Z2023 71),Z3739,Z6810⟩,⟨(R (R Z969 u67 67) u91 91),(R u62 Z2354 62),(R (R Z5448 u27 27) u91 91),Z7518⟩,⟨Z1222,(R u20 Z2681 20),Z6050,(R Z7760 u28 28)⟩⟩,⟨⟨(R u71 Z361 71),Z1829,(R u126 Z3303 126),(R Z6538 u28 28)⟩,⟨Z705,(R u121 Z2119 121),Z3859,(R Z6844 u28 28)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u63 Z2404 63),(R (R Z5595 u56 56) u120 120),Z7566⟩,⟨Z1461,Z2825,Z6160,Z7811⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1605 u91 91) u127 127),(R u121 Z2960 121),Z6352⟩,⟨(R Z462 u12 12),Z1860,Z3427,Z6688⟩,⟨(R u80 (R u76 Z802 76) 80),(R u43 Z2243 43),(R (R Z5039 u56 56) u120 120),(R Z6961 u28 28)⟩,⟨Z1124,(R u121 Z2535 121),(R (R Z5854 u56 56) u120 120),Z7632⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1703 65),Z3118,Z6428⟩,⟨(R u76 Z586 76),(R u7 Z1987 7),Z3615,Z6793⟩,⟨(R u26 (R u20 Z879 20) 26),Z2295,(R (R Z5425 u27 27) u91 91),Z7344⟩,⟨(R u71 Z1163 71),Z2611,(R Z5992 u28 28),Z7727⟩⟩,⟨⟨(R u71 Z322 71),Z1762,(R u126 Z3204 126),(R Z6496 u28 28)⟩,⟨(R Z649 u69 69),Z2061,Z3763,Z6817⟩,⟨(R u20 Z976 20),(R u62 Z2364 62),(R (R (R (R Z5485 u27 27) u56 56) u91 91) u120 120),(R Z7522 u28 28)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2695,Z6060,(R Z7764 u28 28)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z1833,Z3333,(R Z6562 u28 28)⟩,⟨(R u7 Z725 7),Z2151,Z3873,Z6852⟩,⟨Z1076,(R (R Z2448 u107 107) u127 127),(R (R Z5669 u56 56) u120 120),Z7584⟩,⟨Z1495,(R (R (R Z2875 u117 117) u120 120) u127 127),Z6212,Z7838⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u121 Z2964 121),(R Z6364 u28 28)⟩,⟨(R u76 Z479 76),(R u53 (R u38 Z1879 38) 53),Z3519,Z6708⟩,⟨(R u1 Z823 1),(R u43 Z2248 43),(R (R Z5216 u27 27) u91 91),(R Z6999 u28 28)⟩,⟨Z1128,(R u121 Z2548 121),Z5956,Z7663⟩⟩,⟨⟨(R u76 Z182 76),(R u38 Z1724 38),Z3123,Z6444⟩,⟨(R u80 (R u76 Z591 76) 80),(R u71 Z2007 71),Z3696,Z6798⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2319 u61 61),(R (R Z5433 u27 27) u91 91),Z7393⟩,⟨(R u71 Z1171 71),(R u99 Z2645 99),Z6010,(R Z7737 u28 28)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u99 Z1794 99),(R u126 Z3208 126),Z6514⟩,⟨Z657,(R (R Z2080 u102 102) u120 120),Z3782,Z6831⟩,⟨(R u20 Z983 20),(R u126 Z2377 126),(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120),(R Z7529 u28 28)⟩,⟨(R u121 Z1279 121),(R (R Z2715 u84 84) u120 120),Z6084,Z7785⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z1837,Z3353,Z6584⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z2162 u58 58),Z3877,Z6858⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2453 u107 107) u127 127),Z5768,(R Z7589 u28 28)⟩,⟨(R u126 Z1530 126),(R u57 Z2946 57),Z6240,(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1654,(R u121 Z3046 121),Z6394⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z1923 u69 69) u117 117),Z3563,Z6726⟩,⟨(R u65 Z847 65),(R u76 Z2281 76),(R (R Z5255 u56 56) u120 120),Z7105⟩,⟨(R u7 Z1141 7),(R Z2584 u58 58),Z5974,Z7699⟩⟩,⟨⟨Z290,Z1746,(R u126 Z3195 126),Z6452⟩,⟨Z609,(R u99 (R u71 Z2016 71) 99),Z3716,Z6805⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2345,(R (R Z5438 u27 27) u91 91),Z7499⟩,⟨Z1182,Z2666,Z6022,(R Z7746 u28 28)⟩⟩,⟨⟨(R u7 Z338 7),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6528⟩,⟨(R u80 Z689 80),(R u57 (R u43 Z2086 43) 57),Z3823,Z6837⟩,⟨(R Z1044 u5 5),(R u126 Z2390 126),(R (R Z5548 u56 56) u120 120),Z7558⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u53 Z2741 53) u54 54) u61 61),Z6124,Z7804⟩⟩,⟨⟨(R u1 Z392 1),(R u99 Z1847 99),Z3375,Z6628⟩,⟨(R u80 (R u76 Z785 76) 80),Z2180,Z3881,Z6862⟩,⟨Z1107,(R (R Z2477 u16 16) u64 64),(R (R Z5780 u56 56) u120 120),(R Z7594 u28 28)⟩,⟨(R u126 Z1546 126),(R u121 Z2951 121),(R Z6254 u28 28),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1602 u91 91) u127 127),(R u121 Z2957 121),Z6284⟩,⟨Z436,(R u99 Z1852 99),Z3388,Z6672⟩,⟨(R u80 (R u76 Z795 76) 80),(R u43 Z2196 43),(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),Z6878⟩,⟨Z1116,(R u57 Z2509 57),(R (R Z5840 u56 56) u120 120),Z7608⟩⟩,⟨⟨(R u65 Z67 65),(R u99 (R u65 Z1698 65) 99),Z3115,(R Z6412 u28 28)⟩,⟨(R u80 (R u76 Z583 76) 80),Z1977,Z3609,Z6756⟩,⟨Z864,(R u76 Z2286 76),Z5301,(R Z7252 u28 28)⟩,⟨(R u7 Z1149 7),Z2607,Z5986,Z7723⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1759 u102 102),(R u126 Z3201 126),Z6484⟩,⟨Z635,Z2030,Z3756,Z6814⟩,⟨(R u20 Z971 20),(R u62 (R u38 Z2356 38) 62),(R (R (R (R Z5451 u27 27) u56 56) u91 91) u120 120),Z7519⟩,⟨(R Z1229 u84 84),(R u20 Z2682 20),Z6052,(R Z7761 u28 28)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z1830,Z3319,(R Z6548 u28 28)⟩,⟨(R u7 Z719 7),(R u121 Z2128 121),Z3861,(R Z6845 u28 28)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u63 (R u43 Z2407 43) 63),(R (R Z5614 u56 56) u120 120),(R Z7568 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u63 (R u53 Z2836 53) 63),Z6168,Z7812⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1606,(R u121 Z2961 121),Z6358⟩,⟨(R u76 Z467 76),Z1870,Z3443,Z6694⟩,⟨(R u80 (R u76 Z803 76) 80),(R u43 Z2244 43),(R (R Z5054 u56 56) u120 120),(R Z6993 u28 28)⟩,⟨Z1125,(R u121 Z2541 121),(R (R Z5860 u56 56) u120 120),(R Z7647 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1704 65),Z3119,Z6430⟩,⟨(R u76 Z587 76),(R u7 Z1992 7),Z3616,Z6795⟩,⟨Z897,Z2310,(R (R Z5426 u27 27) u91 91),(R Z7357 u28 28)⟩,⟨(R u71 Z1165 71),Z2612,Z5996,Z7728⟩⟩,⟨⟨(R u71 Z330 71),(R Z1763 u102 102),(R u126 Z3205 126),Z6500⟩,⟨(R Z650 u69 69),(R (R Z2077 u102 102) u120 120),Z3775,Z6821⟩,⟨(R u20 Z977 20),(R u62 (R u38 Z2365 38) 62),(R (R Z5489 u27 27) u91 91),(R Z7526 u28 28)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2700,(R Z6062 u28 28),(R Z7765 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1834,Z3341,(R Z6564 u28 28)⟩,⟨(R u80 (R u71 Z733 71) 80),(R Z2157 u58 58),Z3874,Z6853⟩,⟨Z1077,(R (R Z2450 u107 107) u127 127),Z5680,Z7585⟩,⟨Z1496,(R (R Z2876 u120 120) u127 127),Z6224,Z7843⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u80 Z1638 80),(R u126 (R u121 Z2992 121) 126),Z6378⟩,⟨(R u76 Z481 76),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3521,Z6710⟩,⟨(R u65 Z840 65),(R u43 Z2250 43),(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),Z7031⟩,⟨(R u7 Z1135 7),Z2560,Z5960,(R Z7692 u28 28)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u38 Z1729 38),(R u126 (R u121 Z3156 121) 126),Z6446⟩,⟨(R u76 Z596 76),(R u99 (R u71 Z2010 71) 99),Z3707,Z6802⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2320 u61 61),(R (R Z5435 u27 27) u91 91),Z7490⟩,⟨(R u71 Z1172 71),(R u99 Z2649 99),Z6012,(R Z7742 u28 28)⟩⟩,⟨⟨Z334,(R u99 Z1797 99),(R u126 Z3209 126),Z6516⟩,⟨(R u80 Z679 80),(R Z2081 u120 120),Z3783,Z6834⟩,⟨(R u20 Z986 20),(R u126 Z2380 126),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120),(R Z7530 u28 28)⟩,⟨(R u121 Z1280 121),(R (R Z2718 u84 84) u120 120),Z6092,Z7794⟩⟩,⟨⟨(R u71 Z370 71),Z1838,Z3359,Z6592⟩,⟨(R u71 Z742 71),Z2164,Z3878,Z6859⟩,⟨(R (R Z1102 u30 30) u54 54),Z2454,(R (R Z5771 u56 56) u120 120),(R Z7591 u28 28)⟩,⟨(R u126 Z1535 126),(R u57 Z2947 57),Z6244,(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u99 (R u65 Z1689 65) 99),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6400⟩,⟨(R u80 (R u76 Z573 76) 80),(R u38 Z1925 38),Z3566,Z6735⟩,⟨(R u65 Z849 65),Z2282,(R (R Z5274 u56 56) u120 120),Z7126⟩,⟨(R u7 Z1143 7),(R (R Z2585 u54 54) u58 58),Z5976,Z7702⟩⟩,⟨⟨(R Z294 u69 69),Z1752,(R u126 Z3197 126),(R Z6456 u28 28)⟩,⟨(R Z620 u5 5),(R u71 Z2018 71),Z3733,Z6807⟩,⟨(R (R Z966 u67 67) u84 84),Z2346,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120),Z7500⟩,⟨(R u20 Z1193 20),(R u20 Z2670 20),Z6028,(R Z7754 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6532⟩,⟨(R u80 Z692 80),(R u57 (R u43 Z2095 43) 57),Z3830,Z6838⟩,⟨Z1051,(R u126 Z2393 126),Z5559,Z7561⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R u53 Z2743 53) u54 54) u61 61),(R Z6130 u28 28),Z7808⟩⟩,⟨⟨(R u1 Z398 1),(R u99 Z1848 99),Z3382,Z6656⟩,⟨(R u80 Z787 80),Z2183,Z3882,Z6869⟩,⟨Z1108,(R (R Z2480 u16 16) u64 64),(R (R Z5786 u56 56) u120 120),(R Z7595 u28 28)⟩,⟨Z1553,(R u121 Z2953 121),(R Z6256 u28 28),Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1603 u127 127),(R u121 Z2958 121),Z6292⟩,⟨Z440,(R u99 Z1854 99),Z3413,Z6680⟩,⟨(R u80 (R u76 Z796 76) 80),(R (R u43 (R Z2210 u35 35) 43) u59 59),(R (R Z5018 u56 56) u120 120),Z6879⟩,⟨Z1118,(R u57 (R u53 Z2512 53) 57),Z5841,Z7623⟩⟩,⟨⟨(R u65 Z68 65),(R u99 (R u65 Z1700 65) 99),Z3116,Z6416⟩,⟨(R u80 (R u76 Z584 76) 80),(R u7 Z1981 7),Z3611,Z6771⟩,⟨(R u26 (R u20 Z875 20) 26),(R u76 Z2287 76),(R (R Z5423 u27 27) u91 91),(R Z7256 u28 28)⟩,⟨(R u71 Z1158 71),Z2608,Z5988,Z7724⟩⟩,⟨⟨(R u71 Z320 71),(R Z1760 u102 102),(R u126 Z3202 126),Z6492⟩,⟨(R Z646 u69 69),(R u38 Z2041 38),Z3759,Z6815⟩,⟨(R u20 Z973 20),(R u62 Z2360 62),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120),Z7520⟩,⟨(R (R Z1230 u84 84) u120 120),(R u20 Z2686 20),Z6056,(R Z7762 u28 28)⟩⟩,⟨⟨(R u71 Z363 71),Z1831,Z3324,(R Z6554 u28 28)⟩,⟨(R u7 Z720 7),Z2145,Z3866,(R Z6846 u28 28)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u63 (R u43 Z2413 43) 63),(R (R Z5635 u56 56) u120 120),(R Z7578 u28 28)⟩,⟨Z1475,(R (R (R Z2872 u117 117) u120 120) u127 127),Z6188,Z7813⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z6360⟩,⟨(R u76 Z470 76),Z1871,Z3498,Z6700⟩,⟨(R u80 Z808 80),(R u43 Z2245 43),(R (R Z5208 u27 27) u91 91),(R Z6995 u28 28)⟩,⟨Z1126,(R u121 Z2542 121),(R (R Z5866 u56 56) u120 120),(R Z7648 u28 28)⟩⟩,⟨⟨(R u20 Z160 20),Z1712,Z3120,Z6440⟩,⟨(R u80 (R u76 Z589 76) 80),(R u7 Z1993 7),Z3619,(R Z6796 u28 28)⟩,⟨Z909,(R Z2316 u61 61),(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120),Z7368⟩,⟨(R u71 Z1167 71),Z2613,Z5998,Z7732⟩⟩,⟨⟨(R u71 Z331 71),(R Z1764 u102 102),(R u126 Z3206 126),Z6502⟩,⟨(R Z651 u69 69),(R Z2078 u102 102),Z3778,(R Z6829 u28 28)⟩,⟨(R u20 Z980 20),(R u62 Z2367 62),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120),(R Z7527 u28 28)⟩,⟨Z1235,Z2706,Z6068,(R Z7767 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1835,Z3351,(R Z6568 u28 28)⟩,⟨(R u80 (R u71 Z736 71) 80),(R Z2159 u58 58),Z3875,Z6854⟩,⟨Z1079,(R Z2451 u127 127),(R (R Z5695 u56 56) u120 120),Z7586⟩,⟨Z1497,(R (R Z2877 u117 117) u127 127),Z6226,Z7844⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u80 Z1640 80),(R u126 (R u121 Z2996 121) 126),Z6382⟩,⟨(R Z491 u90 90),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3531,Z6712⟩,⟨(R u65 Z843 65),Z2279,Z5227,Z7096⟩,⟨(R u7 Z1137 7),(R (R Z2581 u54 54) u58 58),Z5964,(R Z7693 u28 28)⟩⟩,⟨⟨(R u38 Z267 38),Z1740,(R u126 (R u121 Z3157 121) 126),Z6448⟩,⟨Z599,(R u71 Z2012 71),Z3708,Z6803⟩,⟨(R (R Z916 u84 84) u90 90),Z2342,(R (R Z5436 u27 27) u91 91),(R Z7491 u28 28)⟩,⟨(R u71 Z1174 71),(R u99 Z2658 99),Z6014,(R Z7743 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R u126 Z3210 126),Z6524⟩,⟨(R u80 Z680 80),(R (R Z2082 u102 102) u120 120),Z3801,Z6835⟩,⟨(R u20 Z989 20),(R u126 Z2384 126),Z5513,Z7536⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u53 Z2735 53),Z6100,Z7796⟩⟩,⟨⟨Z387,(R u99 Z1845 99),Z3372,Z6600⟩,⟨(R u71 Z745 71),Z2167,Z3879,Z6860⟩,⟨Z1103,Z2459,(R (R Z5776 u56 56) u120 120),(R Z7592 u28 28)⟩,⟨(R u126 Z1536 126),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6248,(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u65 Z1692 65),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6404⟩,⟨(R u80 (R u76 Z577 76) 80),(R u38 Z1928 38),Z3568,Z6737⟩,⟨(R u65 Z851 65),(R u76 Z2283 76),Z5292,(R Z7132 u28 28)⟩,⟨(R u7 Z1145 7),(R (R Z2586 u54 54) u58 58),Z5978,Z7703⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z1753,(R u126 Z3198 126),Z6460⟩,⟨(R Z623 u5 5),(R u99 (R u71 Z2021 71) 99),Z3737,(R Z6808 u28 28)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2348,(R (R Z5441 u27 27) u91 91),(R Z7512 u28 28)⟩,⟨(R Z1206 u56 56),(R u20 Z2675 20),Z6040,(R Z7755 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z6534 u28 28)⟩,⟨(R u80 Z693 80),(R u121 Z2115 121),Z3833,(R Z6840 u28 28)⟩,⟨Z1054,Z2401,(R (R Z5563 u56 56) u120 120),Z7562⟩,⟨(R u76 Z1439 76),(R (R (R u53 Z2744 53) u54 54) u61 61),(R Z6132 u28 28),Z7809⟩⟩,⟨⟨(R u65 Z418 65),(R u99 Z1849 99),Z3384,Z6664⟩,⟨(R u80 Z788 80),Z2185,Z3886,Z6874⟩,⟨Z1112,(R u80 Z2489 80),Z5817,(R Z7596 u28 28)⟩,⟨(R u63 Z1557 63),(R u121 Z2954 121),Z6260,(R u63 Z1557 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14248 ok14248)
