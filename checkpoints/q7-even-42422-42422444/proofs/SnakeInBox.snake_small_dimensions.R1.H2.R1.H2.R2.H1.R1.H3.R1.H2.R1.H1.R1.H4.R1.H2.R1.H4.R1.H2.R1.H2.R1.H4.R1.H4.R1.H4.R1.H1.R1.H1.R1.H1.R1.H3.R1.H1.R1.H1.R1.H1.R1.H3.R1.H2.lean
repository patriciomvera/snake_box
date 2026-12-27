import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28364 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 1080990363466727526) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 112163072344140) (lf 12819243183) (lf 12819243183)) (node (lf 8191327264458147414166) (lf 9150666047623862812768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147495)) (node (node (lf 1187975) (lf 1117009263874179096) (lf 1187975) (lf 1187975)) (node (lf 106115691372703) (lf 9150548930943806783542) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 10335420442) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 963870386419851398) (lf 119857237147720) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307497681093) (lf 13556842570) (lf 130307497681093) (lf 130307497681093)) (lf 3539301)) (node (node (lf 1335331) (lf 112155286896680) (lf 1335331) (lf 1335331)) (node (lf 62127843434569) (lf 1144039658134208584) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941677) (lf 999900283486847014) (lf 1941677) (lf 1941677)) (lf 123151745089547))) (node (node (node (lf 7158066364012550996100) (lf 123151745089560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 1080976072298594380) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 16443441240) (lf 53332287332425) (lf 53332287332425)) (lf 16577781943)) (node (node (lf 3288473613) (lf 1117015860944044056) (lf 3288473613) (lf 3288473613)) (node (lf 869299194036617376) (lf 15302393956) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862815) (lf 108862657576996) (lf 140202833862815) (lf 140202833862815)) (lf 3391797)) (node (node (lf 981871590588432522) (lf 1026943870812586080) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1663051) (lf 954875284074168396) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 891789699013197836) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 140203907735783) (lf 972874283515314224) (lf 140203907735783) (lf 140203907735783)) (lf 589831))) (node (node (node (lf 1237127) (lf 13690830872) (lf 1237127) (lf 1237127)) (node (lf 169328146415636) (lf 1035951071141085280) (lf 169328146415636) (lf 169328146415636)) (node (lf 1117015867454570708) (lf 91268860657676) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2089087)) (node (node (lf 14161191059) (lf 136349911810088) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 119860458373196) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 11409358890) (lf 53332690018337) (lf 53332690018337)) (lf 3408201)) (node (node (lf 4228112411) (lf 123156845821992) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 1117015865776078944) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 8191327227616722354196) (lf 57731273498665) (lf 57731273498665)) (lf 10470088728)) (node (node (lf 1035927981061849222) (lf 1080987063388209192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662138960) (lf 999917876880851032) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 16107266160))) (node (node (node (lf 86321394720901) (lf 119852807815192) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 118757188632596) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 116558232961156) (lf 14228357204) (lf 116558232961156) (lf 116558232961156)) (node (lf 1026937276964839618) (lf 123159664394326) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 12751339582) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 53328528744465) (lf 14630469672) (lf 53328528744465) (lf 53328528744465)) (node (lf 1062970472097415308) (lf 981902372551442504) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66527500509225) (lf 82470352060438) (lf 66527500509225) (lf 66527500509225)) (lf 136348502523928)) (node (node (lf 97318390243469) (lf 1008906383632629814) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 8486529212276024311894) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 118754235842640) (lf 2023669) (lf 2023669)) (lf 963886877550231636)))) (node (node (node (node (lf 1204357) (lf 100066027552792) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 126456723505254) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 9150666049822886068324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800663)) (node (node (lf 1302667) (lf 1026938369496236056) (lf 1302667) (lf 1302667)) (node (lf 140200551833775) (lf 9150566945342316298294) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 96767761055776) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 48930482233367) (lf 136349911810120) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120453701) (lf 131956831289446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008066820260036) (lf 122060286967896) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457383)) (node (node (lf 6644097059) (lf 126450682888232) (lf 6644097059) (lf 6644097059)) (node (lf 62128917192777) (lf 1117024657037197384) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676941) (lf 891803991053746214) (lf 15906676941) (lf 15906676941)) (lf 1409163))) (node (node (node (lf 4630683653) (lf 12886310936) (lf 4630683653) (lf 4630683653)) (node (lf 1080969475564880044) (lf 1026937274816561236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (lf 206716307161192)) (node (node (lf 5436219409) (lf 1144039658134208536) (lf 5436219409) (lf 5436219409)) (node (lf 106115221553312) (lf 13690830920) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699612367) (lf 11006705700) (lf 140202699612367) (lf 140202699612367)) (lf 3359031)) (node (node (lf 86322065875085) (lf 1080989265364385892) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175256455500754599946) (lf 1008922877649223764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941351) (lf 7231862348601457147924) (lf 135805726941351) (lf 135805726941351)) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 981902372551442472) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043744303020015894674) (lf 9150666036628746534988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 909834889216999492) (lf 16040911055) (lf 16040911055)) (lf 13691347020))) (node (node (node (lf 221195) (lf 15033171992) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 1117018063457157220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 111060070252556) (lf 1794139) (lf 1794139)) (lf 1720444884563509310)) (node (node (lf 12013756563) (lf 112161730035788) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 131955086458956) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315872) (lf 118759067680816) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211)) (node (node (lf 10805829787) (lf 136350985551912) (lf 10805829787) (lf 10805829787)) (node (lf 1495237412451287052) (lf 1026932871938015304) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500755017) (lf 7231871356900223533078) (lf 66527500755017) (lf 66527500755017)) (lf 196615)) (node (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330671253) (lf 9150611997831264501844) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 130854232637544) (lf 132507192107185) (lf 132507192107185)) (lf 12886007880))) (node (node (node (lf 112711552868493) (lf 131948912115736) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076626847213796245654) (lf 918834384642572342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 91269531746326) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178765)) (node (node (lf 30238650343447) (lf 15302099044) (lf 30238650343447) (lf 30238650343447)) (node (lf 8412670172895966150788) (lf 136353804124246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 111063828348996) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 123705863954589) (lf 16107044904) (lf 123705863954589) (lf 123705863954589)) (node (lf 6376005711) (lf 1117010363385823304) (lf 6376005711) (lf 6376005711)) (node (lf 16040878283) (lf 747687705076613156) (lf 16040878283) (lf 16040878283)) (lf 1278091)) (node (node (lf 792728653582860428) (lf 1573036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 1071975465952804952) (lf 2023651) (lf 2023651)) (lf 1035944471588290644)))) (node (node (node (node (lf 1335431) (lf 125354795368472) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 116559775957064) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 16442982432) (lf 66526426882133) (lf 66526426882133)) (lf 17114800375)) (node (node (lf 1433735) (lf 1008926169741606936) (lf 1433735) (lf 1433735)) (node (lf 1144019871287656606) (lf 8486529194683838267446) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451415) (lf 10738073632) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 1269787) (lf 963886878959517780) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 139654620758136) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008066820014244) (lf 6124994649384040972300) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408241)) (node (node (lf 15235063971) (lf 1008918473160097832) (lf 15235063971) (lf 15235063971)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1071947978161913894) (lf 69826572574823) (lf 69826572574823)) (lf 105565331185718))) (node (node (node (lf 11074183301) (lf 119858310889496) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564863632) (lf 1026938374328189014) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769369) (lf 134705074077790) (lf 66526963769369) (lf 66526963769369)) (lf 136905708437720)) (node (node (lf 96767761850508) (lf 1277992) (lf 96767761850508) (lf 96767761850508)) (node (lf 13356277955) (lf 15033172040) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194702) (lf 107763280150566) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 100067101294632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698520779) (lf 1144030866470584404) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720846502) (lf 8191093040436098662420) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3219847)) (node (node (lf 56628540153895) (lf 1117010363385823272) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452495) (lf 999907981276201030) (lf 140203773452495) (lf 140203773452495)) (lf 14362001419))) (node (node (node (lf 1269899) (lf 16643981336) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 12214403126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 87970862596116) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 140203773386943)) (node (node (lf 5704458261) (lf 12215091254) (lf 5704458261) (lf 5704458261)) (node (lf 97926090784102505085681668) (lf 119860995244116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 13289062470) (lf 123710025179297) (lf 123710025179297)) (lf 3211601)) (node (node (lf 10671579287) (lf 1008906378532012072) (lf 10671579287) (lf 10671579287)) (node (lf 112713566560397) (lf 963886874261880904) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 972878684648833046) (lf 62129454227529) (lf 62129454227529)) (lf 9060286488)) (node (node (lf 1333122667527872548) (lf 1144040757645852712) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 9003002017000365523092) (lf 9372062998708729348180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175169712) (lf 972885277557784644) (lf 16175169712) (lf 16175169712)) (lf 116557292929096))) (node (node (node (lf 112711552966797) (lf 1008918473160097816) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886417590) (lf 1144014369366540342) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 108861718052886) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 17046929534) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630151028807) (lf 131956025983066) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859779) (lf 13154189380) (lf 1859779) (lf 1859779)) (lf 3440993)) (node (node (lf 123708011454621) (lf 116561118134312) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449862223) (lf 1144034160575987784) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248842) (lf 882795693897973796) (lf 130857723248842) (lf 130857723248842)) (lf 100064618266664)) (node (node (lf 1062946280693858444) (lf 14362706006) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 8855473103149164445786) (lf 122610110881943) (lf 122610110881943)) (lf 1859763) (lf 1035945571099918422)))) (node (node (node (node (lf 1597579) (lf 139648446742552) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 139649520484424) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348761) (lf 2007224) (lf 53332287348761) (lf 53332287348761)) (lf 17114783975)) (node (node (lf 1695919) (lf 1144034160575987736) (lf 1695919) (lf 1695919)) (node (lf 106115691389105) (lf 14228652116) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 91270471270436) (lf 140202833862875) (lf 140202833862875)) (lf 3457321)) (node (node (lf 711654513434574986) (lf 1117009266290393172) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57730333745221) (lf 126456722931784) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903)) (lf 3506545)) (node (node (lf 12013887651) (lf 963886874261880872) (lf 12013887651) (lf 12013887651)) (node (lf 14698586323) (lf 8265123241897275113548) (lf 14698586323) (lf 14698586323)) (node (lf 16175194343) (lf 972878686393663536) (lf 16175194343) (lf 16175194343)) (lf 1008906381149601846))) (node (node (node (lf 1105927) (lf 981884780365135896) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1026940573351444570) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 134704670769240) (lf 136904298930391) (lf 136904298930391)) (lf 2007277)) (node (node (lf 1812127763) (lf 123155772080168) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 16643981384) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918370892693662) (lf 122056931524646) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227975)) (node (node (lf 990879889489035404) (lf 112161729380392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8043708269824413548682) (lf 1026940574693621850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 101165002719252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 1080983764853276712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522401300) (lf 8486484175180238897236) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129856913489) (lf 972888582535184458) (lf 62129856913489) (lf 62129856913489)) (lf 15301640199))) (node (node (node (lf 1206973497100812292) (lf 139650862661656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 12349243412) (lf 122610379350171) (lf 122610379350171)) (lf 140203706269886)) (node (node (lf 117108525670533) (lf 1116992773615976502) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377247941) (lf 131955623329876) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958095008) (lf 14899675230) (lf 123709958095008) (lf 123709958095008)) (lf 3424597)) (node (node (lf 14966579351) (lf 1572904) (lf 14966579351) (lf 14966579351)) (node (lf 990904631520952460) (lf 1035944469373550664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 57731139051561) (lf 882787997316579350) (lf 57731139051561) (lf 57731139051561)) (lf 123154362794008)) (node (node (lf 783720904639398026) (lf 100067101442102) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232775720983) (lf 8486511197877514797142) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1071964470836527172) (lf 811091) (lf 811091)) (lf 126452897726536))) (node (node (node (lf 7527046286980976582794) (lf 963886874261880856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 10067181590) (lf 15101305037) (lf 15101305037)) (lf 3162391)) (node (node (lf 118209782210711) (lf 136352328024184) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821735768159698950) (lf 126458870415456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 122059079008326) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391845)) (node (node (lf 1008911880453079196) (lf 126456722931752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14966972615) (lf 1144037459110920264) (lf 14966972615) (lf 14966972615)) (node (lf 130857051963562) (lf 8191327236412815376420) (lf 130857051963562) (lf 130857051963562)) (lf 9060286504)) (node (node (lf 4228243495) (lf 15436447846) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 9371972933313251541088) (lf 122609976631495) (lf 122609976631495)) (lf 2007269) (lf 1035951068658057312))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160485757030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 116561118855252) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 9372063005305799114848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147479)) (node (node (lf 1302673) (lf 1144030862041055256) (lf 1302673) (lf 1302673)) (node (lf 140200686117047) (lf 8265123229802647207990) (lf 140200686117047) (lf 140200686117047)) (node (lf 8265136760400524181660) (lf 10335617050) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3408153)) (node (node (lf 7896026205551422750854) (lf 123155772080200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035945575395639430) (lf 131956697071716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497681061) (lf 14496235600) (lf 130307497681061) (lf 130307497681061)) (lf 3359079)) (node (node (lf 2617548835) (lf 116553870278696) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 1080990361923141704) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177957) (lf 101166210678822) (lf 16175177957) (lf 16175177957)) (lf 126452897726504))) (node (node (node (lf 1409392645) (lf 125351036780568) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833297) (lf 1117004869317623884) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 2007144) (lf 66526963769429) (lf 66526963769429)) (lf 16577650871)) (node (node (lf 5435957261) (lf 1144037459110920216) (lf 5435957261) (lf 5435957261)) (node (lf 106115624272048) (lf 15436611686) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610245099727) (lf 11006509092) (lf 122610245099727) (lf 122610245099727)) (lf 3473717)) (node (node (lf 88521223397525) (lf 1080987066341130336) (lf 88521223397525) (lf 88521223397525)) (node (lf 50033081294923) (lf 963882483328925772) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 6124994653782087483412) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 125905692565637) (lf 1080980466318344232) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 8781623053369664536624) (lf 140203907735759) (lf 140203907735759)) (lf 1105992))) (node (node (node (lf 1368199) (lf 14227767320) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 1117015864433901664) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 96766418878476) (lf 136354006221012) (lf 136354006221012)) (lf 69826975096895)) (node (node (lf 10403111059) (lf 139648446742568) (lf 10403111059) (lf 10403111059)) (node (lf 8338874188302428700867) (lf 123158993305676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 12349472816) (lf 53332689952801) (lf 53332689952801)) (lf 3457353)) (node (node (lf 6375596059) (lf 125355869110312) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 1080990367291932774) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 972858890352525332) (lf 66528037642343) (lf 66528037642343)) (lf 10469179403)) (node (node (lf 1035927981531652230) (lf 1117015860944044072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 1657386792662138928) (lf 118759604682840) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 16643981323))) (node (node (node (lf 95117487743109) (lf 123151745351704) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010591510958326464662) (lf 954868686333313078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 9932963860) (lf 120410684874907) (lf 120410684874907)) (lf 3482023)) (node (node (lf 954848892909928580) (lf 14362574934) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 954875284410613892) (lf 125358687682646) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504023779) (lf 122058542137406) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 1297054836638023696) (lf 15033172008) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1695823) (lf 1008923970718318664) (lf 1695823) (lf 1695823)) (node (lf 16040960203) (lf 972859989864153110) (lf 16040960203) (lf 16040960203)) (lf 139647037456408)) (node (node (lf 130304007577765) (lf 1026920782142144566) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 9371972927815693402198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 1071975465952673872) (lf 2007267) (lf 2007267)) (lf 1008922871206674439)))) (node (node (node (node (lf 1335429) (lf 1277976) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 136352328155256) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 9372026978707803340900) (lf 1777753) (lf 1777753)) (lf 8523800631)) (node (node (lf 1433739) (lf 1035945568885194776) (lf 1433739) (lf 1433739)) (node (lf 140200551833759) (lf 8486511180285328752694) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701911) (lf 12349341728) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 48930482233365) (lf 139648446742600) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166964805) (lf 136354877866086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008066820260004) (lf 14496366680) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391)) (node (node (lf 11208532131) (lf 131948912115752) (lf 11208532131) (lf 11208532131)) (node (lf 53331750363153) (lf 1144046255204073544) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 8191246172719034187814) (lf 15906676909) (lf 15906676909)) (lf 125355869110283))) (node (node (node (lf 10000375941) (lf 11543314456) (lf 10000375941) (lf 10000375941)) (node (lf 1080961229026328720) (lf 1035944474071318612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426865689) (lf 134703329247300) (lf 66526426865689) (lf 66526426865689)) (lf 206716307161176)) (node (node (lf 10805715085) (lf 1080990361923141656) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 14227767368) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 130852890460196) (lf 140202699612319) (lf 140202699612319)) (lf 3408183)) (node (node (lf 88521223348365) (lf 1144039660147687524) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 1035944475413495892) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 7305649324896429572116) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 125355399856260) (lf 1008923970718318632) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 107764488208452) (lf 16040911023) (lf 16040911023)) (lf 14227767307))) (node (node (node (lf 352267) (lf 15301640216) (lf 352267) (lf 352267)) (node (lf 105015777091763) (lf 1144039661221429348) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 9395896332) (lf 52232909840411) (lf 52232909840411)) (lf 140204310388959)) (node (node (lf 14161240211) (lf 116559776546900) (lf 14161240211) (lf 14161240211)) (node (lf 42336097181701) (lf 136353133035596) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401054597152) (lf 11812012080) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391821)) (node (node (lf 10805829783) (lf 139649520484392) (lf 10805829783) (lf 10805829783)) (node (lf 1495239061920055308) (lf 1035940071326974024) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 66527500754985) (lf 7305658333195195957270) (lf 66527500754985) (lf 66527500754985)) (lf 196619)) (node (node (lf 57727649128487) (lf 1144039658134208552) (lf 57727649128487) (lf 57727649128487)) (node (lf 9003002018649834406084) (lf 9371972926716181774420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175186156) (lf 882809987549134910) (lf 16175186156) (lf 16175186156)) (lf 117660630179926))) (node (node (node (lf 95118293049477) (lf 136347495497752) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 954863182198407222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 96767089967126) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195149)) (node (node (lf 47830836387863) (lf 15436316774) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026937276964839556) (lf 139652339056726) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892579) (lf 13153992772) (lf 1892579) (lf 1892579)) (lf 3342687)) (node (node (lf 123708011454623) (lf 16643981352) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449747535) (lf 1144031961552699464) (lf 7449747535) (lf 7449747535)) (node (lf 16040878251) (lf 7305703376888051138596) (lf 16040878251) (lf 16040878251)) (lf 116558702215179)) (node (node (lf 1062946280693907620) (lf 1409096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 8486511200076538052698) (lf 119311441748119) (lf 119311441748119)) (lf 2023635) (lf 1117009264881107028)))) (node (node (node (node (lf 1597575) (lf 126454307012632) (lf 1597575) (lf 1597575)) (node (lf 62125695639569) (lf 117659287601224) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603545) (lf 16443015204) (lf 48934106603545) (lf 48934106603545)) (lf 16712130791)) (node (node (lf 1695879) (lf 1026940568519524376) (lf 1695879) (lf 1695879)) (node (lf 1144019871287591070) (lf 9371981917422762115126) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105784551419033653416149022) (lf 118757993938976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 1026937273742819412) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57730333745223) (lf 112163071557704) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 8191093036038052151308) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 11476983971) (lf 1026932871938015272) (lf 11476983971) (lf 11476983971)) (node (lf 6107603027) (lf 8265105227498765598796) (lf 6107603027) (lf 6107603027)) (node (lf 69826572574799) (lf 972868785957175334) (lf 69826572574799) (lf 69826572574799)) (lf 100064618414134))) (node (node (node (lf 13221666949) (lf 125355869110296) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1035945573582946390) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 16443179112) (lf 66526426767385) (lf 66526426767385)) (lf 136905708437688)) (node (node (lf 1204243) (lf 12886179880) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 15301640264) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 108862791794726) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 1409064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893198019) (lf 981902379396579414) (lf 13893198019) (lf 13893198019)) (node (lf 1071983720075411622) (lf 738671709728833556) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 1008926169741606952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531272257522516036) (lf 9150548947436481200212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452463) (lf 108864000032838) (lf 140203773452463) (lf 140203773452463)) (lf 14630469639))) (node (node (node (lf 1400971) (lf 17046683672) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 90169885884436) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 140204243271902)) (node (node (lf 5704425477) (lf 100066027700278) (lf 5704425477) (lf 5704425477)) (node (lf 117111747289283) (lf 123159530176596) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961569) (lf 13557497930) (lf 123709890961569) (lf 123709890961569)) (lf 3244369)) (node (node (lf 12819095707) (lf 1026920777309929512) (lf 12819095707) (lf 12819095707)) (node (lf 121509793800333) (lf 981901273039798344) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 999900282413105174) (lf 62129454227497) (lf 62129454227497)) (lf 112159246352408)) (node (node (lf 11745468587) (lf 1117024657037197352) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834291348) (lf 8412697199984778100822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974947) (lf 107759119499332) (lf 974947) (lf 974947)) (lf 117656804573256))) (node (node (node (lf 6346382602072256233604) (lf 1026932871938015256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 136352328261814) (lf 8412634131997808754742) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 10066984982) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 12886179912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630687899719) (lf 136354072559706) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 111063962566726) (lf 1859747) (lf 1859747)) (lf 3490145)) (node (node (lf 123708011454609) (lf 119859653066792) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198023) (lf 1026943867054456904) (lf 13893198023) (lf 13893198023)) (node (lf 130857723248810) (lf 8191246171619522560036) (lf 130857723248810) (lf 130857723248810)) (lf 100059182333963)) (node (node (lf 3288719399) (lf 14631141466) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415303) (lf 9150621008329054142554) (lf 135804250415303) (lf 135804250415303)) (lf 1728691) (lf 1080981567373705302)))) (node (node (node (node (lf 1335443) (lf 11543052312) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 954875282731991116) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882121) (lf 16443277380) (lf 66526426882121) (lf 66526426882121)) (lf 17114783959)) (node (node (lf 7600842271574581133446) (lf 1026943867054456856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691389089) (lf 14362869846) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 96768029491236) (lf 123710025195679) (lf 123710025195679)) (lf 3178801)) (node (node (lf 8043492070650799079562) (lf 1008923974744932438) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333810761) (lf 131954281152584) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 101164465651724) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 8412724216084984234060) (lf 14295916739) (lf 14295916739)) (node (lf 17114734831) (lf 101166881767472) (lf 17114734831) (lf 17114734831)) (lf 1035927978913873974))) (node (node (node (lf 188423) (lf 1008906378532012056) (lf 188423) (lf 188423)) (node (lf 100067571941522) (lf 1035947772606201946) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930389) (lf 134705073422430) (lf 136904298930389) (lf 136904298930389)) (lf 2007261)) (node (node (lf 10134659219) (lf 125354795368488) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 17046683720) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 11140923430) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260743)) (node (node (lf 2214846487) (lf 116559775957032) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 1080983770222166106) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 7969885233938512265236) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)) (node (node (lf 127005875298467) (lf 1117012562409111592) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237843) (lf 8855419056655101018196) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129856913457) (lf 111063023288394) (lf 62129856913457) (lf 62129856913457)) (lf 15301640203))) (node (node (node (lf 9887797105876965343236) (lf 112155286896664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 125356540198966) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733439179) (lf 107762072190996) (lf 121510733439179) (lf 121510733439179)) (lf 1148553160883421374)) (node (node (lf 85771907383428) (lf 1573020) (lf 85771907383428) (lf 85771907383428)) (node (lf 117111747289221) (lf 136353669906516) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 1507432) (lf 123709958062240) (lf 123709958062240)) (lf 3473749)) (node (node (lf 14966841503) (lf 589864) (lf 14966841503) (lf 14966841503)) (node (lf 1062962225558880396) (lf 1080980466318344264) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642313) (lf 7969885235038023893014) (lf 66528037642313) (lf 66528037642313)) (lf 125353386082328)) (node (node (lf 97318390292645) (lf 954863188104085558) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 8855446079352376918102) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 108858631127110) (lf 811059) (lf 811059)) (lf 139646433034251))) (node (node (node (lf 7527046286980775231620) (lf 981901273039798296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16644571321) (lf 8265105215404137693238) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 12349292570) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 819742003734659206) (lf 112160655638600) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 118211393151171) (lf 131956428636256) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727339044) (lf 13288407110) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424613)) (node (node (lf 8265006124671624773776) (lf 131954281152552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16040714439) (lf 1035953265466703944) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 972867686445547556) (lf 1974509) (lf 1974509)) (lf 116557292929064)) (node (node (lf 7449468967) (lf 16107536496) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 8855473106447699329120) (lf 118211661586583) (lf 118211661586583)) (lf 2007253) (lf 1080987064931844192))))) (node (node (node (node (node (lf 1106053) (lf 1117024658043895920) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 123158188621920) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 8855473108646722584676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147447)) (node (node (lf 1433745) (lf 981902372551442456) (lf 1433745) (lf 1433745)) (node (lf 140200686117039) (lf 8412697182392592056374) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 90170691190816) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 18143619768341) (lf 125354795368520) (lf 18143619768341) (lf 18143619768341)) (node (lf 1035945575865442438) (lf 136354743648356) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 125909316706469) (lf 14898937936) (lf 125909316706469) (lf 125909316706469)) (lf 3408231)) (node (node (lf 2886000675) (lf 119852807815208) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418185) (lf 1117019159478976584) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 1071957877524906022) (lf 16175177933) (lf 16175177933)) (lf 139646432772107))) (node (node (node (lf 4630618117) (lf 136347495235608) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607889) (lf 1144026467081896012) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332377) (lf 134700510019610) (lf 53332287332377) (lf 53332287332377)) (lf 2039929)) (node (node (lf 3288604689) (lf 1080989262411497496) (lf 3288604689) (lf 3288604689)) (node (lf 106115624272032) (lf 16107700336) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699612375) (lf 118758262374436) (lf 140202699612375) (lf 140202699612375)) (lf 3506485)) (node (node (lf 88521223397517) (lf 1144037461124431968) (lf 88521223397517) (lf 88521223397517)) (node (lf 50032947060803) (lf 1008918479602712652) (lf 50032947060803) (lf 50032947060803)) (node (lf 127008828350631) (lf 7231844334202947633172) (lf 127008828350631) (lf 127008828350631)) (lf 3424633)) (node (node (lf 94569074278532) (lf 1117009263874179112) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735727) (lf 999903583229689918) (lf 140203907735727) (lf 140203907735727)) (lf 1138760))) (node (node (node (lf 1630343) (lf 14362001432) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 1035953270164340836) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007638) (lf 107761535320076) (lf 136354476007638) (lf 136354476007638)) (lf 1720444884563640414)) (node (node (lf 12013723795) (lf 1409180) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 125358016593996) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 108863462883376) (lf 53332287299617) (lf 53332287299617)) (lf 3490121)) (node (node (lf 4228112407) (lf 126455380754472) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 981896874993221704) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454243913) (lf 7969732112650693017622) (lf 62129454243913) (lf 62129454243913)) (lf 9060024344)) (node (node (lf 8486322024707295297670) (lf 1035953265466703912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 9371954912317672259668) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792661942320) (lf 1071975470918910040) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 16644137080))) (node (node (node (lf 95118293082253) (lf 125351037042712) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925158) (lf 963875885588070454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 87970996813846) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 116558702747780) (lf 14631010394) (lf 116558702747780) (lf 116558702747780)) (node (lf 1026932878448541828) (lf 126458199326806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 12751536190) (lf 1876195) (lf 1876195)) (lf 3391835)) (node (node (lf 10625756950164884619280) (lf 15301640232) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436465227) (lf 1026938369496236104) (lf 5436465227) (lf 5436465227)) (node (lf 16040960171) (lf 972878684917268506) (lf 16040960171) (lf 16040960171)) (lf 1277959)) (node (node (lf 130304007577741) (lf 1116992774689718326) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 8855473100950141190230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 130849266532432) (lf 2007251) (lf 2007251)) (lf 1008922873824018516)))) (node (node (node (node (lf 1597573) (lf 10469572632) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 139650863038590) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (lf 7986798647)) (node (node (lf 1695883) (lf 1117010363385823256) (lf 1695883) (lf 1695883)) (node (lf 864796144030826654) (lf 8855446061760190873654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 107762877497376) (lf 69825498701903) (lf 69825498701903)) (lf 3244321)) (node (node (lf 10330573015638421454868) (lf 1008918477186793548) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 57729259987013) (lf 136355548954736) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099004218327990436) (lf 14899019870) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935)) (node (node (lf 11476967587) (lf 136347495497768) (lf 11476967587) (lf 11476967587)) (node (lf 101553310987325458780586000) (lf 1144050653250650184) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 891803992664358950) (lf 15906480301) (lf 15906480301)) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 116559775957016) (lf 11074117765) (lf 11074117765)) (node (lf 8855301943827497320592) (lf 1080980470345105492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769417) (lf 16443179088) (lf 66526963769417) (lf 66526963769417)) (lf 206716307046488)) (node (node (lf 11879456909) (lf 11544002600) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 14362001480) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 96768163708966) (lf 140202699579599) (lf 140202699579599)) (lf 3424567)) (node (node (lf 121506840682645) (lf 1080990364876013670) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893214411) (lf 1080980471687282772) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 738671708118220820) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 1026915284114751620) (lf 1026938369496236072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972369429) (lf 8265105231896812109908) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718415) (lf 107764488405060) (lf 17114718415) (lf 17114718415)) (lf 14228217940))) (node (node (node (lf 614411) (lf 15435874328) (lf 614411) (lf 614411)) (node (lf 101717107957927) (lf 1117024660526923888) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 9396092940) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140204310388927)) (node (node (lf 7748434236364146507923) (lf 125355869569124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042054213) (lf 139651667968076) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 130853695766576) (lf 123710025212121) (lf 123710025212121)) (lf 3457357)) (node (node (lf 12819112095) (lf 12214255656) (lf 12819112095) (lf 12819112095)) (node (lf 121509793849541) (lf 1117004865827602504) (lf 121509793849541) (lf 121509793849541)) (node (lf 57731273269289) (lf 747680006884605974) (lf 57731273269289) (lf 57731273269289)) (lf 1138712)) (node (node (lf 57727649128485) (lf 1080990361923141672) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406036) (lf 8855473099850629562452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990128) (lf 891820485338775620) (lf 132507124990128) (lf 132507124990128)) (lf 125357211574372))) (node (node (node (lf 112710479093893) (lf 139646433034264) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 1008906378532159542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 12349259798) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301)) (node (node (lf 47832447000599) (lf 16107405424) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 118760409858116) (lf 15504007363) (lf 15504007363)) (lf 3375457)) (node (node (lf 106113677893777) (lf 17046683688) (lf 106113677893777) (lf 106113677893777)) (node (lf 5302214727) (lf 1008926169741606984) (lf 5302214727) (lf 5302214727)) (node (lf 16040681643) (lf 101166076461092) (lf 16040681643) (lf 16040681643)) (lf 119857237147659)) (node (node (lf 1062946280693907596) (lf 13691617356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881991) (lf 8855464095949909688410) (lf 122610110881991) (lf 122610110881991)) (lf 2023603) (lf 1008923973335646294)))) (node (node (node (node (lf 1204363) (lf 131951865233432) (lf 1204363) (lf 1204363)) (node (lf 1369121227842846736) (lf 123156845822024) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287348809) (lf 16443031590) (lf 53332287348809) (lf 53332287348809)) (lf 16712130775)) (node (node (lf 1433759) (lf 1035947767908483096) (lf 1433759) (lf 1433759)) (node (lf 9371810785588483047582) (lf 1572936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195735) (lf 122056528871456) (lf 123710025195735) (lf 123710025195735)) (lf 3375401)) (node (node (lf 120407194837147) (lf 1035944472997576788) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933703852101) (lf 116561118134344) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 828759097855049740) (lf 61029942616135) (lf 61029942616135)) (lf 3457393)) (node (node (lf 12013854883) (lf 1080976068271767592) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 8412679180088710447180) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574767) (lf 972870984980430890) (lf 69826572574767) (lf 69826572574767)) (lf 954863185621057590))) (node (node (node (lf 13221798021) (lf 131952938975256) (lf 13221798021) (lf 13221798021)) (node (lf 450611) (lf 1144031964640034902) (lf 450611) (lf 450611)) (node (lf 123709622509781) (lf 134703328591940) (lf 123709622509781) (lf 123709622509781)) (lf 1121531563521802424)) (node (node (lf 1543675923) (lf 10469572648) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 15435874376) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194654) (lf 11140726822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195205)) (node (node (lf 990879889489084556) (lf 12886310952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14698537163) (lf 1008923977160851542) (lf 14698537163) (lf 14698537163)) (node (lf 1108012517094375590) (lf 747678908983590932) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 1026940568519524392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522515988) (lf 9371909876321398472788) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372026984762097385646) (lf 1071965575314260038) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 14630469643))) (node (node (node (lf 1663115) (lf 117660629778456) (lf 1663115) (lf 1663115)) (node (lf 135802505339063) (lf 116560447045686) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350227) (lf 91269397528596) (lf 122610379350227) (lf 122610379350227)) (lf 140204243271870)) (node (node (lf 10182981044251920580612) (lf 954863187030343734) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125907840311491) (lf 125358553464916) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958095064) (lf 1507408) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 14966579355) (lf 1035927976698888232) (lf 14966579355) (lf 14966579355)) (node (lf 130305886822541) (lf 1008922871206674504) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 101165136936982) (lf 66527500738633) (lf 66527500738633)) (lf 116557292929048)) (node (node (lf 11611234467) (lf 12215222326) (lf 11611234467) (lf 11611234467)) (node (lf 1761367) (lf 8486484176279750525014) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 972885278631592004) (lf 974931) (lf 974931)) (lf 123154362794056))) (node (node (node (lf 7526974222789667537028) (lf 1080976068271767576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261814) (lf 9371864823832450269238) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 118757322850326) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 100615985488019) (lf 125357211746404) (lf 100615985488019) (lf 100615985488019)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 13288210502) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 864779649745649808) (lf 123158187999272) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972619) (lf 1035951066443415624) (lf 14966972619) (lf 14966972619)) (node (lf 130857723052202) (lf 999889283538616356) (lf 130857723052202) (lf 130857723052202)) (lf 327687)) (node (node (lf 7449485359) (lf 15033794656) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 9371981937213971415130) (lf 119311441649815) (lf 119311441649815)) (lf 1108019663920054450) (lf 1117010364392734806)))) (node (node (node (node (lf 1597587) (lf 327704) (lf 1597587) (lf 1597587)) (node (lf 132504104607919) (lf 963882481986748492) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106505241) (lf 16443293766) (lf 48934106505241) (lf 48934106505241)) (lf 17114783927)) (node (node (lf 1187857) (lf 1035951066443415576) (lf 1187857) (lf 1187857)) (node (lf 106115691323553) (lf 14631305306) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862871) (lf 12349374500) (lf 140202833862871) (lf 140202833862871)) (lf 3309873)) (node (node (lf 981871590655615114) (lf 1008926173768187994) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 99135754527527676485877828) (lf 136352327729224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214782563847118798918) (lf 972878683977744396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506547)) (node (node (lf 1351717) (lf 1008922871206674472) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 16175194319) (lf 7305766433879904206896) (lf 16175194319) (lf 16175194319)) (lf 1116992772206690358))) (node (node (node (lf 319495) (lf 1572888) (lf 319495) (lf 319495)) (node (lf 417813) (lf 1080983768879988826) (lf 417813) (lf 417813)) (node (lf 1117015867454570708) (lf 81373255860236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1941725)) (node (node (lf 10403094675) (lf 126454307012648) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 116561923440716) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 108863060230186) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 6375612447) (lf 117659287601192) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 1117012567241195610) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 972858889278717972) (lf 66527500755045) (lf 66527500755045)) (lf 3473791)) (node (node (lf 819750800901554310) (lf 1026943867054456872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530437) (lf 8412724220483030745172) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 118759604551760) (lf 62129856716849) (lf 62129856716849)) (lf 15435874315))) (node (node (node (lf 9887797105876965343236) (lf 116553870278680) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841239) (lf 131953610063926) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 108861583835156) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 954848892909928580) (lf 1278024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311429) (lf 139652204838996) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709823844512) (lf 15973417070) (lf 123709823844512) (lf 123709823844512)) (lf 3490133)) (node (node (lf 8191210140627843104918) (lf 13690830888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1062970472097464460) (lf 1117009263874179144) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528037642281) (lf 891795196571336726) (lf 66528037642281) (lf 66528037642281)) (lf 126452897726488)) (node (node (lf 97318390292621) (lf 963870387358842934) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 1071965570347958342) (lf 679987) (lf 679987)) (lf 963882479503720524))) (node (node (node (lf 81605370723245044590002182) (lf 1008922871206674456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 8412679167994082541622) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 107762474844186) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 963857191810515078) (lf 116558702215240) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 127008023044291) (lf 136354475212896) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 130855172161606) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 1008911880453079184) (lf 136352327729192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040845519) (lf 1080989262411497544) (lf 16040845519) (lf 16040845519)) (node (lf 1941733) (lf 891813892429758502) (lf 1941733) (lf 1941733)) (lf 117656804573224)) (node (node (lf 11879702699) (lf 16644407416) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (lf 2023543) (lf 1117015861950873696))))) (node (node (node (node (node (lf 1138821) (lf 11544002584) (lf 1138821) (lf 1138821)) (node (lf 12819226795) (lf 125357211877476) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061472918) (lf 9150621013826612281444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800679)) (node (node (lf 1695889) (lf 1008923970718318616) (lf 1695889) (lf 1695889)) (node (lf 140200686117023) (lf 8855419040162426601526) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 91270202834976) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 48929945346069) (lf 126454307012680) (lf 48929945346069) (lf 48929945346069)) (node (lf 8486466157489704943750) (lf 139653278580836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 852048) (lf 130307497435301) (lf 130307497435301)) (lf 3424615)) (node (node (lf 3422871587) (lf 125351037042728) (lf 3422871587) (lf 3422871587)) (node (lf 62128917192781) (lf 1144040757645852744) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 882796793409601574) (lf 16175177901) (lf 16175177901)) (lf 1409035))) (node (node (node (lf 2483200005) (lf 1409048) (lf 2483200005) (lf 2483200005)) (node (lf 864788446912544912) (lf 981901278542774356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 134702523744288) (lf 66526426865737) (lf 66526426865737)) (lf 1693419988264484952)) (node (node (lf 5436088337) (lf 1117018059967332376) (lf 5436088337) (lf 5436088337)) (node (lf 106115624206496) (lf 16644571256) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610245099679) (lf 122056797306916) (lf 122610245099679) (lf 122610245099679)) (lf 3522869)) (node (node (lf 121506840682651) (lf 1035953269090599012) (lf 121506840682651) (lf 121506840682651)) (node (lf 12175202411205714526218) (lf 1026932878112227404) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726941383) (lf 6125057704176870785044) (lf 135805726941383) (lf 135805726941383)) (lf 3449251)) (node (node (lf 125355869642914) (lf 1144030862041055272) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 104465953521726) (lf 17114718439) (lf 17114718439)) (lf 13690830859))) (node (node (node (lf 106507) (lf 14630469656) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1080989266438127716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007636) (lf 108861046964236) (lf 136354476007636) (lf 136354476007636)) (lf 1720444884563640382)) (node (node (lf 14161207443) (lf 11544002632) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 11811815472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162443)) (node (node (lf 6375858207) (lf 131952938975272) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920104460) (lf 1008918473160097864) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454243881) (lf 8191093041535610290198) (lf 62129454243881) (lf 62129454243881)) (lf 11543830552)) (node (node (lf 26940786663461) (lf 1080989262411497512) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 8855464092651374805076) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792259289136) (lf 122058139566174) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 17046683659))) (node (node (node (lf 112710479126669) (lf 126450682888216) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 1144019870683217974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 90170020102166) (lf 999920078253867162) (lf 999920078253867162)) (lf 3383707)) (node (node (lf 1237015) (lf 15033663584) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 131955757547606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 108864805060676) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 106113677910173) (lf 15435874344) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436465223) (lf 1080981565829988424) (lf 5436465223) (lf 5436465223)) (node (lf 15906463915) (lf 882790196339834906) (lf 15906463915) (lf 15906463915)) (lf 1277963)) (node (node (lf 130303739076749) (lf 1144014372453990454) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110882003) (lf 9371981935014948159574) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 999917871512141912) (lf 2007219) (lf 2007219)) (lf 1008922871206674443)))) (node (node (node (node (lf 1204359) (lf 117658213859352) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 112161729380424) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 16442818572) (lf 48934106603593) (lf 48934106603593)) (lf 7986667575)) (node (node (lf 1302663) (lf 1144031961552699416) (lf 1302663) (lf 1302663)) (node (lf 1144019871287656622) (lf 9150593966940080570422) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701855) (lf 108862389141536) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 1261056275853262868) (lf 1080976071224852556) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 48933703852103) (lf 139654083887216) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074083391570215076) (lf 15972810856) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375473)) (node (node (lf 12013838499) (lf 954875276826345512) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 8486457149184428113996) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 91266445082662) (lf 1957999) (lf 1957999)) (lf 12214255627))) (node (node (node (lf 13221601413) (lf 117659287601176) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564880016) (lf 981902378054402134) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287234073) (lf 134704671424600) (lf 53332287234073) (lf 53332287234073)) (lf 136905775325369)) (node (node (lf 11879587985) (lf 100066027552808) (lf 11879587985) (lf 11879587985)) (node (lf 5033746499) (lf 14630469704) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579551) (lf 12349390886) (lf 140202699579551) (lf 140202699579551)) (lf 3309887)) (node (node (lf 121506840682637) (lf 1117019161895043174) (lf 121506840682637) (lf 121506840682637)) (node (lf 13758980291) (lf 1117009268706312276) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720846534) (lf 7969732111551181389844) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3187075)) (node (node (lf 125355869642884) (lf 1035945568885194792) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734814781461) (lf 8412679184486756958292) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718383) (lf 972886383511928902) (lf 17114718383) (lf 17114718383)) (lf 14362001415))) (node (node (node (lf 1155211) (lf 16107044888) (lf 1155211) (lf 1155211)) (node (lf 101717107957911) (lf 12886392886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 82473304375316) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140204310257855)) (node (node (lf 1220629) (lf 131952939335792) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 13154844740) (lf 123710025212065) (lf 123710025212065)) (lf 3490125)) (node (node (lf 14966595743) (lf 981884780365135912) (lf 14966595743) (lf 14966595743)) (node (lf 130305886871749) (lf 1144026463994478664) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 7969741119849947774998) (lf 66528037642341) (lf 66528037642341)) (lf 12886007832)) (node (node (lf 1333122667058085924) (lf 1117019159478976552) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 9002984002601856041108) (lf 9371981933915436531796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990128) (lf 909834883848290372) (lf 132507124990128) (lf 132507124990128)) (lf 126456723202150))) (node (node (node (lf 112711552835717) (lf 954875276826345496) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 1035927976699035702) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 107762206408726) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 16644276344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 47833655337027) (lf 125358956118106) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007331) (lf 122058944790596) (lf 15504007331) (lf 15504007331)) (lf 3408225)) (node (node (lf 123705863938193) (lf 12885491752) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 1026940568519524424) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 8191237164420267802660) (lf 15235375275) (lf 15235375275)) (lf 125354795368459)) (node (node (lf 1062944631225090188) (lf 14228488276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653084887) (lf 9371972930014716657754) (lf 135804653084887) (lf 135804653084887)) (lf 1859795) (lf 1026938371845161046)))) (node (node (node (node (lf 1335435) (lf 136349911810072) (lf 1335435) (lf 1335435)) (node (lf 1369155862660497424) (lf 131952938975304) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769431) (lf 16443113520) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743)) (node (node (lf 1695903) (lf 1080983764853276696) (lf 1695903) (lf 1695903)) (node (lf 1144019320927797406) (lf 13691781196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195727) (lf 10738270240) (lf 123710025195727) (lf 123710025195727)) (lf 3408169)) (node (node (lf 120407060603027) (lf 1080980469271363668) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874309) (lf 123158187999304) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 882806691430170636) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 15235080355) (lf 1117004865827602472) (lf 15235080355) (lf 15235080355)) (node (lf 14430150867) (lf 9371909871923351961676) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538181550126) (lf 101166881570864) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 963870384875814966))) (node (node (node (lf 882795696851353733) (lf 12214255640) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12282388643) (lf 1008926174841929818) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 134703731245130) (lf 136903762043093) (lf 136903762043093)) (lf 136905573990584)) (node (node (lf 1812111379) (lf 116558702215208) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 16107044936) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 118758396592166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211591)) (node (node (lf 990878240020267148) (lf 11543314472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14698504387) (lf 1026938375670366294) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720617126) (lf 972878684514615316) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 1035947767908483112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1531270608053633044) (lf 8412697198885266473044) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1974385) (lf 111063023091786) (lf 1974385) (lf 1974385)) (lf 15033524320))) (node (node (node (lf 1155085) (lf 119859653066776) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 96766955749396) (lf 122610379350219) (lf 122610379350219)) (lf 140204243140798)) (node (node (lf 117108525670547) (lf 1026920781068402742) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182403) (lf 126458065109076) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 14497022040) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391829)) (node (node (lf 12819095703) (lf 1144014369366392872) (lf 12819095703) (lf 12819095703)) (node (lf 1062970472097464516) (lf 1026937269984591944) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66527500738601) (lf 7969876227838769135638) (lf 66527500738601) (lf 66527500738601)) (lf 117656804573208)) (node (node (lf 11745452195) (lf 105565331488822) (lf 11745452195) (lf 11745452195)) (node (lf 52232775721031) (lf 8412724221582542372950) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 999906876395864132) (lf 974899) (lf 974899)) (lf 125353386082376))) (node (node (node (lf 7527046280383705464964) (lf 1144026463994478616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16644513974) (lf 8043735279319965663286) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 122055857782806) (lf 15101305045) (lf 15101305045)) (lf 3178773)) (node (node (lf 118209782145171) (lf 131954281513072) (lf 118209782145171) (lf 118209782145171)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 55531981545509) (lf 118760544075846) (lf 55531981545509) (lf 55531981545509)) (lf 3375461)) (node (node (lf 1008894837821505680) (lf 125357211287592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040714443) (lf 1117015860944044104) (lf 16040714443) (lf 16040714443)) (node (lf 129757540335786) (lf 90166933454884) (lf 129757540335786) (lf 129757540335786)) (lf 12886007848)) (node (node (lf 3154468903) (lf 15302230116) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415255) (lf 8855464099248444571744) (lf 135804250415255) (lf 135804250415255)) (lf 2040053) (lf 1026943869403299936)))) (node (node (node (node (lf 1597603) (lf 4832165912) (lf 1597603) (lf 1597603)) (node (lf 106114751766673) (lf 1026932876770050124) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882073) (lf 2007120) (lf 66526426882073) (lf 66526426882073)) (lf 16577781975)) (node (node (lf 2214731789) (lf 1080987063388209176) (lf 2214731789) (lf 2214731789)) (node (lf 106115288670369) (lf 15033958496) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862863) (lf 107763145932836) (lf 140202833862863) (lf 140202833862863)) (lf 3375413)) (node (node (lf 981870491076804746) (lf 1144034162589548634) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12101532535098593321028) (lf 139650862661704) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 108203214782563847118798886) (lf 101164465848332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 6778331173) (lf 1026937269984591912) (lf 6778331173) (lf 6778331173)) (node (lf 14698602707) (lf 9371954907919625748556) (lf 14698602707) (lf 14698602707)) (node (lf 16175194287) (lf 972874282441506864) (lf 16175194287) (lf 16175194287)) (lf 1572875))) (node (node (node (lf 581639) (lf 589848) (lf 581639) (lf 581639)) (node (lf 303125) (lf 1026943871886327904) (lf 303125) (lf 303125)) (node (lf 123159866687700) (lf 90169349013516) (lf 123159866687700) (lf 123159866687700)) (lf 16376496348)) (node (node (lf 12013707411) (lf 131951865233448) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 11409162282) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 2080595991) (lf 119858310889512) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 1026943873228505184) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498697) (lf 81370840432660) (lf 57731273498697) (lf 57731273498697)) (lf 3506559)) (node (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 8486511196778003169364) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129454063665) (lf 12348883024) (lf 62129454063665) (lf 62129454063665)) (lf 16107044875))) (node (node (node (lf 1207006482650996746) (lf 117653516124184) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 9932767252) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 116558702747794) (lf 13691486284) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377182341) (lf 119861129461846) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 108864402407486) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 1318945) (lf 14227767336) (lf 1318945) (lf 1318945)) (node (lf 8707854107422429315212) (lf 1144030862041055304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129453998121) (lf 999881586957221910) (lf 62129453998121) (lf 62129453998121)) (lf 131950455947288)) (node (node (lf 95119232770189) (lf 981884785868357686) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 9371954913417183887446) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666396739890462770) (lf 972886378143219782) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035940073541779532))) (node (node (node (lf 1187979) (lf 1026937269984591896) (lf 1187979) (lf 1187979)) (node (lf 11732696719070564040734) (lf 8486466144289054965814) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832803997) (lf 108861986488346) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 963870385950048390) (lf 117658213859400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 963883583311200390) (lf 139653010145376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603338648727093284) (lf 13556645962) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506533)) (node (node (lf 1008911880453062800) (lf 139650862661672) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 53331750412361) (lf 1117018059967332424) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941709) (lf 972878685722574886) (lf 1941709) (lf 1941709)) (lf 119856096297000)) (node (node (lf 11879702695) (lf 17047060606) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571270) (lf 9371981940512506298464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523817079) (lf 1144037459110920203))))))
set_option maxRecDepth 524288 in
private def p28364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b461a1805a9d9f11f41e64ecd85ca007c0d54ecb85620b8a764c01f05c93b1e2fb863e8cef03c433c86769d8b083c2da4ebf9d7e0a32761c2b1060d079e0f3863e9d830dec25a4ebf841e194a714c61b0ca51cde2c081ea8e6715fc31f4731856e0ad42fa472f8c36127432947278de6131a38ec0e10e3711fc09a4717872609ae16383b284c7098c2f6826a80bb011c02e407d807a01f2200c401080505060fc81408e1b00c471440ef827603ba383c031034906ce01e81b28227012408942f7807e0bda02cc04700b10c9e026832685eb00fc17a42f9807e0be20dcc03d037106d601e81b481e700ec07940f1807603c202dc04700b5017e023805e8df70e1c1a24329809a0ca237ac7270e0d1b2e39386fa8d8f1ccc36546b38e5e1b1a353c6b30d4d1a1635986848de71bd437946e18dea1b8236ec6f50db91b3e37a86ce8d8b1bd436247098e2e1c22366c7170d991b0e38b86c28dfb1c5c37e47038e6e1c6a375c7370e051ac635886ea8dd31ba438646b58e621ad22efc71d0bbd1c6e38d85de8d3700f434d4e8f80863a3a735c6151cd538ee0298e3a8673015419c407b809e01ea03bc04f00ed142e2fc850a837b010c0de41c5808607120e0c043038106fe02181be8387010c0e141d980a60762701c0531c050f362fd83cc8603011418040fb808203ea080c0410201040e020810280eb013c03a4073809e01ca03cc04f00f103fe02080fe81fb010407e45098bf21422288c5f90a2114362fc850c8a1f17e428743d38bf60f4a1e7c5fb079d0f2e2fd83ca87a317ec1e846338bee18ca31ac5f70c692f6e0288bda8237014408d411980a2046208fc051023d0c0e0228302860b011418242ff808a0bfa75ec6130c61387615c8e1c9bdf010c6f74ebb89e2008275cc57b0ba106a60d48eb78b1218fa75ac58d03d53ace2c683569d63053c2688176860f011418346438c8618aa757c4b709720e7c2354ead8b0207b2755c59b0cb11abe37486ae8d0f19a4397868681df02d408280ee9d53067c7004ea7831606aa337c3790a7106de2a2870e80bb19bc02e407d836e01f234dc1f70d351b2635b87310d9139d6111809a8cbf10d417141418282012405c82450d3919761e38446836f197c0db4003800601f473a865c9d4b01040ac83f101f93a8e0c681ec9d4302ec0d746bf8d621afa337c66f00f93a7e01681df1d3b06340d246718ce201f274dc2030b953a6631282769d2f121c5fc4e9587260eca749c0bd02713a4611081a49cdb12247364e8f83fe06f234cc7170d3139a61c9842b1cd1199633286dc9d1b38d42644e8b8bfe18a2744c7390dcb1ccc3724e87899238d431547258e4e1c9233ac67500f93a1637086f50e7d1b5e39986d69d0705c41534e818c12122c3244e7f82a60a5a731c53d1c011cd639b87351cc51c7e1be84b6835f01040ab81ae8d1f1c7c347469d807601f434e80f29cfb025c14b466b8e6219aa73dcdf50ded39de2ef8e770ded197e32f868e9cf305c4154466f8cde1cbc33446738ce601f235cc71f0d71085e10b807c8cf71c7c33d469d8cf6197e38f8672842f19d410b865f0d3919e639786789ceb1cc43384689814a058c03e8e750d110476028811c8e170a5c10082a88d23020c113467d8cfa1c2c3484e778e6e1c6a349c65f0d2506be12980fa834f069c00581ae82430144090469b830a06ca090c0c30241085610a807d0d3639d6397866e9ce7010c105818b03791c561e380e08cc7198c38a4df79bee189a738c00d003e06926fcc05102410a462ff8df8851f0a4404a828e9cdf025c1494e6d885a0e242ad8e369cd717ec21b8634832f06540cb85f49c7f120471f4e69876a1b7431586658cca1caa333c6670e69399e03383609ccb18042a486269cc717fc3244e618e461a8639986a08ccf199c390862a9cbf026425c4e5d8c2e17dc13786348c6317dc3184e5b8bfe18aa72cce1f0041395e36c83b49cab182c32446a98e6e1aa2729c4c70dae1ccc3774e518e6a1cdc34f4e4f87260ed2726c4730c7d392e07682468db31c9c36c4e498c221952723c41d18e91b8e39b86e29c8b02bc11346ad82e21372330c6610d5a091a721c2a71c83089410e809a9c7f05b403381349c7b178c7024e3b840e076271cc57f08e60cc41ab470f8c8a170439a87370e1d38de31384c71c6b1c9439386f09c6717e4284863d079538c62078e2f87220eca716c009003a0b8a705c2b91c1538ae584854b12d10c4e1898d03062233da189ce251a0e0c4c67a4e2981b6006c0d54e27810e025c0bb4e2586360c3c67d4e238e1619f2710c08d0126008270fc18f032217d2200c61f080201141b983009c3b01141b982fe9c37184430a84b09c33172c2e882031c2f0df404d4e1581820ea2709c47906b938462f485ef080505fe0a784b282f305fc04181789c1f163431f46378bee18da706c5f70c2218d2705c05506e60ce2203c4070bd6100225ac04505620c02258c4b5012e12c2704c58d1c0f1794702c4810c7d380e0c981d89c0318a427d8dff8e461be639986f89bfb17942c68dfb88f218fa6fcc6290c8e37de3908df58e6e1cd25edc0cb02352ec65d88bc108222f6a5d8c41708462ec26f9c561085a18b26f8c39b073a00826f7c193040a07126f6c487072a11326f5c415070637aa5cec38507122e726f5c2f30639) (ReplayFast.packedGroup 6 0x44e1598338816f02dc08950838c3a195222fc45f1bf142060cb81bc817304fc05c80f2a0ff0b042fa507d810201fc1598033004141ee0fb81b8a0f300cc1725077828a03ca83ac243048a0a5c670507382e61362838c1351e4202f46fc506f893a10d426a506d82d2416a489c81101a2244a835c7230df213e2834c5a120cf18643295065872e418e31185f4a0c3185c318505f859a0ee436d86df0dfa1a9c27e905d8bb6090282dc47b09b1416630e82830cad415e1cf84651efa1022730c2c90aaa13e22ebc54f0bae1bf427d85d30bb618a473082408baf1a8c39482410bae18a282ac14d1f69414e0cf82410d461a9437e86dd09f617641da50518bfe189a827c4210aa241361668f70a09717641d784fca09318f409a8133005601da823c33106bd411629f84e109f20d14821c6cf0dfd3dee2858509006a3dea820c4e503a615ca81fc62307fd40f6244844ca077163403881ec9dcb01540298ee4a0730a8c81bc2110b851b2e3658712a06740cc81ac055000e014c00b8ed9035540ce3c4804f00a616040f75031819e0902817c08d0116015402985e90c26184480e502d870a1702815c05500a211d423450298c2618ca813c4391fdd406602a80531db2013c00c80070afe4062812c6dd0765408e0278015000e01440708136a043160c31f501f89020d7280ec5770af215ec2da501b8b321732806c46f20191da63b48276a0330b9c1af5017809e001c0298017035607ba80ac04f00a607b40f4858b1fe93fe6027805304423fe2809c63d03d93ffe02780511ffd404623b84351ec5403e02a804f06b9403602a8051093211a2804c55d0c513ffe23d817102691da63b4871d053e17dc804847f0c7e1e2400380171ffe162c0d5500b8aa613ea804c04f002a001c029805101c204dc31e81ed0f11401e2128e4ea003015402884712001392e3078e4aa00b0e4420983b4a0071a9c36f471d809e005400380510e3a04c2800c39908d53ffe027805300a207a40f7829f1ffb18f409a4ffb809e001c02980170c7e3c940f74ff98b0e07b27fbc08b00fe08ba7fac007002e06aa7f9c39f094a11b2330c6610e753fc633283b49fdf185431a4fed811601fc1154feb8b36173a7f4c205032606fa364c1ff0d913f9e01780768337267c4c782c9130506660cc819b0be93f9637286ef09911b260c581be86530db415782f90d920ca27f1c4d10971130626084c51a093f8630386469fbf02bc7eec14d01353f6e23c834f0c7d3f660578fd7829e026a7eac37b06093f4e0fe81db1fa306340ec4fcf829a080414e828c9b3b0a7c14d8d9c9f9b347c0118d388e6b1cd43904fcb8a9e13fc7e4cdff0c513ef60208fbc9f8f00d476d4fc58c0a189a7e1c5c31f83198c3944e899d12113a7dfc5790afe0ce27dec045080d14861bd8652857b0fb415e86530a420c027ddc03101c13ee6100828c9f6f08041134fb580a6081c04d4fb38afe15ca7d8c20b03793ebe0648df89f5b00d40104fab89da3ea631085f49f4f054406181029f4b0fb47d1c37906093df61b98f7c9f43054c103828c9f3f0794118c0ad00ed08a6118808504513e7609781e69f37120403881389f33080414b4f97867a131a7cacf9109161b546fa86449e7309f479c4f9389c213ea7c8c391081a0ed27c7c51f0dd61bda7c6c6f30e7d3e2e36c873a9f1311dc31f4f8788ee0f2a7c2c6170c653e0e1cf846681cb02f408c40df81ca002406f4f8187320f2a7bfc57b0c7d3df615c830085d7160c2e842e185c200341754f7b85660b8a7bcc6310bd2142a7bbc48909913dd6238839907993dce1988f129ee31b5c37c84f90bb20eca1a4c2cf06913dbe2fc863e9edb0e641e84f6788e617fc272833108ca3d9c2b84f6b885a18aa7b4c397079d3d9e2c784850c893d962f7850b0a1200d415a82e29ec70e5c1e64f6185b2143a7afc4e50ae13d760b882a49eb711cc19884649eb31bbc2634f5789d20082228c48908a13d56395862a9ea701240268f351caf0e4c72b86e69ea3081c14946d18d6a1b427a7c0d907a13d3627484e700413d2e21183b3058a0d8273ac39908c9086e10d8e749e93169404d416982de05a404d4f478afa18fa7a2c5630c7d3d0e11082a69e8313942854f3f8442173a79ec04d008e3cee1c383469e73057c1524f378e4a18aa79ac39308a539fe1038e7e9e67013c055809a9e6300240d24f2f890238fc04d804f02693cb6239846a8d170ac417f416382c61a2c02c4f2b805e01d2794c03103553c9e011803b013e016407786798cf219a2792c5f903553c8e27585709e4311ec09c4f1f89460e7c2324f1d82a2030c08c4f1b8b1a0d7a78cc45f17b53c5e30d86549e2b054407d4f13873e11bc24a84649db315f476c4f118232047406584649e1f134c31f4ebb89e63aea786c5c904593c2e23e8f098bf618fa783c04f026d3c1623f863e9e0718743294f01893a135277fc2bd057617d277ec73105c53bee2d186529df30e4c22641b38d1e06ca77bc2030ca93bd630d849d0cad3bce0ac80fa9de315fc2bb4eef8b5a194a776c4e50a113bae2c2863e9dd3161c0f74e1782b6385a773c5b51dcb13ac2bb4ee38b3a026a770c03505c53b7e07e801d05fd3b760b2805b0d1719ac3454edb8e620b9a70bc20f1c2d3b6627285769daf13ac29a4ed58af615da769c37905fd)) (q (ReplayFast.packedGroup 6 0x4c00285fb0bf20b9a0c4c7830fee062468283090cba33ba0c4c78303121fdc3fc84cd18960c2484b50a38ea218fa84bd09719e20f1c3a85097801e001478480e098971fdc3c187f91a0d1ff667f834118951fe6188830d0cba33aa3fbc783008a33d486083170cba339a3a8c013000a0b9c2c482e28cbb0f1c84b41898ea21e0c85181890c6a1ff432e84450fee14de67883091a0d062685287510c6a1ff429b87f90a92062468545378c6a1ff402285370fda106c1898d0aa14b428c3a886350ffa1f9421390a5217f33b41848d02a14b1d4431a87fd0fca109c02282c50626429431650a3a17e1d4431a90a2a183011467d50a3808a1ff42228cfb0fef15242aa87f921461fda85fc04519ee06263a8863503114296852872283131d6421987fc830f06240c38702a17b31841878c5e8f071e0c62f4751897a1d1462f84bd0e8a01143a88cf4a15b1a8c34c81cea13f0c346754e658ec218ac732862d0bfa1d742aa909ea157138c28550758bde17a42024fefa15632ea3cec6c50e551d463a286350122023c0218041196a31cc8568d03085a108420a87eb0fea1d447f7862320ea1e72856c7450c6a1974675830d1a0d14de30f8fee8a6714dc2f485328fbf023c040817c8e8b01143a287df19a1429e1aa863ea147187c8494e918bfe1912402c3310ae11f7e31a87df085a10bc3b047df808a1d1467b804319660104638837f071618d40478081088a0f543ef8c8f02ee05f414d8cdf028a09140fc814118fe04940918c4718ba011c05a869c8fbf18d4022874519ee111c0208c71070633ec18b8ce70cba317408287610ea6155416c875a8fb3163403883608e8b18d41c487d9100a0c44187862d0e561bcc1848d0b0fa233c432e874518c51f66188830f0c6a342c2238311061e342c1848cf107861f4c611863e8fa7004c00285850b060b923e6c61921451f2e746862c8f23023c0078e0502351d4630d8fee8e8f11c431f4745a17a041426446358e8a1f3431a87470ea210dc3c847c9808a33441888cda8f0701143c14791811e02040be8045001e001407087c90f9e1f44082878398c60c4462e47518e8a1f2404787450e8e18d40498045008601043e9878309721f2c3e880ed0f221d4429a85370be2194413647d1808a010463c831118e11f3e0228c970622323a3cdc0450e9d1d4602287770f961f3c3a7c54d05e633ea3a3c74f0e8b1d143a887450c6a42f43ca85d104421d1a3ccc5830a111e5e11082a88f2b1d6485e83830b0a1d4a3bdcc5d0612316a3a2c7450ef3185c13786328e8b1f3431a8041001e00143bc87d10fae0c4463c87950e8a10dc07090a70ef51e5602087d7062231e41848cf1008632ec3178013000a00443ca909303560b9c65483c7038e318c6658105053e325a3cac7d70622010c65d800f000a1e641c183890f3606c41798797086e038485387948f37010463c8043197620043cd87df0b0a09142e8829919c91f5e3178045008600140088cb319f61f5c2af854d0392072c6508cc503563a4484988008faf01140208c71001e00143a2843701c21dec0688c5c8fa701143c98cf88fa318d43198783215a1e4e1888d0c8ef31f343c980410fa2010c6348041000a00443bc81b10fb2184c84987d70356067c63347d18086003c00280ed0fa6185421b87d101c2034462a8779000a00440d887d921261f5c0d5819f18a5325606883b88f9b1f3464a8d08a17b1d641c4875e8f9b1f3430a87d4a15f08d485750bb838e332285ccc6b020e315a857c4e11f26183473b47cd8f9a3fbc3ead0af0faa1fb421787d28fab106420e87d4a15f1d643a884150ead3fbe0228041072e10123e6c7cd0eb21d5421087508f9b1f3421484250fa91f363f2842f0fa11e663cc81b10ff11e0e049808f0c2a1f3231ac6350f06325664a8ce38c2a18c264ac093011e12e463bc6110c6118d63c18635008a01046848c7707b633e231ac0410f0601142038635215e34243e5804118ee09bc3ab87970212338c14d8c948c6b1e0c7f78041008a101c0218dc11b62354c6c083db0c6a184c30b87f10f2e06c43be4fef8126023c31a8fef0f9b184425c47838f9a1e0c68250b7820a31b285acc73020a317a84bc00f000a03823c1c093011e12dc25c843707de17dc66a8783212e42ce2398732a12f004c00282e3008a341c67a8ceb061a1f223c1c26f212e1e0a858c3c50c7d338e0208c77048a338a857c043197142b60228db08e4f1c9c39f50ab838e332a851c0450086168429b47cda12a18443e6826f21461e0e3bc804500860104009800519ea341c6398cb5061a1d1428c8ceb086e1e0c854d09305cd429e0688c62a14b1b5c1dc50a38f9a184484bc045008600140089097035606948498cf51a0e32d428c81cb0fb2331c2af822110011f3630887cd0eed428623f848105c5427e849875a8f9b1f24022804319ea341c65a85190ab21f3c84987cca13b321c0e58c88a137076c113509988ea18fa748c00500223a4413850979a0e328c02181c919691dc63ae875105e61d5a3a2c7450efa03b43b850958c2218ca849c0450086424627185349da3413c7ac468781a23e420a1c56d0ade14ba05bc0a30286112c7688687016d423e23a813885eb0ab418582f4a11b11fc1e5508b86f60c02844c4eb0af1421e04b808702f942162d484eb0a5d) (ReplayFast.packedGroup 6 0x16e3b080810022425c205805b0eb239942b3872a8103020406e8105212e102c06a8e650e561bcc39486c30ec212f42228011058a131c24287ed21821d742a4831e81ab020425e80dd020a057c3c190970702012c0228041002600143178635090a0f7c3ab843708120b8c3a8839f0f2218fc0b283e28103037408290970702012c00980050eb202043178439087642a43b8408181ba04143ac813b058a425c20580b50096004c002876100b60b9c221875507aa03c434086b101aa0204315836f0312124a06ac5fd0c02424c3ae4081a12e0374082876100b6110c3aa8011058a102c0258045008618ac39187290e421b5c3618df501021d8c322858f0a661d7428a831e81030114020861b093a10241c783b280b7016c00890970816012c06e80cf008a010c808835305b21dc41ef83e10eb614cc2aa858f0c4e1ca439086631bea19143b187cd0b821d7a02dd0970816012c06e80cf008a010c009800505c60b9432f843b06a61dc43b083df07c214cc849858f0c321d8c01cc6670c8900463c180dd0022041406a8759012200e43a98385214a1d7a01cc0dd0022041406a87590122029c09d804b06221e0c19d805b00463b72008c04b0622425c00880390f9e1e0c0478081002600140bb81a905c60b941e1863f0b1601dc62641a98f06120402dc63f06aa313201cc01100960c443c190970f9e00e4626822d06aa05c40fd4039a12e012c1888783002600141728c4d01020014116807702e2162c0fd40118096425c06e8381019e008c1bf81b3002240443e784d100720c446808793067e0f7c3ee403980ae15fc709401187861e0c009800500221f3c3ef829f0c7e1e5437082e5067616340d480a30622010c01c8cbb1996016c65446e181460c4402180390a0e32ec6808ccb19520cfc02d41b381d2425c260837e81d3004c002834f00bb15f4172405b830607cc0e3805b00ba19b407481b286ff1e0c3a8801300ae1b84002837f05c51b863a88013000a0b8c04780810dc2384c24081770f9d1b86009800505c61d441ae46af889212ca34dc1390235058e0d2850e813f027c0b1468d986a18fa0c4c393031119de1d485f48acf1bcc26543e3819e04c43a043818f9233521bfc34d0c7d0d4e808875682cb004c002835302c909fe1ef8756845b023c040800502ee01d426990a683f73c3c3ef40d5897a03520b2c3c305c503ae239835c8127180c1f186e11ea9012e02280dd19a2012c0498c8f01d633d425e8045008231c409d80b5020a03c433d868d014e0592075c045008231c406e8cd10096024c647813b016a0414078867b0d1a33d4053816501ab130c3a240b7813e016a049c04501aa33dc0208c71016a02dc67a87df008a0104638829b19be05140218cb3053e33140f9824501e619fc357827f0c8203ac05480930d3a05040238c7f024a311a049c045183a024c047836906fe0d941c08cf919e61fec25b84571efd02de02280d519ee02dc075817104f503ae021804519660104638808f0102003c758817519f20a7c14d8cc519be33d405483690282046463f40d5845a03541d58013000a01141d88ce705c612043a88045183a18fa06ac045008231c408380cf01d603546238c1d010200140fd807500e6163431f804506a60bc667a831519cd08b6022804118e2041c3a041fb808a010463881070816033c3aa875708fe3d8a06ac045008231c405a81fb18fe04fc33b80d483f7023c0078df881d7102c02280411eea1f842038485092a18d43f2842d0fd5012e0228cf50096389467b40d580460352048c013000a11dc178404b808a33d43ea80dd008231c46688c1d0026001485180ed020a03ac64784d309a233e431f804b0b1a162c17290c280970da4021804519660244040822d009607cc0fc81fb198a36747868cfc8097012c02180451966024401c80110ce61a3c34d81d91979012e022804b009a32f42b38cf2845b02440408045000a028c0548c47198a01dc2c2829f04591a6e0c281f70d361e6c0dc40b7808a134c60e843b016d428e3ea90a308ee011467a8c1d0c7e15fc3a983850af61d7a851c045183a431c23c80b7a146430a014c029016d3bae23c8eeaa18f1d540228013000a1d4c17182c719cd1f5e28485ef07a11f5602280dd19a20f54022804118e2307404780810faa33dc21f84450c6a430c67a83c3218e323c0be863f04de1f5c3ca50c7820a130c3ac40dd81ba430a862cc8d19220c2464750c3808a427e29b8ce719ea0c5c67d4537a13e14da860c0450086187c29a50bd861231ca84fc311213d3f067e085c09897160c38ac4e30a111976394862c89830f0c26040dd81ba003c002871518be19741888c628cbb011462e865d01b914762c8851c8feb199431647ed808a01042f785e908111e763ce831c89831e0c31f44bf8be617b420443d98c0618aa0c4c665076503761ec81890fea037425f8c4b098112fe0478081025a05da06ec00f000a11ec23b80dc87b306246258045090a3ef40208cf519ee31c425f83d909aa1fb23fac045217a31723f9c3df0fe6156c3fa44c1890a3ef40228041191e33dc2608c7107b21fb2852c7d30c7d06260c49097808a0c4c67d8c4b808a0c4c685804506260c3c68347f98e6a3a2a178c47905c506d62c3863e80bb07cc0c1805d00b60bc4336868f03691fde2d386548f07))) (q (q (ReplayFast.packedGroup 6 0x21aa894c133026e02ac03b51278016007c1714fa98bf2138c7d45123a2462eca892c423084e10ac43147e58902162403687e4a24710942148b76a2432f142188882a23b2ca42168b1497672284435842111011f561ba84b8810344743ea9115110202045d9511da246448488e5123975a2f0c20d8b54a24310442138b62a23f0bfc299511d96ee103c5ee4a938bfe18143008a92a2370dd41bb90c09f830e147e0511983fa02b4115511786fa05fa88ac431082e10b442f511380fe02240be871ca223444420f843316c54446431841b110d3c1e0288f0694cb18143018a64a21f0264043822aa21b0df432a510b813212ca810c5f9204144262438f591bd9441e24584170e4e3a42882c16d054d440e2f583bd0c6144062488e90a1ff3f0c74550fd8a6a14c487dc37b05fd07ee245841703f543e670f81a4a1ef04442295005872a401287ac15f026543ce2c48e04a1e316147634fe189123f82877c19f128143b631084ef0be943ae0cf8948a1d30e0c26350e789222f5a6ffcdff0c4d439630f85f4a1c711c41cc90e1806a00c41e841638b06058a820c5830b953cfe2c38f3ea04b409437f4935833e24d2733c4811ccd1ba682086268d7b1ba435e50df81a20ed286ec2b321b700d417350d9859e3dc286bc42920bd41ee83d86fea1ab067c4a550d389161912731c4e10c02398a868c2350c1a1c0a7abc5110a160b747ab50cf833e24ea74dce9b0ba1433626f819d0a15432e21f8630a1930e7c81f50c7812a05d2861c0d1101943063088652a0d7180483550a98b1e173a83fc2bf20fd429e208842317ad058e00f800d02c542961bb809a82c70b041598162a1470b8c2875097805a01d283dc6dd077141c60cf8f92a0d714f43145065859e38ba823c39307222f4a822c61b0be9410639186e51bd940663098538a01715842a489c4a00b12442264fe39fc62dcc219889a9fc710b421888649c6b132471a86269fc3122c5e94f4f88fa0b6c7a74f378bfe3cda7efc0bd01b53efe0b887d09eb31b947ac4f4b88463d2c3164f958846109c5bc49858aba156c4c24f8f81a23d9e11a82409cd303447344f5f803a00340704f558ba6189a7a5c4810e461b5c7a54f418dba1bfa78cc2c10566142278ac5431c8e1fbe3f7873a9e1f156c3134f0d82a2030c08d4f038bba0ed22e1c54f0b853b7639186289d631c8c3164ea989c6388a72bce571bed399638885c09c8f181c2c886449c4b1dc42e181c70a3d388e309852e9c0703b4723481981a220623e9c4250fa537de1c9903c86df0e8c2fa431386260dba6cec49117b134ce7b8872299fb00d40d54cbd8aae3aa2371c6e30dd9311e00681aa983b0ddc2e74803843e07c2400c09502f91cd639a862a8ff70bfc29c47f3806a0d823f8c1a30a1d1fbe3928e8a8fdb067c69947eb8b223f823f4c14901351f9616e83608fc307f411747df8e46189a3eec27705491f6630886568fab1084211840d16d11f4e210840d10bd1f4623d9070857b0fcc15e47cf8afe3d9a06ec53b01b9016e29e805a8a3b181c28e47cd859241123e4c6091f2905ee057817a8f3711cc82347958bf641923c9c2011fbd199e0a78fe2832b065433341a982aa06a205bc023016d1e4624087d88f171604820478388f240623bec14b01f91dc629d8f928ec7030c78a47618b063d02077c03b01dd1d7e2be8f5e855b0554156475d82aa3c623adc2051c051d661be87578412026a3aac37907da1a2a3a9c387098d1d462c087868e8b16042be878a8e8305c482d46e18c6618c4298852f041609441bc83ed0d161434369c18b03791b4606890048d77067c80546b98bd618c235bc28321051ad60ff81c28d63006c00481aa8ccf09340e0417b853e05ea32fc18b038118d619c8ed88acf17c429a44c189ca15f428544939f7e15ca22fc29f01e50f8e1be815b0ca212da0c2c18520f50e362528f8285eb154417a43818c42138c297437f86fe150c2ae898886ff26342a38b8486df341c7128d0a86a70bd45bf855d130d0bd62af855b13910b4616782cd13010ab6065845e84ff0e64233422d89de00820fdc5ff1bee19120d9c2931e060a320d4c37508c212da0c4c57f09e20cbc2b84165915a067c46640f3815e05d40be8227045e03c623d81b481d302ec12780fa81bb13847c985911f1d03560178072804b0c541a1802501460d9c15680d505ea1adc35c86b50da60b44212838c81ab0c541a180250146104c20c82d10da20e32040c4130832107c5e1405b8c02138483586288097120409c4005800a01043e88c72808b11f41e84005800a430a008c5890bf237ea002c011212e0e0402580dd01020114683800501aa016c1e18783008632d428c88030ab64294400405b800a035468380b5019e144c02d87d301d2324467f836d055e03c480884d10fe63412078c043196a11143ef83d505360be467086bb028a091471180f280b71304002c013000a0b9c02d84e321264304317844280b7010c683805b01a21fa206ac62f087610dc31a83df01aa1fbc68385590ef9035602190930fe2341c02dc5191969011684b804b00b6011421d843704fe18d2022c381212e016c317808100220b14205804b008a0104009800505ce1d54849877108721d6431a848508120e3c1d986d70dde132a048c2990ba1016e02d90970f06111c3a880910c7d) (ReplayFast.packedGroup 6 0xb48918e0500ee021c19c512389ca160c3af8577031a3702890c3370ebd42862c190a1168244ba88ec11508cd44562c184e716821422888c6211a3a17d2850c1e10ba1424e57e848b15d141de88a91109f9b10b45554f95818e17d2149c08501060a4a7a8c31119a10fbe1f383ef1c3d2d065a0802f05d602b403b8e5189024082710c62306dd37062bb859f03b136ee27285771d3a142a68ec2371a3936e612785f49b5f0fdc1f585f49b370e7c8da4d7f90562cba5a0c5831682077c2828d1fa35e15ca68ec23900410f7e63c83df19f5330e10681be9807300c42e843116a9300e215842310c500e62ff803897a317541d94b4196822e3623f902096cf0e0c2654b41805e01c42c18b3d85c6139c2854b2fa2462ecc8ab8bc2963b0e0c18f49818c6e185c13848998c460e8c11c85f48083160402091af09ca142c7e985d0910b12143f747778eee3e5489048798fa62c74597842116811f4e88e842708462c5a3bbcb8d17a21084601472d884e2ab2020c4e50b020104285469f910a224424888868cd31f4c43c46479132190e243888e8a4f08ec398432780660382157c071203d0a3e23d8ec680bf02fc06085f4808316042728509008200740d190a100be09962c08ec680bf468402f408fa33e2a9202fc041003a003c8d781df034607540e9805309ca17e42c0808f00be08e430b85f5019603046f88131026e11ec24090870b6a0b8c38a405f84e2017a047c27b00bf46bc0ef8fd30ada023c1bd805e816708e4132408fa35e077c7e9856d03a616d4047852700bf36ec6d982af00bd023e27291af03a607547e981df008216d4059801d0bf2023c14781bd1a3e366c87e8da71b0602841ea83a30bea02fc0628fcd1aaa0164122867920ed0aae0a784b8811f08e47d480cb018e03041338131029a0a4a020d1af1fa6068c0ea80531c420aac0108043011e424c7a886130c4209cc0208777056b467466142ab8b0213948d7805303a615b47e981df1c4216a4284819d0b1e17e415a83270a524204398824d0c660aac272858f235e014c0e9856d033a3f4c0ef8e210b52160428485f900260ad4193852921021cc412f824d05ae0ac42c086430c7e11d432384b1088e1012323c409087a02046e08dbd1b5e36646a883df0b7e0c445b3464382d23eec79042ab89ca163c8d7805303a615b40ce8fd303be38842d485810a1217e415a83270a524204398824d05620aac02f432785ae0ad416a82b10556004c29a85fd0c26188430f827300be191c23d81690272190c23280cf090a466c72883268c8711ec0098169026a469c0aa86428c8f10f40408daf1afe366468e8db91b7a0c440e5833f1301190e009847b02d2136c09c81350816033c088919b064e1a7c3538df50e5a1914323864316790c9e55d8b110ab62c3a02fcdbb1b66366c68f8dbf06da028419f83270cd2017a8d8c4811e353a266fc8130967b2cf47448ae89c4346bc0ef81a30ada07540e984e50b0216d404b837d1c42142415a82d7236246d623a8464a36337e48d891b4a36f08d452c51b5812e021c07091b382fa04c28d8cdf908f63eec09b51af89ca17e42c0857706ee1424159878d21320ce23c6c5811c0901060208da71b063554122878c9ca339443224951951a2a2c2a38950a33337e48cc51ad8912450a5fec9c303622ff28d5c5f9105946a60328134a34f05a404d80650fa146961d38466a34712443f751a1954a2a9c8cfc55d12b146760e58caea337090411a8a4ea3333eec09851978b0218fa8cac5f914251fbe3f78e9094271604416c47b0c7d20ae4168427085620aa416ca11086620b2417d195142610cc41751958836107c41551938c3e14c2779c4051de60ffa8c8c5550a9e285a14ac08501060a528c7c4d509ba127c0b4518d85620c0a8c5c5552313155c2a7898aa30f09c4319505f81a2417a4dcc5591371461624287409d13182424883951d1219128c1c08709752d161678b44a303127c32c4b45859a2d128bfc47f07992f5e44d841f17ad222620b843111112ebe20b8baea2fb3904154517b8c3e17d4116c4ed045945e620f88a29d0b0b4c1e843e59d0a0f9239ac5ff0e69197632e84fa9e6f3a0479b873a8d670c8422646698d6619a232ec6fd0cb945de2568652a2eb441404d42ed85da14ba8b9c40b0dba3a5286bc2cf059a2d1a5cfc0d121ad2e4e5c98491173d45c63ec9167096545be0cf893ea0a7154c8294ed188423b428b6c6c50dfd10362069064a2d7120487848858912122c4424ed187123b42827c1b11b1d39968278e64a2d30824724451f8362147a8b3ce4906fa1f628b2c3750965458e00f83a8a2c33bfc183515f859e3a547a084fea2bb0e141a2515b841a42025a8c509006a069243cc87916a2106442e5149a2922d8c2098862a2b3021c25c5157885e2d72370c4e30dc145562c784852181454e04c82091e2e12cc32c5151818e03fa89ed13d098d453e30c8654a29b0e848224f599eb211328a5c3a10be945262078429110d21e620a842f10f1451e31986370c2a10fa8a2c00b003603828a1c2c7070610847298e94a2831b9c36c8e94a27f122c723513d8de61c6289dd129227300bc09b5137858e38c2384c7290e12147a89ac58f0ca543d608890f4a00f0344803513389c61432898c583215544be2c18510a25b123c04f512b81a2)) (q (ReplayFast.packedGroup 6 0x13ac2b95283a0b2479435b451f8c1a147a940c57b24ff166c2e54da7a43a1ad42e64d559b0635541228da6a4fb01940f84f058bf63c1229cc1930a7149ee1f68e1ca4f3082c84052779ee21f7a93ac5f50a7249c60cb9270a4e7169c2974ec980163b22938c20b04b606f2937c20b04a24202936c58b1ce149ae2d386b6a4d3162c285435b9c920d6c860526788fa0b641e54e219c420082932c5a1208147961be91e4a4c7169c86052618c3612bc32b525f8c32169c2984fef9fde32a292ecec704f5496e01d803f18e11d1e2fd87469c6f122474846498c06121c71b43e58c120f94324411b88de11ec08d5259a02211dc21a925780660f2a8d8c4eb236149562c48510a4a702f40608466a4a311fc1e8524f8a761644303870ea49b1664791524ba3c6195a924c2c909f1491e21d8630981b3b5c2da4c09980a30244e489d30a76273a602cc05181a271c2a189c4a48b067c4f14c0d8a7a153c4e64c058a96155c2ae8c04981330346048547180d30362a085531819490e2ac8c08a4833cc406d523f994a04246334259838606fc12c8196a47b006c06d4f299c3e3ca2784c4771e1148ee0cc81d8a4730dd408952378892046a91ac2b705c948ce004922e80bb0074004857f00b948660ac8100a3a3474462b42a1806a008416b921884c3098412b82a0a463141490c522f803a0b92293c01f003a149a916c58b0a1148ae2c0828e925b241c2a8892c840b242c48184891201064e0c98205037948a60a58132a333030c8cc522786e60ae4183436b86e20dac26352038afa480a912c03b007a0922911c58703d53cb61988f2ca44311bc24c84668b27164c2468644a43f02ec07f521d841a070a0abc1570201486e36b86d0871b11c41c65219806a06b290bc615086e18c290ac4e32262312c738803521fa06ec0d24f37882e3cda909c4ed05fa14d2908c4751d8d483e1ba8338a07315fc76347718b223e4c3b886f904fa1c4481c520d89d614c260ecc1d0b3a15c2905c28105411e763ce86269cf70cdc23247eb8a863a2a3b8c7eb1cf61dc21b4c0a906d20852904c0352375481e2528d9a9b67146c28b8db2847f1be436b84ff047e0eda1fcc3fd07f20662902c197038119e60ca830722c2007c12c81c0816f02dc33c80eea40713942b952018b3615ca13fc47104fd39961c48e64a3ff1b5c3604e81850609da330c6090cc23a023d1c3210ae1001600287a29d0f108c74351fd873e129420451fb8cc640da7f8c105192d38967f886268e7b166c3af46f589c21ce439d873d0df21bd43318e24a3f3056c14b51f18a56330a06ec60701b9471630a91f0a36315ec8e251a580e246c27b0c5891ec11e6e2bf879aa16f11bc85b506f88ea469268fc58b1a3d3e062388f808dc311dc837435b8c261b821acc35b0c7a0d628fbc21f0432026a8eec46f23b947d627682fea3e71844329820f0fb147c621c8630a3df1be427f51ed8c3216cc32a51eb80660b8a8f4c4a109b13d260b991e28b47168c7a451e7a3c6195432b82a5054647961018fd8a3c70a1c142809aa3c30a1432a82031d05477e0b982a6a3bb126426c4e5589123952401c0651005476e2b9875b0a714766027805506bd475e028805508d5100e07b8405222a100a710cd1d1c4146ce028804f00fe02248d951d58bd617b406651d389ce0b5c28451cb88ea472a59ecb3d0a2147460828c6a8a5314a42fa51cf82e23c828e5d1b508d63c7c0aa809a9f7b188429a4e8987320e746fc400f971a003a728c38319a9347e27481a10a15003e72885830bf2003c31f4801810a20025a0c1491bf1010609c8135017a3eea007c00f1f7a2d0423a847b1d12160c2728d1f00823f4c2e74e89a25e38b41938e890226472a744c097210e3a228e6c2391bf10b0e1d082c2a297188c8a551cb80821d7a8a0d1411bed42de24a8f829917322c85b8c58a393055409851c785ae0e6c1e851c58b3215ca1b7c61f06dd0a4e0a6829302f946ee02a91baa3873474831422780fe022c11351c18a66464c70e51a5822e4692831c39f20c5447e8c9911e9d5f3abc2344b5181322d4281fc447207d46fe0fe82030ae546f62728583215616647e985729f7b40841758fbd001e160c74d8e449f7b3ef4175519982a203f26ddc4e50a1636ec851c0350a11406e2c1901a8d2302543484fbd8ec23cc423f800f08ea2d047de808323313ef623f84751e62089c04a91989f6f0a4c7db4b51810e089a007c5830bf220b42c185f91e0a160c2fc863f001e160c8ce400f8b061744007829f1afe1e5e2238cd6802717c40c78b50801f11d45a085830bf2428c110879703da0a9c272844704ee095412582810bea3cfc2ce83e301623ed400780131f7a0ea28d7c1531bf1428e8518f311f76428c798848108ea2d040988df902a60a9c7e991ae9e63006c79850a38b0617e4851863ea3770acc0104fcd9f9a2ac42138ad29f9b108c7e650a38b062d048d08475090246ec820858309ca3704005801f214546ee2c1816309ca46bc8518339001602640ec519fa33e31828dcc99d03622efa8d7c4e50b0615cc2bb859d02c60ce28d0c22103e1467e63a8c93820a324a8cec2210ba10afe15f8338a3370e5c22251838106460a8abc20b037d1f563ea846aa22b0de41804b419682160c850c5f921312d0688a90a11682160c2fc84e50a1e) (ReplayFast.packedGroup 6 0xde7f7803f006e326c01fcfef039a0724656403783963262000c57b006e18c400085f70c7e1d1c23b8e1a800300142bd85cb0b3a3a6c2e880370c6240bc7ec8615000200fc720815900fa386c90880df12062034334919e80fb0a3c06f88fd101a4a4c47f403f80022a5201bc57b006e133476340378af64a0401b84b10e8e10fa01bc57b007e3bb420580010b9616642ce858f0ba23a6c2428005250210dc01b912b07c63f6403e9281014e45ac48540a7814e02dc8b58902816f15ec2e585990b1e02dc8b5880c816f03ac05b864481d71ce436b916b200e2402053d16b11f901f60a0807d014e03ac5a782cf170103ae07782cf01d6216a077cb6f16922dec30386450e721cfc37286f31f2e37da075cb45059e2d2c30386450e721b5c80340a7a1ae2dca03ec07d014e03bc0758644806f40cc21b803f094e15ec2e886150c660fc41f38eed0b96167474d80050136086c72080ad032a09c40d3857b0bee18fc908845701be061c01b85f109e213cc0668020832b15ec22c8ec6830f15ec2fb85f5046e370201fc03f099a4a4201fc0050af6172c2ce8e9b0ba248e47ec82c5081600042cc858f090a4a0401f84b107c610dc03e80eb01de19140538141962a3d0c50840ef963e3d0c50c40eb816e2e1c3068a710ef22c7a05bc6070c1629bc3bc8b18814f1ce436b8c9480fb219c42e886d10c2181c3228f8b1d2900fe2bd8ec7247215ec2e5859d0ba200142fb83c308e6115421f82e10c2a129c26084e50bea086c00940018af6172c2cc83fd062614dc00083c31d8d00062bd85cb0b320ff41b280a702b601f401f831119c2174474d83130a6e055464080010bee18fc266843e80030f5421b8195196a14640fc8245017219fc34086930d7e06140dc8cbf000215b417c836d19fd029e2bd85cb0b320ff41b2807d007e0c442e883130a6e48e42ce8e9b000a4a042fb83ef0136086c0ca80ad196a146405383d5238a03ac25b80350892130419482e1066233fa053c57b1d36172c2ce859907fa0c4c29b9239000a026c940849a80fb01f42bd85cb0b320ff41b280a7062231ca053cc7900fb15ec2e5859907fa0c4c29b92390b3a3a6c002928102b20fc424d809a807f00142bd85cb0b3a3a6c2e8859907fa0c4c29b92391fb2325c94085f7007e339470b815b04460894056829507de313412180eb006a00cc2608c6305c20cec05b403f8af6172c2cc83fd0a6e17441898e9b007e091465d8e1919b500fe66d857b0ba2172c2cc83fd06ca0c4c002859d1d3614dc91c8fd91a0e325c09d80a706ce00fc10892810bee386465d81f900fa320c0aa83ef0136086c0568c4d01d6011c019867318c619ec077407d83f200fc02481410ce60bcc1ee83e10d1e01f40dc8183030e1a540e8449ba306126c25c45378af6172c2cc83fd0a6e0d921fecfa51f460ff4318436586ca33ea1f7c43b086e12e2075c0eb098239c417181a51b760fbc198918281d70b8417382b31c2603ac25b5239800e006473b900105cd38662fb8195077a09621b2c0050af6172c2ce8e9b0ba240cc7ec859925020c4c67a8c8f062e339c1b28ec6893715ec2e5859d0ba2001421d849b043638640569239066215a45ae52399c2636ec1704b5d9ef60b821b2c0a7078613345ae819519e632cc1b29239096e12c41f1815902aa0f5466f8c71028231fa91cc47305c213047e9cfd31db12d761a684572471065636484c1032a07140058b5c832b17dc30b8633037e06540058edaa527104c8cf52918af63b1a947c39721c9405e2c39016a51b022c03f804f00a608bc0f64ed580aa014c76a528b870e132a939c39108220ed28ecc58923b11c6e02780510e35476623e82d923b13ba602780531dd13abe046808900aa0144757525da02a06928ebc5811dc9422602a80532111464e2f685f10a5d3b9e7738574a00302340449001087610dc25945678bda159a80ec08d01160154029901ca2eb0f1c173512b811a022425b91c5097543be30c84eb24e511b61cf846c9eaf16247ab50ada15a0902821c01f003a08ea29cc5890a11125e271853886570cac24b84649dbb162c7b74e7780a6015476c47f18b160b7c3f84c2b83de02b403a4c11894a38a2601c32d0ae12ece0c99192923343bc51f48818696410c27f43ad875a246421584330862042c2fb85fb183209ec5d9888116a92ece1d68919085610cc2fd88fc9233042c2fb85fb12322ecc597491981a224625d9c5f71102229e13d8c18910305c460843ad875a17dc2fd8881102e0ec42058bb30bee17e44538825033e18ec31c8c030d5a4972601c5f90bf630ac6148bc9806a06ac5aec01f05cd0eb62fd83ad1085207e8fb9174875b1cb421383ad0762300c40f8bc916b9300e2fc85fb10fe109c4324b5d881617ec6018b5d10d92f262ff823f1db92d7631d8f0096af05c426b49a59cee13e24cfc4ad1df524662fb85fb1231260e0688918903f260c4cf89a5084e10ac40f49a5933e260c2fb80d11049267e4c1899f0aae15642fb912a933f260c2fc85f7133e10a421388a6933f260c2fc85f7133e0344453499f930610ac2fc8864930717e42fb85fb1306267c5e4856116ad267e2fb85fb0aae15645ae49838bf217dc2fd899f134a15544c1469f8c76179404691d70965191e34f864711454a26310826ca50f422c20452858b02)))) (q (q (q (ReplayFast.packedGroup 6 0x103c71891ff06394c0629f84e12491499e30e84990cad3d8614491ec9e1b499c2f78f608197047c08e8f0d0196007404b830108114bfe0aa811c9ccb154473252fd8c360ac496f8300a5f70e1c2e352f98846393a97bc5a71e454bd6300854b0c514bce2718efaa5e30ddc19c4c4f829a3afa084c109189d445602781e8819b03dc0665075a22a41d2977c5ab1e454bb61cb8f86a5d71b5c72752e9815605d24c1c983102d4b9e2c89182880b093c20252e587e23c747c152e3894a30441c6861b1e3a169c82b52e18b36304296fc4ad0a414b762f885ed0a62096c32a52d18b4e124a947c5ed0ca51e762ad879c97330e241c28b98976b13ac5da50d38c12434a92fc5fb251d30762bd8c1ca23f025488f523588ee4b4288cc5e3246907760ee911889db187c2764e8588fa3a12195c46f06554966275925ea463064491852238442488a34fc0890d3d484e30f9212a40315ec90051a18b0e4682839c47920e539d62388e74a47304ac91c4eed8afa3bb24cfc61b133d49362bd924ca2a70e5c92c4dc18af637024dcc55113711fee30987faa23f0a148a94c93820e324a876c23721d9402e2aa900a96e30ac415d83d096c32d845b8848b16d91d5e2b8857706f61d5a85fc3731efa38741f4852d223d40be230902e9cb300c472c435181b6037c0198f80861700bc159835105c90bc617890bf061e0c2c67542f185e233da91ac5e90be248d2116c0d901ae08b296dc20b03854b2e270853d08224b2a93bc2cf084649da7aac42d21d21bbc37886f90e4a3d547304459889a0c8422c4d339a6618b28b6d16d1bd54b6636d858f0cc6460a074c43701d239aa96bc5871e09392e13e8e4aa5ab05b415446c9837e1b24274850a9d1b3a341ec52d38c263aa484890ab041a1b4a965d2cb1c5d43c623990f09fbb053c7ee46f58b221bd472352d188760f327e1cfc30c511ab623d86aca59f290c1724b5788f62d5a38bc4270e2d147e270851ea59b11dc21d84d4a0cb0b3c83292cb9e8213e26c6c54d03623632964c49921814b1e30f8404a58b3c4423452c3a582026c255924aa58312a477751cba3960cd404d9149894e126a5dac5a71e4615e42c0875a975b031411d487d976a10ac44745b58aee15c410485b48cd319a48a48b5510fa10745d652bf88fa0f2a95ec3c7253945d60199174a1cb138c872417d815e05f294fd0431dfd02ee20280bb1de53d8e01983c71c5a038215bc26704d2082c1fb4159887618da07dd29f0cad03a61cb8f63079600cc172801d056e0ac41ff840502b203ec0748794a577065c66152b98afa144295bc39f1eb54ad63538240a5670b1492852b181a228a2957c41707b14ab623f8138a557069c0d585871d454aa61f89198a54f172431f52a587e24862951d1e324c2168a950c619093e16c4329529f854a0a8c8f2865485a333ac19f8ce883370b440cd8992a53b00cc7af82e6a5373bfc17f50c7810a431a94cc01b003e449c7ab82e68337066c16882c7130d0b46168819a80f302ac03c4bd197a218aa94bc59b0d6d3afe75f8656a52b04d40158132a52700c40168136a523161c3a35239815600ac03a52359dfe0c0a371c4c90dc611327f2c4891fca113a0fec099040607f42495211a42214ec2a28986a42326242a889c4900b15fc4024dff995a15546ff520d803e07641048188a3e313cc64d51c19e9a14328c1c3870b81417637c86a120ba13ea8b2c47d21e144ae2bd8761006a3bb205bd12b016e321465384c3194502de05b81c91972130c65a512b9a0e325c2618d0ca24b166c32a511d8af649348d88e0b02853b8e2c3919c8b3f167c77150a5859e13e2297c2db008913b627682fd0a5d42762ea83b4a13716340f84a4d85063bd2521c01d001a036a48bc0d1122d288e5268a43070e288a021c055008608348524fd780aa0dd47eb503782ee02bc1514bd597aa122c5f5502f82aa45927f7c1551bf131b666b8c6d020e31627eece2709713eb62f585f304cd05466618572824305440904f9784420a8a7c5c57b0ebe48d42b8473f80861cfa77dc58b0a1d3abe2c792029d4f064c8e04e9b8822419270cc581250a07ac2c790369b7316047824cbf8bc218fa656c55509fd32760b381270202475264dc3311de10abe2c682ae9933083c7ee4c8781be322a621c5b506ee15da5b9c6811a6d2d261968b2f8afe3c8a58fc3511fcd2c660ed82288e7f062c39f467d83fa19f2538c1fd21350fde0cb81be87d703f407d83eb07ee36e2537c58103e1242e06480cb0a5b149429685f48a53148c29448cb8c9a15ac2fa48a78406168c04d822f06fa416217bc51b05ed219e275856d0a6121860aa86568cfb076c115430786f60c1a0dcc1b90cfa02e2403c0c51f291cfe3988fac8d7f056407e4695829a03ca347c5a30b9d1a067e68b2e8cff4494219842d10f919ce1cb92868b3b10ac2188bbc87e70fcc1f485f48a6f201c06888ca893711d488e445989020d5a1fec37b07f911562fc8ea687fb47c4295801f060d0fbe24f8efa87c300d417440e38056038a1eec2210bee229a1b6c27318650d9630982f98b32483215accdb195e072464e42958d6a064c8d841959026034448a4187989a310c0e58c4082830ad466d40efa13a325a075cc85016f072464340a7896e3abc04d403f98ae00fc631407d8192046201fc1cb18a9) (ReplayFast.packedGroup 6 0x2adc4c48a9516ca0cac528828320b21adc2428499094a163c5588fcd155a180c71a862702be1ca48fd82a6865711cc55587a50c0a18a439189eb0df2163431f88dd00e20cac5588f4b0bb21aec4ad432b800a17842f28499065641cc9254b65952a2ae455b898915562acc16082e115520b3c5b29059093212945588fcd087a0e1c6e84b6595722acc5b28a510c0a4c6c3efd0d90fbd311621589048ff7067c2a090ae858327ac16087fb187730d446e4c378642493261ac78d07ba16147f54c2580e2469409b832121ed2dfe27591da96df120481c47fb8ff627aa5a2c4391e011fee3fd82c10bee1e3446e47fb95560bd43fd4989a3122aca3fdca9505822ae40028aaf07261e944f588dd0b1a01c43c68f4b0bc22ac40b887d10106025c250924a8fef163403881ee85834a041604597815a04d21fcc5570a7a2622192c00501f60a1c8f391f725a90bde2a9895a85830b0417b83250b2e2aa2192c6110bee498c27582ad02aa3ebc2fa42f78fee2aa4559832515550b0616085e50bd617bc2f982f70aca2d1493185a725ee2ed419186bd188a160471d8eff07f20de43fd4b459552165c17b49a58036458a2cbcab30b2e2aaa17bc7f705ed241686c8eb08fef43bc92c8e0b17690bde5548c0905ee0b022b2c5eb057e117477742f785c22acc5558aaf15722ad416786012596159493b8aad16de2ac415f85ad0e5d0b06160863d05ee1fdc27592f71c162dfa3fbcaa915560bdc5598597859e1fdc55742f7858218ec31e82f70c3213ac2d392f70caa382c93a42f795522aac60482f71c162acc5578905156d0bde60482e11566165c55742c185ee382c5a285f70c22446c19c82c10bea08cc5bf89a515512dfe2fb86110bea169c80c92711c9126965558aaf07262acc55b8ab5059e14ec2708c07134a1bfc30686dd14a23a542059060968b2aa417b8e0b21de2d125b2cab315722944558860524ed2d1617b8e0b155e2aac55b8c09156624161678ab9156a15949658c07155a1bfc30d917307fd0c961678ab900b62ad217bc2f7064a09945078265155e1af45598a11059e1fde55b8c7708163a5436d86fd180e2ad2346c5ad21810c9617b8325141e0c9435e82e10d1a2aba35ec4eb0b4e15e2346cc09156628442cbc2cf16de15961678ab9156a180493b92cb1562127455643258b0215dc2f1863e85ef241417b85f71c92159431f42f7968a283c4828b45155e0bdc191c6190fed0bde1708c09156628443ad8641059e372c6e78b6f1b0e0c8c19281f90d1a159432a8dd90c363e8c6e6851b05ee1af42cb4b459552160497b8c0905c22acc5558581059e1a32482c20705c22d1431c8581247607642fe861b0c321844327800b18122d9448088fd120a23ec1678b6e96cb44a40678a0f155e30241708b6f14220e4c1678b6496df375c6e7844b1acd2d965b28b7f082238925a2cec705c218fc2f185710ca2169c6048c37184a30ec61a844b16de2d145a94e7b800a0e9473d8020a64b11bc24c85ef0bd211942b49320a64717d475dc0051d75135624c84d4a64312643294b69859e2c52435c86b16d14c7e2bd8feaa0af110c30d8f830ec6415a98ec473066215fc7ad84691c0e0e9c08c531b88de126420584d4a0cf169c8335319968204e2801c2510325038e002804f01c600846f88fc185a64afa34ac29d0d291f8605787e09e1f3c3c2ad8fc0900f201c07e4c4589d616042bc875b20310b461688c448ee3400c7b345c18a761dc21b4c66306d2170298bc48516ad4c563a99183226b121489a5313867a1132324c4170c914c462c08572a61f17e47a34f6d88e23db2986cc69038e319a075c0eb192d4c2e03b8130a613162c7825307892a415a982c4171d194c0e2438752a54b01c484d51a98b160a3a8c9c3c7064d1c262708708a27310447174c0789c214ec27c4bdb82da46a25c2c0332271273e1cc8bda931b26344e78c070ab22e124e7c54d0a822dfa4c6c98d139214fc4e7515b8be217b42f9853522b6464a951c5710aee082491d4dff859237fa921d24315520e1c55b524387060e24564435b8b4e0d6a8a5d2a502ae1f623ebc58905b211f43eb4da38362365e2a68cba9a2b18c42f4850c987311fc1e94b7d838213a6274818b0a1524961459260923b4a8c8f18f169237247448d84911249274e2dc85bf1b451fa602887e886a711bc23b83a88147020461c40a18142346c0548d14814302840518d9685eb0bd48c5835316fa15844e342f585ea2e2492189d285eb0bd41a985531319439e17382e30b1242aa22ec45d06ea0afa5d2c54b1611265e4cb8ba90aa62e92710d14b1c4142762fa83a5874e0e9401050759b8a16f46cc4e118caa12ea4d5c411084626aa665c4e525de16d2663c6d721392e8601681aa971f0f1c06f45bb8b76332c2de8d068b7716e42dd8cc687bf0f7c6864b4b8b0213cc0ea85728eb3014c3ac4a8b96962e3c1668ba094f729b454582f314f5378e8738bf896d712242438b6a9b931afc136492f925e230429e88bc925f15042ab892e9b6741d47084d839812370a48bcdc91b66360a40ac9171029367e6f185bb1b3d47fe32a91e50cad04860908130a11f04c409c8475235d0486847812090d70f5483b8b77083221aa83dc2cf20f642925b4d077111a2da42178bdc9c6317b42f8853081ab0d7406a8356881f)) (q (ReplayFast.packedGroup 6 0x10062238763080e100417e8f7c8e0701c424081348cc303b4330460b91ba182c23f911113d5182e55c89eb152a01745598aab14a22aec4c4860b046a3a2c46e87230e421c0c5578c85081610447e68aad092a2d5a642c7df1ee22aa416280710f351c0e37283930e0608fc27b82c5059e417455480cf184931262058fcd15764c5c3fc4c25890230921b9c5a90b56026a160c5a9210a0dcc791405d91ba017416092d713d5241620b8904982311147ba4b7b8a962dea02ec05d11b92e1631e81f086a3494c1a841898b4e062417f90ee8fd3052c0804579805e3e7a1a0c4ad01350cfe0b681670536459c8f6809a81d348fc642405d80ba2dbc074433d853a4362074c05d18ee0b0454a805d0fd20cf438e80d901ae184423f80e90bf618fc21d83bf067e04d41a082a5050a46bc5c2902f0ca212a4192923b1d7615e25c2c6112182158c608434185822a5402e861108fe03a419e833f026a10ec3f483c70e3a0d0481787fd85a22aa21a0c7d9229a0a64058433f85821fa41df805d067a036454a861108fe17ec31f8f9f054e0a1414190811e5200dc4ad433d85820174308847f152a03a40b88167067a397470690f705360e648b8433d8ffa2a5402e861105821fa491c816702da0f1c8008b8521e2446c554834118920cfc19e8d16989336a41a18d18970b0a6c72491671d411ff654a805d058211fc0b690c10fb209942d6878885a30b443fe833d068631221a0cd1b1b6e0d046d547e980ba2a54160847f0fd20e641ce8b8502660ab48d787d8970b0b0454a805d08fe1fa41cc8b8508761844074816722e22d0614d90948fd3184423f85fb0c7e49443f48139005e0b947cf90608fd349449198b85087611fc783861101d217ec0b69049026e45345a084a90fd23d5c2d78e48a29b184486085ad1fb141260b38611061600bc092846b05ca41248b8405d858211fc2fd863f0afe0172608d1730cad1e263c48f568c9f46bc6fc84938942195a1c6d319026d017654a82c108fe17ec31f864f229a017406b80d922fa0e5c1c68c110c361e948bd8ebb026a41140b681670926195c32a84ad1d4316bc04d44939eae12b42d6928e871b0e5c30d80d901ae11fc2fd863f009e04a491c80771f3e3aec1c68085010e0a9c154904524760a0c750904309264b443289286a2fb193c435844505ea342a02ecb85088a11fc2fd863f072e494402e913b22f63046903856318212e1623f8f75079a0f4c1ce839b05ca2e140179318a22f195c88b86549d030a9c74082a8a2f746bc9308df8a2e739d48d75061854e4126141852692030f448cd8c388c9f2a54160847f0bf618fc0b8914d20c217ac48080d723ba05c43a084a10c9e37e47418135015a4122480c171239e49447f3874123ba021404180871201418623f85fb0c7e05c483080d701b245f48b983bf09b945ce3a084a11ffe3aec31f91e102e248ec2fa917b20863ebc1419172a2fb126499085631ce945ee7ff8ebb02e21d0424f84a109263ebc3289173826a3e7c74150619ffe4784830849f093245ca830c6530b5a41828b9c4a11201458e1428eb0a2ab09dc73c514d9b720b02888c5fb232d43de23f85fb079a0f2c06c8f218a4e0b925c2cb8505c926264c48ab8923b410c94d490188fe17ec31f8f07120205a47448132920311fc1e683d109a23c840998355005e48bc6fc48ff894208948ef85a28d0f12a432c4225844a1a1a406c99f12391a1e6e885a3230119963438665255d1d6648488ff120220343018e688def11ec37b4005800a1d623f4c0050fd143c600291e6a13b001484e43a5800a0e92710c0051c4139660028e58a1b300148ff4757800a1d5a116c005045942be00291caa14b001496140fb800a03ea836c00523813f5e0028fd6a0d3001494c5061800a41b282bc00522f5390e0028e428b3f00142cf491d800a247282ac0052411229e00288a69933001464c468f800a1a3a40fc005103d409600291109e9b00147a640a7800a029a7f5c00525053f66002924a854300141504fb5800a47da7abc00523c53d260028f488b4700142d14f33800a4792797c00523753bbe00291c29a3b001468e4eb1800a469a755c00522f93a360028f569c83001482a4e25800a3f6270bc0051f691e4e00287928437001410d4df1800a3cca0b4c00502d137660028f2e9baf001470b4dd1800a390204dc0050135008600280209b9f00146f84dcd89e245326c3c2cf10b524162438e8c8def00148c746eb89321d022d0c59b09324c849928eab0bd618749008fa12441147e129815689ab158c763440d858a1e42195c46f09a90bde2a7890485830b0419582f721e20bdc1958a9512b60b045558ab31552361c0cf840d0a8231dc55a85a1182210fa206cd8715620b3c4ad84ff0dee1bfc37586dd081a2ab425290590a3e29426e5c5d92149147e86090690b1e147c55a4d878b364b2217bc32b15562acc1608ab705ee2aa42398d6793d630ee2c68ec685ef0bdc61d8ab11ace109441f4d67859e3dc437787110ea645548c14c3b859e12642378b4509aa2ab42058e2f0db61bf4603926315690cae1958d67187627aa6b3c2c115660cac54a8ab915562aa46b38aab059e2ae424c846f20d2416455a92cb155a415c7804d6795623f342e98b658aae256a2e9c2cf24ee174c2ea902509f10cae55c8ab30582) (ReplayFast.packedGroup 6 0x3fa41ff40c780d20d72047c039018e0a0c047425f9316152c5e640c78b4a0dfc4bd888b007218746f185f92066138c06392a11ec2124c32b84990136097c13487591d62236a3accfb523bd09a67988e710752409212fc0390c3a031c32b84990926378c271897b0b4a00240d180350a1237e431e929304bd031e6f1897b0b4a222c01c862504d227340638759011f1694047475989c640cc3ac85090c3a03ec2fc8efd049a268a3acc61d0b16195c7988e71034a34740dd8dc8818f1104271861d0bf240cc2c4853913460b540dd90251a3a008484e80c1018e3eb413d8e5b20b2381c17f817f0626467c3ac885c939b378c01a8eec935700b4018813892f716944bd837e9347138c84882b121f925ee6f184e324d2432240cc8190aba152c5a144038746100a445c88b06fe1696940803885130a242d29082911700e430e8de30bf240cc271889911160e5c876897b04470b5c111497b89c644cc284926d17bd25e616c85389117222c2ad855d12b5222e44590330072378c932897912f6396c141905924c247b42528a4d13f63b744ccc81f090525ee58d856112f525e66f185f909c6226481982dd05aa008468f90c89117378c27185090b164322048c0d10856268201cc09106fe024401c8979133211dc6f185f92066138c2be8eed1346474c44583bd2049268e27190330afa3bb48e98f290376088a4cccde30bf240cc1cb843522a60dfc7c384e305ae40924bcc09106fe25e46f189990b1615842ae8091142d26666f184e3012225e42b0855d16b621a45c5842b01a217fc4cc49a18c561c8c36b86a11e0609024ccc62b0e461b5c28482c50771262e4d08543134525e6048896912cf156c4ad40c181820c9a01cc09100720dfa288c50d0a2217bc6424819903225ea42fc095010608aa40cc54312f10ffe83081be87030e0445f854312cd0e062ae8ba486ff0e04312837f1316152c5c143818ac2156c2a489cc84d32ec42ae89ab1331097e499855d11d900e66f184e3206643242c58d1f0a1200e48e98222807309a46f184e32192162c2848621012217e4312843d00720b547af82b10e620e048488313049a097c2c78c6d10be21b442d886310d20e1c88340398c4a09a421e80811bc643242c584e324d2068c2848d1f0c4217e4819802105c63474812805f213a031c25883ff0f1a18fc713834d253615c4189858f040a00e46a0881916bd0ffe2588f991a1109a68648de309c649a40d1858b0bf240cc1ff90c91bc6138c93481a30b16142468f85f90c4a40cc13482d51b512f7e2fc90330a1218f45ef4b1b92de157458d422389c60b7c80040918122378c111858308ee3dba445c00905be222c8e985f9206614242f785e917bd29c61888c5e8447378c04885832192347c7758ee30ba2088c86e81a314e243bc7168f2f1db143be7768de2a1bb13046f14eeb8bf23baa864c9330ac227aa842c5f909ca22620a8cfe902a141d601b8932a0c307fc0f548bd810a01d2201c6230805096e1de85f48123024445e862504b6378a805d09703d922f60488ee313d615842a48966911740cc288850b05be3d32009c5f10026142a12dc00f04b5148e0ff825884b723cc2b08549117902463128de30122003c459856111e502466259131006a138c31085832066024412d91d321fa06ec800425b8a46312c89880350c42160c1718f65056242447d4825b049a3e5c0094523989644c401a84e30c420b5487e81bb09db3b8c0d24091989644c401a84e30b0617e4819809104d20ffe8e98397204909a631085f905c63d94223921309da0bf429183fe812340cc6259131006a0b5468e85f909c618842c18fa911321cfc1fd826901224a22249c61d0516124a218c431082e222a44dc89b084621fa78ec46f0c7d395610d85d0925f24bc4664de39caa0fe2497c625125d2dee6f18be8948b155c2a58a44930f0e7c8a443f9a0160fe48058b7b130d11b66cd8f1d08d9415e04191589cab2ef472a4fe7871a44ec7f380831bf141262fd83990be940062fd8dcf20492ef62bd85990b952ebe5d78bbc9333266420b899c9f7b0a2404d4f999c2a467c3234f838be6097c2044f778c72174225cc4b902aa11aa79bc8e309222392794c62121fa3ef41cd82b11f0d3a1e299853106f247d238fc1eb174207b2292c5ef0a4a1022295d1531d0d148e2958523258e03e412f90630e3d3c1e92b83cc9d43454c21a8e8785ca4bb21fdc5ef07f63ef25efce5907a121f643e8411083e220a447ce8717be10c44474e87882e45e272dd05906fa1ada72ac62505e9125624a90c89b6f06ec7de4dab8b6616c404d4da99a3a388268dc48b082e00e268ccd1d0be9345e15790dd0f21321631e83ca98930e8482b4b65a0ea36f217cc2771b850a5614a82f88e6b10d49764115822a2372305ce791eba3e640ad8740822b182c08a840188fe321208acb651f9a182c54a8b6514a22d5c72d87211bea181402e8ab315562ac42008c4904fa1cd479b8e55090a2ab455784751f0604544ad8e7f1f32155c2e98aa9207627aa200cab11556396c39586f302be3a1c7bb848509162abc55684751f060e7c2008d9a96cb182c23d8b65190b17ec7bf4b65952a182c5ab817100ba2acc5b2827d18933d0c4f54b6596c62d946244b63a30a1cd25abc05d1575262619b8570880f2d84244849116c5))) (q (q (ReplayFast.packedGroup 6 0x456643482f49973329c0e48cb881eb187407a5153a13e01728a7c42314511af6833845d0d790a2e73b911e81eb0a2c07a826c96c32d8402e4ea58c3a09b47528656a29b3df48458574913f227c6725149a23e196289eccb3038e331289ad259180944a69499128a23f16bc2d6809a9fe325a44af896512c63fc44ae51118dde1c4498a4231805a08c210dc5870435442e4fa89ed260627c2883c28523d943de30c85810b4e4bdc833865506ea0a1c259414b82ae04040a58f42a1df15f45be4119850e046286ec177054d435e88f8fd09c77169c9429067229e074c71d5045873e41121afd07f06bd43264e6805ca18b0ddc329490d87120e1448650bf8aee15c42d78fd084cf187413386bf0cad42f61ff82b31db142ee02e844706020bc271dc4a10519196e0a6865683b3076471d8095013216bc708865a90c315cc2ba84f10671047608e815310c1126e255849a9b97372c5604333866642be2d685709913474464450a7820a31ba42dc87110b519de3988676a143192c90785709bc711046f14e8f8b3e15ca4c4ce8f00a63aec4c48020a11f15fc6fd475b89d63ecc3ad85309d833df47608570938311e42bf89c0a0d30e7408f41c581320712830c4810e6536866d08c62a03b11f43994d879faa172a42ec85d1b0e2192805c4eb25de3f442bb4667a10e199a5ffc4f1241a2fd25d8cbb117fd30ae61581ea9fe3153c2e94b9d8afe3bc41048570969b2e745a64dc18af637042b8483b882a20ea74bc61b0b5a45da5f7ce9717dd3c7e80e8e2097eb0cbc77847d58faa119a5f3c3351e3d2ec65d88bf5090e2f9a5ffcbb117fd3f861ba8652972f121c5cb4fb1952618a218dc31b062932c617a8cb09b6b3b041894b55a1ae2d5250dc2c9059a286a295c4350e6a0ac42954d019dca3ec2658c4470d02370a5bbc2fd17a92dae6588cb686372dac17343198896340218ac31516ee0c6418d8cea8ef71dec6da4fb189d60dba7d6c3f30a6900a66838cf11a1a320c0148d00989306c4409477ba18a04143bd436f86de3124010477b8ef6317a7ccc4eb24bd270e62981c718a90c565bb8cf1062a341a4e0c3571efa427a4cac01d05cd2096412838307122652412c9c1070a2642410c9c3104a10b44104f87841609624e1c433085e270a676d08f054d2dde6768d03062e342a5a6cb89169a0e1c5bb4ea788fe12041704da19fe231e2434c599249a3a9c8d848638b322dfa42dc86910b60e1c431489f98f2091465d48759b42335a438c875113e0e144384db59b6a31ba7c1c201045536d685e8c70911b00d4172486b911a21aa6c2d2bf23b2373a43ac383071221d2446d077111935f66be85170a3236d26becd7d0a2a3612658ccb5062a32c2768cc430ae5082610481d89d1f15cc2ba80551d7536967478fb1054d360665b90bb1949354e01982e696f336946a982451b012dae158831282ef021404a817696c30bfc1784407880e2d845b58b789bd30de43454de18b76343a5eeccd519b60c5c66749cd939a336a450ccd11da23352446c8a1085e105444648a1914210745ee4da199aa0c3c66849d38b123c2a2dec9d31bd236842de8de09edf3e8c7ea90c09eab055c90c865697530e0c5d44ed18612333a73ec0991cf9171e89e85c68deb122c37a4e659cca44d4768440f870a103a7a8c53b09c241ea207c2c705e6103a794cf4d1a3a1e5278bc2df01b23db26e5cabf090e2b0a594c61d26412c9659282cf1651295652a8a5914b6174c52946898bb20eda11fcdcb047d0dae1c3918325161d4c2e3836b03ea04f43444f039c9e3a545ebc0cf17ad3ba6029804f03dd2da61648b68922b162c850421b9dd2086c93e809a9223244448a82f311f9116624384588fc34a943f087f6895f036406b8f4c8177187c1cb843501750d0625783409de701745af4eeb82023e9c90f9228970304047d3921f0106052c98542bd97020af2292c5e90a4926362f68f828ba7108c2e943f987f22632755d2fd23191bd630386f49d1b15547aa4e31802e38c21e0c4e71d1903061e080c09703186c96f453980ba2e02273c4e70a713a161cd8e84993b0ae485f412d825a3272721c39f215d1bd62a986f48d9307fc3644e31801641a26ddc57d1b75215621988548e5b1624285441f883e1044396441f9086107c5674e079c3a0d5a6f1c0811b850ba601982e890df0b34164886e9107109c21988829b930b341648abc90ab106c42a4da9885a10cc4244c4f989e195a6cfc9330aba27ea256cf17095a3d5a4e9c9d31b3d30962c782ec97af0b14612488991122f5a1a5c057069508c60f082309b3b04040ab814b0549321624e8ef50536136a5efc5f30bda42047184b7b9fc22dea5eac5e722b52f3e8e484b2901b267c406808302da3aaa5d7d0a7175d23fe32888fe94ff180453f4bb197aa12246ce489b979e108c5ff459d8b3a226a5d2c01d07423bca5c5c0850106021c0b682971c8529fe301860514fd2e0e80581ea96b702ac0f64b438b1a3c2a58dc2771eb9285e2ad856112d127367a88cd48177404429582fd017525ee29382e2822b189408a408f8c4a023a445c1671e85023e2aa81148073378c01c861d1116023c2be928112f60dfa4c5c095221525ee271903323a6142487e81bb0445096e2fc850504b5169624f809a8a730b5429c43ffa4063b642d6833884d3) (ReplayFast.packedGroup 6 0x3ea07ac23901e90cce27883328d2b17ec80e452389e22fd2200c39b1f810eb623892e281c700ac071435184021a52174d1bb1cf503ee04c8cca817711c41a88f7480af015c200926b0175028e22080a28177015c20086b70ff2080c72d84c105ee02ec31280fb0b020ba47f581671be2014c0f742e98b023c1410f86b70406416438e83410eb211040408d0a81f7015c2008e5b0ff20eb435b86250982080c14182f70176416430e822b1fda217c0b680ad01f6200c7df85230d7e0ba2291c1390262048431d91cd055a148c13642e99ebe0ba485d480380ae100414184c105ee46249338625088a41dc68547f980ae130417b80bb08020a0c88286b7054e059c819911e8d7b04d409c80bd235d16762f591b48b0f09dc07d4411888230ba200c05709820bdc44d43ada502015a17bc62500724a0460491350c32169c27581930caa1af42b9863924f102ee458805701761adc50a819f1cc6169c47540bb9162234402b88c501760bdc50a819f0c0a18a47318e010e461ca426f86a1144a47bc3318f67058a23b406788eb1eda169c70c8bb321ed0bde4628a15050218a4391882f14490a0630288d08177015c2cd8f3f1189015e05d80570502153c2ab8ee312d10a0626080bb00ae3b8c4b2855d1605015e02b8401050202ec2c38db9159a2bfc2e98adc8503100402b80bb0c4a20bc2c38a1305022c3c566896d15ba067c17b8411075a175a140ca130bc605c411092231e86455460e81d30502086a2c3c05711e1100602b84c1160d015e05d8a191b7202ec2c384010982200c02b8abd0ff23fc202bc4c10b023a2c39486630e461b1c2ff823f0b3a2b647f8918325f632f42c7821109be07c402b8570900702ec2c3840109822bdc56285811d161ca433187230d8e2c0c8c192fb0b1e16441088b01128607c23fcce8b0e46067c46388408b0f28644f180ba8803286405d92d7017628643fc85870802088474587211bea189452288031116251c560488b9d161c846fa8723047e251c5684803a446074c2c388031ff2088484c89870bc602042208c1d185e026c13b82811115291605d8a190ff21004561859d9d161c8c11f8ad28803286420080bb1432161c3fc8ff904423a2c3908df5098218942ce8af7128e2bbc4c390990882308250cca19098223a4745872b0de61ca436187230d8e1be447388df063a2372512c8df11c208fe37c823e9437067c8f74a198176285450c882f0bfe210455e842b01a226840cf895c9433285405d882f11c231144054a15898223a2507cfe9006d278e6118a12929709dc15447f984423a0c13e91850ff1251e8548e3692873c8c02bc05706423cea417c5fb105d24e61638b1c905f16047c440bb93fe24e405d882f126623144a180391d161cac37987230df2067c82e84ff019e0b147b6925118720e5c205840113e6442c4fd494393da11dc01c85fb1d161c8c37c85ff1296206c49b930105923984219894509be18847bf8943128d252e74587230df2067c27f82c913d5250e1c28f0f184a1e7218ed301063920be05d80391d161c8c49c882f00723a2c39186f9033e13fc4f782cf13d924e626089f68763164481640bb89820ec405d862509d64562497d1911286157452340bb81760ec426089f7125e252c745872b0de61ca436187230d8e144c4a08939063a24da497c4c113ee24bc0cf89e7144a1814314872323de0b2450c492f93da13041d880bb13ee3a2c391872b0de61ca436186c70a2624bc08a831d885a43a41c182c90912122c1a28329063924be74587230df2246427f82c91429231e068905c817702ec4a5862504ee231c456482f8df224e449d823f859e08fa05dc4c101761894525819f105d232616782c91de502ee1d880bb125d231e3568f5d08162322417c2771ad902ee2608625118e02ec41782771eba232613e8b62918f3a2c26089e30e521b0c46484770bf6283c20588c705920c7c7bf8385119d283e260862504ee02ec4178cd693c73a2c39086a90c4a278c11a88cd02e202ec13b88331462392c152492f89823a2c39189f70df2286c4978a0f084e413250dca11033e286c27f492f859e067c27f43b1898218941d8889b181215ec782892e945710b4874489b8c4a14f613b8cda876313041d88a45128614f44a243b19a722a4c2608dad1f92453c1d88919033e108c49d43b189fe3e4c44d8e8b0e4641741d88a2aa39709dc15151c984ee32c26d6cd390c4a09dc3cb4d39a34e130431282771a7239e435a83f9098236b415a819a9a73189426082771a71470e0e1820b0545470610782a6a0ff410c83f51bb80a201542344d3981be0fe429b8d38a29f453c51f51a789820b8215bc0f7056d4606816915d0f47163c3d144958c4611bc8c092e5092939be04c8e6e895f17bc2579250a34b0a0c82c84d1054d466e16f82d71e51463e23f800901b20e3235fc47f053e04d409c80d71bf1098e1b780210be60bf420440b381661afc1315189894a41628c0c46f260d1d6614186b71cb6124c3ac911e9c870a0c30e80fa97cf2b440688846930f261c401847517ce390c7da81d303d545f62be91aaa2e31ca433187230d8e45c28bdc58b215539a6734880aa2f347a411251778bf215f47c4517385161d7a8b8c6fb16bf460c441c3210b1e1d7a436c88316be10ac436515b884e3a52431c57b10c5)) (q (ReplayFast.packedGroup 6 0x4246284c6b9a460f6c635422f810608ba624c1e3045112de25b929a951703fc8a88009003a2a2a5a7cc4910111fe665c8d0c8a73017429c87f9169d30b609c8c2d026d05f60be80951b0932de01f8d0b196e041c63581cb18d132de65b81cb1991342e685810718f126560c986b503d125de004899492df25bc4bb4d85815e08ba6b5c6b9079d34e66e783ce840308047244d23a27a35aa644d2db243a3922077cc891b4200fc07781cb020a31a2168c2d111f5345e0d880ed1a45332e7d18fd50ca502ce30e82830166416265ec2d924a919be1be866e996300e414844b786f213621d0c3a1058610241ba84b6988f455c6618e48986340dc15243c19a3e00840d183c0856f188c68e82b700412e0e2f787f11b9d2d6e5ad8b82985f12247298e4e930711cc61d46818d02260c22380df1a7930b60a4817c985317dc3c640cd84720332613c54507613096310921498433f447474c03873217ec87190f8980313944024bf589122ea25d9d119231a14225d4c4c71f1a391a0dbc591036d05460c58150973b142428580351c4106fe0df89a507ed0b5616a82dd1a392e2e797835c971315ec2cf85ca96c721ac6bd4b598f220abc1628321228125c62d38b7e80d301a4058496f92e20b344b7481b833e206a5a6ca4316e1099e00d823704cd2c765218e848967396c2599058865b15fc043832d01a92c3e2148c94959b0b248b6930095173b3c17283ce948b0b8484f4a2589d62ffc87e49e389e236ca28ec4f515160b3c28e4987969a30045d48b8892333d6c4028c9b1e5a415c0aa800491930cc45ce4869a49a3874431482b86e63eca0f6c1d505d103361d180cc809f014c02781ec8fe71634492899f1ca91f86035918e8e1705ac90541ef80a2014c0278ffd03dd1c1616682c91641179e2f3882c87af1c1439c83d6865f17cc71042d380a64452036c70b05a60a0427a832f00e215fc952806d25550cbe1ee878c85ef13ac43442d380960a0427a87e105a61e242bf8791055e0cbc78490da85a70bdc169406d890201b43f942d390560a0402582d30f1213d434a8d1685a71f84025862509ea09e446489190c4a09e421a8115139a2f7470e82d3231a43ec59748c98c4a012c13c88c91233462c6e148c98c4a012c13c87e109ea04548c584431ee618b439186d709ea069c6b6916f0aae280a437c32f00411f86025857f0502189427a82751e0a32c23c4c0710afe12043f087f7254a3e6c09a81d303aa02f4117901f20fa0d82385c04b13d10ba623a906f05d11a3e1cf88be8c171c2c15244c585fe0de43a042f78bf64184140412b9b9e4c8a022c35902560112103cfd72189012e02586951191012e14088c90c4a13d430582070096163471e84811ff60c6c0b3816d10de0bdc7ab431b8902163471e8e0900e23e6c09a80bd063646bc40286511eb5012e103860b0502232424084f50096059c0b69023098a32fc19e868f130d131627a88c90c1616144c3441186f20dec32c404b8c4a252c27a81a7040e1f44305828111921204312829913c618fc6138c29123210440338e3f1cce012c05e83268823120431f8299050a1e24115899f185a131420849e38fa20a6430588c90c4a13d42c28cb0863732fc32b81551bf211841ae4297888e0c6a103c28111921204103829713c60a7481d92a50f1a39fc0c692931e49278e103860b0c4a13d4437c2771f2e32c2261ca191cb10a5e14088c9040e189430589e300e2120409a82211e8639fc81d42078c4a182c4f18281119215fc71e8ed50c4a2e2c14b8207239608742618fd71e6615c2261c281119218942bf8e3d052e081c3ee4297850223242bf8e3d1daa2e2c27a860b034e12047bf8a2510de0a5c0b38e991862309c6148919098630b2512c8c9050215fc71e8ed5171618948e587d102ce167c6018dd08fa318943ee460b8502232424081710c161f4414086250e82126424f84a11f7e019c3c48b1a8fa301c409a874102aa1f440b8848100e204d42c684611c25251e13b8c32840f056c14b8207041e3eca305c2810c4a09dc30548c9850213d44638db9119213d44638057050218944a38f0503c6455250cc01f188d278e27a91c89193232427a89878c4a47224a3c6250502015c27a88c702e211ec13b804103c239e24a1c72b0de61ca433187230d8e3cf41b548c989ea3b8c463c1a700ad0bde2bf911f18050b9e03782e68503236c140855509ea0452140c8c9118a0a0446382f709ea18a439186d7128e250c02e49478e461be44a382c509fe067c45848c7918e23c24a3c58d08e60cc4859879b1ff617842f180690aee074c85248c98d2a0bda3d1ce370f4640f2463c2f70afe3c2c46388c8928723942ab88e0919317fc4728e6911c1231e85985e50bc622fa461c399117f20147ad88858b1e221217bc4f505ed155e166915a85ef237c45f88c70aae0bdc46148c790e606744688605118e18a245fc873033a398c464854f0aae22fc46d88eb0b323cfc0d348c990e6067474588c78e461be427f82c902291cbe2cd872e9137124c30e911f0ca6420c24f8fbc91170b3c1db487f89d64092439c05711b521be2bd8095040e3a3a28ec2c916b10f5e72383d70a392196439887f058e219242ec86f10b912567898f7d0929200e1e68f07259e0f2a3fcc4f511911d6616c8d848807007420140fb8afa) (ReplayFast.packedGroup 6 0x4b5c1088afb0b761b2a124cab115862bdc2aa82c91b5218b439186f909aa13fa0baca590362144c0ba827721de32ba0bac5a114b206c43068513236e2b8407682490d56486c56981751561168652c89f50b16151c0d8860d236e2ac490b8ad301a210a4856819d0bbe32542d086db11ce137c36686630c12460456145df93ea162c16282c71df62b0c71e88e68b43325436e88e70bbe24541c98aec82eb21240ba85a115f2296457082f31a4505d657c86eb15ee05d44b146eb95f229642c1921715622ecc57082f312c6369c6c645a195f22bec2a28ab08a77012c54f452180da2bf45b788e689ab067c4b1428d8b0644c462592d3033a0ac424c92170519126610690aa86ef2be44b18ae10b062ac46c3874e86571854319832b04de2a7a195cab112c6067452c828d15f2197c6d1428d94b22124671840b15a6160c38a82c504eb03443b88c94841f11f476e41759562153452c81b1236e067c3fd838f109242b40e780cf01a21a5c56988e7256647ba0a6c6b5238502ae24c90670156477208cc119125a249a08cc53f0a8a24a2055c20f029a2ca430e900d015627241bb852106563c4c22140ab841e05345948499092604642378175258a02bc055859b0ada158c756863f0bf224ba107c14d0c3a2ca424c8493201a11bc2d689c909aa4b120a6c1190b42053477a84990cae17ac2378465244e1f6429d811904ea43220a6c14d02321bac107828c8dd714ec08c93210bd617a49108fa12622126408c90c1125d14ee08c849908de14ec2348465029217ac75f453b893214ec32c8119264217ac9108fa1240514ee2fc846f1e89046608c91dd02e2231208cc49908de14ec375811908ca0cd42378499201a465c2f086571e92477208cc5eb074e046432b453b88de48842f291968a4312a41bb8e74826b3e7c09a44e186f214821ebcc470afa13a2133c2cf09c214ec60390650df20f5a059c0b304ce330a6c8c4792071363e0c98e7303d5055e3f48157054d35f600b800724b935b682c88da9ad3093c07f480f9b6a0654179880e991f323c687c10518e1333601892409963428c2854c418392310260ec5f9211e307231ace711d3a18d260ec2eb183a13942c18b5d8a123c245ae4c1d8982160c272857703b636ea5a8cb51183932ae8de901a922f35f448b4c518bf24392498d24512612f1686a8a4a9037206c4194bc3949235b25e0c17302d6441c950809a977f25e416c91d9095d29e618b8c5a938f44dc55b499d858a3bb2441c39318c91fae2be8f04874b0e641d288c31e9e3aea3f3c491072a4404441844c825300ac05e812901b51f8e0d88cae8efb161493f476389c6142434592d28e13443c4e345c187263c0a0d6c01700a6001c02a81ad0b0215da1b4cda71ad107ce38a90ab25a600d476541c78efa318a0a3c581215d03765df8bc50fc61f9c5e085910a7603745e1804b1cc632c478a87eb21fe1c240a3872903e6071c1b440dd933a067c5df85c101ba09bc8dc8a7888cf1d8c90c915108cd24be503892f034e09ec6b64a0b88f211ec439492f925e282a4e4c16909324c841078656938f08ac7ab8ef6938b070c30c9080860f0c1c8219160937b409484049ad806e4aec6668d0f039a32aa4c9c2a91f060a92256c4ad1c51146e6c78de50a36376a45dcd910a3237723bec5f70a0a314225cc4b90961030e061877c89873fd42614823866203ea3e7c331055d1cde2f18804874b045c1d38f2c83db16040f8873700d607b216ece3909ca326c0ea87cf05ba0e9239dc61721951bb6309861f08851ba62a689688d13385c0028e108c13120476e45b989fa1b7434443d9917626f44d68823138e26f44d685b90dde1bc437686e50e4a37d4869913f0b1e27142c08f23064237b44da847504ca0f644e445b9938e26f44d6848b0c12370c3a989c913261cec869913f0b1e27145978321066226d41ca8f590b721ba239dc9c9135a26f439d8725255d370e4e389bd135a122c5b789930ea6208e20c88229b6b430c47e4db39b6a0c521edc3db1b012f5e1c983d90e461b5c372927317ae38ba393c48b0e4e434a691c24301da348a6d6c303003a03fc63a4d2399f60c0c00e80ff18f11c26300870920d5342e005923c992f325c647831119212dde22484b096e7111c5b9437d86fa1362524d0eb14910dbe00c8b7706dd171675785c48da717e4879420d89c6184c87e86d30132083417f8ea899b309bc72146bb8bb61aea669cca519460c3c6504cc9a542124c7b0809a9927003c4624c2186720264043809718412e2602a85831e32324c19c8087012e2e22662c1a30342008265cc2710c2e09ea649cc930b0617e484c8ee31189324e2c185f92132236a5d6c18f175931ee6628cfb039632ca635c5f51c3e032482a4c398156425a294c20d04b214a41268bd4940f24d45034bf388fe3dd48bf8c39073a3f9a5f7c1a700ae27a25f1c22d24a124de0cf89369513334c66c844b18f526ee5f98a89036226ea5bdcbef16f62f8a2e5d08b0b9517362bd85cc8dd3105c37446cb8aa20b2481686cb09fd03ee76c80fb1fa1247648e82fe98cb1c8c39086e51bea1e8a039c3591d6604cc0394c5180be3eea4d2c9a51c3d2fbe5bd8bee87b731ac62881c7227a0f6c6344c5199420f6c633422f829a053c3ec410b812a08ba084d19f0212324c0858c648213))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c4238805209208dc1e04093874a21140ba809310a50bb62d9884f02ea214c0fd8591109a13ac2c7818d10961a3c39186e50dae0e9442288511d3621044028b2f108e0c842488ef881271244428817510a60b742d9884f03f6164442684eb0b1e0e9442283950c4220fc20d82ed01250b76428818d1096012c41e41fb85ba063442585b3109e21440ba88530bfe3f2c0fd882685bb2144347818d109605d442987211bea0e944229101108e0b1471c8841059220fa0fdc8510b66213c34787230df20634425817510a61c846fa83a5108a440442387290cc6170c1088e91090a07ec26f86d7033a13dc0f688732272230c42141fb89f213ec162819d1c7207b4439418d907e1a3c39486630e461b942d9884f074a21140ba885305ba2104816858f0ebe0c8470e818d200a211a0c6c4c10b66213c34787290cc62104816858f240606343af81fb01220e9442287230dae44dc421847702ea214c613884d0afa1394363874d2242438c800898908ce125c389846123aa035c4054713908240b42c7898924a63db4162918085bb214434787211bea05d4429874d0e26211c16e88268e2721441d288450d1e1c846fa87230dca05d43f3885283f721441d2884508361a3c39586f30b66213c0ba8853091607ec87483890b1e21043248c01108d16ce4138ee310790e9642883a5109616cc389884f20821664426854b10391c4e428855b0b670e9442588510b6621042fc817510a61d2434787290cc620fc389884f205a309c2c7884d0afa1d7c30f880d0122220c7058b7f1426202a441c74910a205d442985b310821a3c41f8713109e1ca433183a5109640b42c7880d0122309c42684c10e9a0e7c8908c51216e03246628826901b10b44a14713874a212c0ba800f10151a3e0ba88531d1621422d9c8510b6620fc2b0881c8b670e9442584e50b66210c2c4817510a6214474587130122220c34788468e270e94425880b0b1246aa2d9c3a513a6212a1d2c80b10a21c4c0ba8853104e3a2c39183a5108208fc421885102ea214c3898e8b0e561bcc39486c30e461b1c37c882f01220c7441f43a5907a2144389817510a6209c74587230bfe1d3424085b30bf60e944178f7f107e211c0488e6d109d16ce038858d0df2210c40e819f20ba412c0678f4b239e02420bac851127205d42d9884a8e4b11ec78047138aaa20fa2d9c74d107a202c413804b0d6e0a0c72d9261103e20742d9819f1cc621320bac85102ea1c9436c880b104e4c244ca88431f9a26745e846f1807218a20bac96310a21bc40ba899501211bc62ad9281109d156e2ad883e82eb12f4428884102ea1c4c37889390c361d3441e880b104e4c2413b8fcd101a4c54427417582ea213c94b883c82eb214401c87131272258c420883d1016209c35b8a4d2612163c8c1817492c71b4c40549399272212c4b1899590164654413496390a2024449c884b108a4abc4b1884310161c8c36b86d3108244dc41f49639272212c4059309104d24e64288939104e36e44054939908a180c421841f072218ac39186d71d36202c420806d0072209c038858d17ae3d2c42380ab0121148627191070ef2083428685211c6206f2496c3211b3524a623c8c3a924f138c290490181a222da410c82112b521261ca8491249e391c39c86f90dca4c4c60347d7997a1f5c7718ccc8f6f4c242c58fbb064e143a0c4c5a9031116862d090268ee3197c4ca476389d6278a196c47906591d3e29f8acc8c9f02ac32746eb818a35a2277c4ef1b6d16a62d48b4884c7187c131442f885e24e2367c5e92141032e97f80ca8b4310e4642420d841a139c738858b23a607ca24cc5830b42312c24c82d703e51b2e01c8e8a8d2f09bc735467397fa2a3a337c6630d9a1bf492482c909be4602306c2e11ba5177e36b86e50b81175e310924d0b3213ac2fb83651d7a388c31985bb849a32722d0d13109ce083229dc6130afa0b043b145218c26268c28644d58b021d1a1e0c05721c606aa1d8c2712051058e272857d2246058c610437789ca15f400682df0fe20ffc95c8fd1217e0da604c83388657186c2fd8673051b410c6e641d19fae2ed433741c789ce0f020bacad3007221247e680d10c5a27d447387230dae331c64a89a1058a06743c8805681230ec456981d1156205d457e8fcd01222bec2ad862d0e461b5c47389f50c122b0c1638b0f109102460ba8afd0762071c57c860109aa2b4c0488848838f05d40e89265001e239a0baca9f03a205d42c184d507622ac43bc8a59051a258c57c854d03620da4195837682eb27d457d852107622b4c0e8858b02ea184c8558715109203440e34175953e2be457d896303a221243bc81748a432ac42af896289ab067426081d0876327d4473930903a10926932800e83a3212454f824915fa2ac457b853b0aaa07441d8929715fe3a2c39186d709a90ec61248afd156210cc57b855503a22bec31687230df21b5c1d8847d12c6067c65685d711ce0b140678900849307441248a9e89ab1a541d8cad3059a2c3a124caf70ef214820e8c96303a22bfc5588af715860b242ac819f09fe47bc4fa86ff0e222a7c36782491dc62bea124c3b115f227d42c084eb230107461248afd0f6e074466c8a9e83a3239c5588af715860b2452c89630ab2067c27f91ef13ea1c0434b86a71ece21240688ad303a2) (ReplayFast.packedGroup 6 0x77432283d51cba06dc70e8305038a46341818087001a01d420382d1107e2dac0d8880885a3037c16883a51c061a3a203c0df080d06de06f8645036e101e0ca8813120e0e9620e8c60836f18dc06f80c103ba191472e81b7080e0bc441f8db502120a7c61c83a500f1101e06f83d5224e3cac0e080ad0e9106de06f80c10c8a0f5472e8407224e07040db84138c6e0774084829f196d101e31b80df03ba3974393865b01be07743228e5d0cbe0bc43688d1714d6104c203465b8cb6041a393c2f1107d1b463478195036203b46a78d4b1a9234440128d4c8cf331346208c3e89f331540e48c52860f070c04c867882af386c31840c1818211e461d88c50d5a03060ab84f90da2030432283d50cd214dc63041b78b6620fa0abc4f90da203040ee864507aa39741838631036e184c181865f0e4e055c3a4cc7b007e32dc40747278c62184c2f48c770b1a1c4e10c822103b63b42203cdb518c10c1e2c6898309f21b44060864507aa0c1c63b84b0860f3de418341eb83261ad40f540e783ba19141ea86371cba360414f8d090c8e2ec4203810905e6039c6d68cf6860f077432283d50c6e39742fb87130c223d543ec90f721820a6464485ad060e0f6a389c1dd0c8a0f5438983d51226067c3348ca48e271c4c0cf8b7b0cd23502389c64507aa34c469786470826106456944f98da218dc24086d309f23e6c4c18071053e0e3435892a489f305d40ee80c10da6397432286d109020f5477584f90e26069c0688ad30832351407689da8e27067c958881a89f3069c1ea84f90cd234ba368c0c101be1b4c2fb8401090219141ea8e5d243e07743348c3b194a1c9c40d440181be3eec3c68f3081831b443898d0b01821d640188f0c81831b443898d0b0c8a0f5472e921f08fa10040ee870d01c6030461d80e90e4f491470189ea81831b44389870d01822d0c40d40e383ba19141ea86371cba0a7c0bb8e27037a0bfc1ed40c1907e342c32283d50e4e0e7406080e319a638741ac47278c8a0f5495f8cd31d7a4632389cf750da211f41e683d305b230ec0d3864507aa39748a881dd0e2614ec9228ca48e271c4c70181748e27069c1ea883f15660174203893701da04247ee8d468da311f432286d11ace10740ba46d18da2397423e864507aa3bac3698b43034e1c4c3938e0310351c9e6a280ed02e91c4e0d38ab3126e3292368ce5d1686275229dc53b083a20ea29dc83f083229b227cc19f13ed0776458881d0c8a077420e895a83bb07743f5895f0c8a207472e871301a21b4436f8685021d07760ee84f90e4e0b8472e864509f23af43a4881d25ae2fcc067895b07aa14ec4a2472783ba1d3472e864507aa13e428f85f71aae066c23f8f7e8a3f03fc0a5874e83bb1c9c27c86370c8a0f5472e87710a3e3e9c90f80ff02023bac90c8157026200748378095012e18f43ec81dd06723b9a3b8c74d18e91d3e0048b808e9b191440e80ed0e9339744a64727903a19141ea8e5d0fd231d4389c0ed129913e62fb84f8820f042414f81068d4b067c50f43a5874a37bc0e081c30ee23ad400588bc8d4730f40d381651a4e34bc6968d291a5600945a7468f9012034446a465b8ee223122dcc19f059e090435186a50dfa16e2083c1071b0119166718aad0c62184c2d945c3833e28c22d9c313231a0c522add11101a24baa29dc0ed05e610746d68d5b243e34ea27dc6b11f750f661ec89ca89f31e3449941c586060c1400f81c489ef2d3417f44978f264362233ccb9248d1186243891e8837134c76e43c18942196c8f44107874a42e4083930c874b270c62b4201840608021b7c0371b422072176d0b5062e429c62d42dd85c2066c66741b789ce28620c6c087011a16b42564175901620740c6884b0126067c41382ed081605d42fb858116de42647828841108e457c421418d831a258c27180930bee1d34405883d104e1de42c58d1f0a763bb46588f0506de38b4010418d901621340c68841036e213c8b58092831b21340db884f05da102c16e80910782163c41f83832082212c3e693010e9e0c8437f8845031a0e921e0c2dd01220f041c1883e87830b7404881fb10a6213430382ed08161c9c422883f078212143228f8d21d10f0641f833b109a06dc42783a506421f345c4884a874b0bb4049843710860b7404881fb10a620fc8d688471b36202a0dbc2ed05ba02440fd8853012606dc242848b091221144238437107e210c1d28841184e0b1c38886c722ba24b440543a585ba02440fd8853036e122c4228489108e0e7c2428f5a836f07ec42982dd012220fc3038389036d0bb6049863105da213c16e8091012620fc1c483a503f6214c3098615109a211420a8ba8874b024c16e809103f6214c2458ce310890bb604986310c2e20dc30a88451d7a213416e809102ea20740d882ed1096160c6d38d93082a20fa176c093103a18c430b88370c2a211475e884d0ff60e441ca8843108e4a4441341fb83f6024416ec093101648ac41341fb90164a04413884f012618440ba85f70b021e3484c8f051082211c421883f0726450c1638421090a0ecc96c8652831b1bcc24290e882eb20fc0ba884d0a9a20720bac18d109605d4655884e831b20742ac883e82eb20742af883e812721442d9884f0ab616cc427817510a621440c681fb0b1e164442684eb05ba188441e82ed1086)) (q (ReplayFast.packedGroup 6 0xce401092f7060206dc37083970bf60f8c46580c5065506de3af81ad80ba3c8484f41918bf6160431f810900f2186c00a85868213001c0844079886e383403c801504e1058e01a827717b9055e5a1805682973a8c0f840db803e036a084c0171cee009206dc58109e6036a07cc053023d03de2c081ab0322036e0ea811e805343840d540258c7a06ac7744015804a005411c858100523c1406d402b80aa21ba012c0290b0200cc015802508fa0d82012c02901b200c407b8437004a236a07bc0290062036408440298b021d1c07b8db9072e14bc014803510e6485c47740298052160400a85f1072e03dc2978e0b0ae20dec8088db9001a188c7b484370602447446e88ef11ce23b401c83891a0d00a600a80f71b7217c43f883970a5e003480885810296135408f80f903b600d4014920f02ae12fc4c688b5049e0502014c5f10ae2163c84f805d121200e4102802882af483c25f824f1141047e2b992f10aed03e607b83970a5e00546dc8873029623ba07bc5811e0a005411b82390b0203dc774802101f20ac40a58e8510e6047c47c414b8c460e5c21b84051cd5047e00a82370472160407b8ee900423a1434b810990e623ba07cc015046e08e42c080f71dd2008474290110be2188c1cb85fb1eda34e4928843710e630ac08f810911f203e4204826305720bec8ce85b481f303e412e824f1861042682c90670211047e4398909185608e411b8ee9004217c41f683f1058615b44398623023e1adc32a92750211047e1d0814f0ef6205a07bc0150be203dc73b81ac81ef00542f8858101ee142408f40298052242208fc237035503de00a82370472466c0d540298fde2aea00ac029086e00543ca84e51f3209ec1fc8cda805300540a5839722fe236a00ac14b0f2a139427980151ed233f400a8f990806055a00ac69702961e5427884e509e63e642c08623072e17ec0148015001203dc358826907f20adc136829905360dba014c40b0d2e052c3ca84f109ca13cc26f8f990b020e5c0ab819d03560fe401a90e3005a494408f802903b6453484f81b6805313941fc840b09e6137c2c0871f0ad615bc7f485cd02c6061c01f8029036f2acc32e88ee8053427c1f6802882c737844b441578d2e052c8088f990f2a160431183970bf63ba4991852f09ca16041fc805702ae07c403588ee82af015c11089871a0d052e2c085fb2162055c3118795029613942c083970bf6130c774932301b2236a0abc6970296188c3ca84e50b020e5c2fd84c31dd24c8c01980d9257e0c5402b890882971e5407b87630bf60f148cb410984f63fa415a88b2820f17e416a85051c4103a60748109020d044e252846d23f904264cf92e102261cf2083c0e9206644bc97084e524024c7c0ed816281d340cc492899f0fe60bac6e889e881cf1b4c46d40e3831a186c7ec84ad0b5e0d02060c167054d01d675e807480f7062c5d0407580f601e403a80c103ba191407183d50cd20b8418a8ab3156e154c6ea8b550a721bd428e40e38c6217a403c80c10c8a0f5472e85b3107e039c32f80e30b161424716832701fe104a073c6370c8a0f5406085b3107e01e40ee8e5d1a2a38b4893832701fe070408340e380f219141ea8e5d0cbe3cc407f8fbb082501ee03c80c100f6160c3188f790bd232c43cc912709d902ee07f814b1e6101ee03c80c105c201e406081dd0c8a0f5472e80bb243e03fc28f814b062a006c004801d00f636d40e083030d4502ee03c807503ba191472e83151dc6069c1ea8669107e2acc0cf8d4501da276203cc07901ce19141ea86310c2616cc72e86370c8a0f540ee80c100f202ec3188613098211fc7758ec9107e2acc0e08037053e067c07440bb80f211fc05d86b901c60f2a05dc0bb00f2039e35c908c81772864060888c80f3009403c803501823b3403c9103004a18c407383cd0c7a3974309865f18ee055c05d807503ba19141ea8bb302123cc407f84130c8e20fc684841507be153444e41098c62184c32283d50bd231dc0608e5d1dc616cc41f84130202025c08985b481cf1c341e480e38a0e3b1a03cc0250c6235ac2f585e91c661c32012c15700ea077432283d518ee039c012807914863af441f830305e101e605d83d50c8e0f4c1e7863d0bde143c653819f102100960738c770c6e055c05d80750182077432283d51cba038c1e983cf0c7a17bc8a8850f020e04240c982d1053e2d6c0b28079036e35d46b98d791a2600946b740e381ce1444071864507aa397490f81dd02ae02ec63b80e9033e01d45bd8d0908322482071cd0b148619141ea8e5d243e01d407141b787aa246c245846081cf3af472e81b7060e31dc0ab80bb0c8a0f548c683a501ce454454583cd0c7a3de21d2c0c10bee290c1e48f4720f1039e03a81dd0c8a0f5431b8e5d020e039c323883f0a76105444e82f30362362a183cebd0d6906de0db80750c6e39742fb86312206184c7c390dd03850b462fb8ebd060d06de01b81dc82af01d40db847102ad06de35c8637036e19141ea8e5d243201d406081dd07963c1c1e680db05a211ac13283751e620e94401868b07b63af487743a584ca11ac2fb82990c7e3dfc2b1885f1c921f52168c07502ad06de3ae8f071fbe0f3203ac07508ee3b1c2be807508ee030435686b9100501d6356864507aa397403a87e92432136a03acebd0182) (ReplayFast.packedGroup 6 0xb462cd9040858702140438eb0857303444d040b385061adc13780b2856f06c41218b7d1b2d09a683f833883c7187c848414d829a0aa410c821f20521de435a86330bd2185403a90951dc636740f1843b12520adc40e82dd2352321a0f1c7790c6618540a682a504fa0aa466d8075081640a484a8ee303c609a4161881c84d33b8c84a90290ef218cc2f4814d0552087c10c86b5056d078e35a8caf0a2e09a466e414d99b601d420586330c2a1de481490951dc605340f18141054625a413e82b9103a0b0c2a2895a858725544e889af137e03b4330848b0bba0f920f1c63319b60b0c0f185e92052425438942c3a0521de40a686330bd23b8c15a9269242225a215cc0750836484215bc2b50cfa078c76842699cfa3b1212ec287232e160410f81091eae447c98885750bd23f82112c57d0ebe115c31f41fd88e63ada0bfc277015d058e30888ee815f02bc0b186190c3a053465785e11e8e187423a88d108ea18640bf81b111d505fe23a88b0815f058c05586190c3a053465782a5054618442f0817f015e07f431f874708e609747cb8c09044909760d38057161606c446042258c22378a0fec17f02c6186430e814d05460a9481986110bc218f40fe8c090fd235520fec21d254e19642548e24815f02bc30c861d206618442f5849b0fd2355460485a30d0e37420bfc61d0c22297c0258a5a82c7186430e814d05460a94819861102c605c40b587e9044a05fc6048d5511b2012c46b417f82c6186430e82a502e20534308817f161623643f188c082ff058c00882a320660a940b58225015e015c0bf8edd099e45220bfc0af0bd208ac73881fc82c7186430e814d195e0a8c10886110bfa05fc24286590b1e09741348f9702c60adc4a88fc315190ade15b89bf17f615747e142b78fc625a42a18fc282c709a430e8619029a05fc1528f970c3a18643088caf04ba012c0af87e9056e0dfc76e861d0fd2184430c85e90b1614246f183c907860b5c636830302c50ade6048d55150a241453e426982fe0a8c242865904060a94057859b0455097658589bb0ce6121c12e417f8c3218740a682a50c2205fc15c89490c321874308814d195e0ae4152815f02fe09a415b81b113c90ae6152815f0c3218740a6817f04d24c14152815f0c3218740a6817f04d20adc15c8caf0362278215cc2a50c3218740a6817f02be09a49828940856f18643088b0b1482241451d4269829a28cc657893d0362277212eca810fc626c20bfc61d0c323e5c134804b056e05fc12e8be082ff3e5c0af86190bfa05fc4d78bd917ca15742188e34856f1874134815f0c320adc9828a8313661f8c5f542b782be09a4482809084d33e5c3088619161609740bfc58b195e18642f4850902fe104448b864b04d105fe0bf8ec304d3371c28c8db084bb184430c8c0904ba371c208817e84bb184430c8c091b8e192c48b41918a8241c2026c7b71ce101261aa8ffd027202f48c940478f3e097402381910092012c36592970f8d01263dd825d183a011c0c8862504d21ef4932800f009201343ed8df30ffd01360c886cb009901260c887850d960122134c6250c024bd4410862a84bb1efc0c8804704ba0644302878f0f3e064430087bd0bfe49ac3e3425da012259c314404d83224bd417b87bc8093064445a87730f0218147b540478f3e1c8c12e82b70f7e012402392910f0d011e3dd87ab0322012c94b857b00721b1c3b390990bca178c02387c7117e1e9a023c04d008e0d22024c72304d21c8c3728049009a15ec78282b9252e3c243da87c708a2024215cc19100961dba134c6e50092013413442b78e461e1c3b3858b0dca01240268f05122a09a63d58f350f69097639186c70f3e0644134804b0f0e1d1412e87ba84f7067426042698f0e1d9c3918269032200e46dc81910dca1b1c024804d008e1eac79a87b508ea0adc0488f3b084609ec3d342b7809a01243728f350f6a064450980ab0bca178c3e388bf047e1e9a13dcf7100e20cc41628f1a84d31c8c3dd87870afa1b1c12ec7670bf2182441687a71e7a02420c8c1910f3d08160688ad283db162c38a419183221f0c0f681910f86081403a840b0bee1d4478e874301a23d4c3b6420583221f0c03a843b0ed507b63a8828e832302440c887c30f6a07b43a88075040a1ec421b87aa840b01d41ea843f1e0a1d9a0f6c04d00923cd437386d9200e1d2a0c8c1910f850776480881c83231d9c2fb8751213104567fc819080b70a0404785fb08fe465c0258a0503ba012c4eb84f50c0a016c746811480b7121402584f500b604542aa86290e461ca439586f90d8e1b0c379831d1419016e27a805d0592016c8338a0883bb012c0368a01050236e404741b7873a0e641cd80db0fc20082047c06d0096189443c81b7011e2c845018a63162a2da42c086050aaa0e0c02d862b16561c8c39486c70cde0d1461b8b2c811f01b4025808f162615543828d32811f13d404785d2836f012c312887900da2c945698b170aaa34ca0d6c47503da26ac174419180a60154045808d1dcd063606d81aa82c721d441f40c5a16a324203ccdb911b6018e2fd801500f2160431f86950e8e0424071821f018a018c1bb81f102c60172062c5fb002a0a340c685810e8e1a5419c92f70602186c06283ff035903160c885fb0b0218fc08486950e8e036c0c6861b002a))) (q (q (ReplayFast.packedGroup 6 0x16ca05dd26b05d5028e08984a50156189415a82f9007202ec2398b430146383a05dc2b50296044c25484a5017602ac3128873143213541f0844116c10be605d804b029623a2175c04b11d10ad60a588c4835b00d48a9414b88ea044c25584a9035a052c2c08ffb197e447c7ab86548297044c0a580bb118d06b6089814b017606b42c088c6835b044c0b680bb029606b4153865108ea129405590990bc615c48178bdb118d06b610f88c6829711d425584a9094a02ac18a83310afe1ccc2d7869f0136019c1ae411382260bac041931d0176044c15a82eb118e05b4041902b0b023ed4032814b03590bae15a902b1eae3f6432c85eb0936447a15ac3350b3a4b02089d059009602ec474407d8c36481c7f9811300fa0af482242578c3617e483f85690ada15f42d39045229a2eb48fe422791961d7a05dc5f9017615f484c40e98c4a0be205dc0bb0156189422380bb01be189407482271a6e09dc01c8d42844f02ec10ec80b01fb034447040e981563f3205dc4c121c611c476e80bb1eea3e042838f05248102ee31280e91eda141c78280ba81d30f1c77640bb81560eb42224001800203f403a80e90b0607f400980bb0c5e087421b83db04ae089c204425781fa160c03a80e9002608742fc84e51b5d087607e8c1d01d201d421f8365076902ee2c18c1d05d603f4208877905a2095c528895b043a18cc81481c3056a1f8c30a80bb15ca2e1c5ba848b16f1104603a82990c66451c2f48cbf07861422113c5ef044e14221edc5830b960fa462843b5971236ea12bc25701fa01d42c18779086e12646c385f90c7e0f0c84f425781d2160c07e80130ef201d460e85f9087e095c27183f325a5095e2c180e901fa07f42e58c1d228e01d4317909f044f03a42c180130bf244ac6dd8f7f069a3bf207ec4e505d603a42c183b50c2e18c407e82271f0a004c12b82d10bf236bc1ed426b903a09ac4ad44078bf2138c7d642578bf2095c36484e90a4a2e7207ec3b505d603a42c180fd184a1b2207ec3b50c2e03a42c1801305d61a4416887611e6203f41edcfb704d90ed62c183db01d236ec60e8b8905b20ed21b2cbbf0fad07f60068e7123a6139c59e40e989ca03a42fc81fd06ca162c2858f7b082103a61b280e90b16142c9168c1d080e120c1a684119fa60baa203c58b1d8d0d962c58ec7245a0f0c3188ee3130103a69848c1d1dc60ed430480e9183a1cea074c58b245a3b8c6588d1f183a17e4765914704e203a41b28f1f0002093c25f44039176145c28a8d8887f34b5c46d43f187923ec21f2c40b0eb202021f1c9a107bf03440ba43db8a1217a48c343b584e2451a1b2c4eb249a46c42cc85f71d7a40a41b28e230b76064a1d4c657222e2f3a135c0c51b42325c1888d0f18b909262c18f05118908f67388f310751088e111841f07be1b4c11183c90e461b5c312823d157a0f6c55f423d87921c8c35084c1033a0f7c11186d70c4a08f4120826b04920f92135c3c90e461b5c13585f90e561bcc394866300720ed44f78aab159e2a642c58f0f105a163c04886b70ea6122c56e43b58bf203441f1913713d61e841da43e38bf227c43d783b58b16011c416809084d717543018acf04d62ab211ec3c90e4613041ef822309c617e431086d70072177411983e307ca08f41da89ef15561eb456783cf03420e1484e8ad10c9245f456943e595b2271c57343e389c617e42c18c4b19623bf21efc22307921c8c36b8625083e238447183db8722437c049422387be231426083df1cee00e40d083db08fa11dc23882230122312c92188e30c9223921edc4c1034206741e487230d420f6a1efc47f07be408430484c103420f2439186a1033a1ca433183e307b72e0c27185f90c42088c1ed85f487c7014c3d287a91afa1f041c282110b890f7e23f83c90e461a8427184c1033a188401c857d201638744b88b7f0b1e15b41ef80cf238e300c4bc811e87bf090411989ff209227c48d189f287b717cc119903107a10f4e8be88c487930f4c1e486f10c060f6c9358a9a87b70f2437886010c062b921e9c0390c5a3a2c1e4887d00723a2c1e4862d111e0f2401c8e8b0de2180c4178a3487930f241e986e1002a00e474589fe87a70f2400a89f5007218b421683c9002a27aa1e5c625125d0f2601c862d07921f4c1e5849d007218b420587251ad90f3e0d184c0879700e474583c90c5a0f2c2158858879700e47458b3107930f2401c8fcd0c590f2601c8e8b149a21b4316436b9c5a449c11d4047808e0daa001c04700050e9602386708743011c33a4397808e1a7210bc047042d0856023821486ab490c048423f955208fc5554349888a0054223432b85b6373a18ec49f0d110c5639b90b2859f0b3c0cf85b90bb6177427e8f41111507ae32f81ea83df3fd40f742e982a605543ec406980d2026a0fdc64125020ba40fd8a9d15a22abc03a840b22de417c41841fb85d22abc0fd8bbb167601d42058969033e417c44b41fb83f625cc174899b15ea0c7418a881c863b1dfc66c4315929e2bd455786111cca0b342a882e909ea26cc57a86110b423d5449482e11ab203b44d441fb85d22abc568819f062a2abc0cf807508162bd482f81fa862b2e7c42b4307887601d217dcb991ac10ba657a8611248e2abc57885510bee341c5578389173211f47078a3685bb156418f8a1b0d81) (ReplayFast.packedGroup 6 0x16b46f88611002e40cc90e833d223e05b40d6803714de22b2027cb411c91005e2fc804f0c22005c35b875f2182446c1128268802f005c027822f1cee184419e85af0b5a37c4145816d00c615f42fc863f0b5a01d4272857d0bf201e421b848300d24624822825706d6143a03cc61100ea10fc0598471077609a495140638afa184403a8e770bf23b740f88cd90346018c7764069890601f421f4063878625ea027c01705a213942be80051616261c260850902a23aac02785ad00d23b74031816702da0a2a031c0050d02001403183c30b662422034c4e50afa32c428484c10bf2004c0fe8635034a411417190991a163042027c4030a35005e0b5817305161d7c272857d16b9001600280170b163b7401d801108ee013c0b58173051613947bd875e809f005c0028edd007611dc008858b0146013c1418f650bf213947768f7b217a0dac113404f800a005c01d8edd1416004477180a3054e087c33e90bd1dd900ee00280171dc617e405d803b043e013c33e825c809f1304002403b800a130431280af1296001400b858b009e02ec143828500760a6c034816d064a081c8b94069800a005c05d858b015e363c771806924b20dfa034c0cb0076028c05d829b02be005c002858b009e0a1c14280af1dba17e42728e27018237c480980cd090a01e414690670ca6120c662856d06b20e8c0348ec10811033600280170076028c0578ee30c4a43dc53f86270e521cac33186f311da239c98a8cd71b96083c22040cba0ee005c03c8fcc817702bc31280bb239503063e588e6817702ec00b821f043200ec32b9033068102ee01d80af0146189488b87dc8077001400b85e9007648b204fc0230276027a01dc005002e3b8c2f4861924d200ec10f867d03420f3c30d80af1dba028c312837f017603a431283e5217902ee1e1843c8077001400b858b1dc617a430c9269014600ec2b881a10c3602bc76e922d20aa0d3405d8483078616cc55b8aad0122105c2de40bb8c36001400b8edd0c4a04b474040af815e1adc1418e5b000a005c76e80a31cee16bc05d801524c2266205dc017000a139405784c1050618740519117054e076c85e922c815f4164141861d000a005c2fc80a3041e02bc11184b3222e262c04482a7037e13040ed80f50a463312057c61d01460014369811d002e083c06f80cd1cee071a00bc005002e028636988c480d32eb47ca401780d200142fc80a30982005c2be84e5217e159483f8e0b1c3e17d41ff920f175a12fc0ec408b89c6078c7658508802f022c52680a300d200142fc84c1014226940ec80168143001472d84c101460ddc31a408b8146001426090d7002d01a6462800522fa001405184c121ae480c01dc64d0c3a186c312817e802f39c41ff400580d200140b3828700750016002804b002e27da010cbe90bbe2b4a00bc017004101fe30d829f015d00ee00287d0804b443432b402180d2028c2c0802103de0a9c18d8fb50b5a0ccc32a86cf0cb10086002862504ee01a40b685810546086406580571dd2120403f809a802f005c002804b00d21894010816d1f9e0a6c2c090151e0a3d5c88f80e3175e0d8c03f87e9088204bc0938d991aa235945b28dc5014200ec09f81f5042d008603481ef004a008403fc087232e447c2f085e301750086034808b00d601c40f78025014618f403f80208177194c1ba81468043036c010408b80d2028c35e8481011604c402b8a19006203da010c3330041022e03480a30d7a12048d7807f8d62015a012cfb50c4a3a0200bc00500d2028c3128fff02e2005c0128741093e3ed48b182a6804b0a1c58d401780d23ffc05188c7002e00941428fbf0e82019c2d240258c4a01a40028b1a802f05c423d8fff050e03048bc885e800b01a4051861d1cb60a0c82c86b7000a3ffc0b88e83092623fc0a58fb50176231a002c06900fe022c0028017000e00948114005811601a482c815702ce1adc0b680051e6636ac81d81ad00ad055e045807f00d21adc82c82831cb61874051871d054e052c40f926102aa1c0c02b86b11f7608c41d4408b80fe0f2439586f320b2121403486b70506396c30e80a3118e1204048902301160a9c0a5859b0177120442f87091bb2019c7498fee811718940af8d7f099101fe1e4872b0de64164242806901463c1403f8db9118e1614048808b02be017421684c881171adc141871d054e217c45380ad0d7d01fe0348f050d6e0a0c72182a300fe022c7fa85c902ae08aa034c0690d6e0baa034c0bb00d221cc0d6ca19211622348a940cb853a0a7c7fa833d0c3602ba034c0cb00d202ec02e8625035a41646d984d1069106b606580bb035a3f541bd8f7d211612d430d8eb30c764a7a0d6c05d0c4a09dc4e64069835a032c2d6806910e60a5c7fa8fb4852f0a9c14182ea80d316b40658581035a052c14b8fb500d10a5e00b8007004a403a0d6c0cb017601740518625050e49847ea8297035a2d0c21e8312835b21cc06d81ad03550a5e24982ea8297080c8e040cb8196012c46641138e620d7a065c1130c4a231c065800d00ba2c7414b40cb80ba00e472d80bb060218944e688c72066044c35b90590506187405183131846454c22283e7088e45d4065852905b6033468e8ea4822740cc05d84930d6e00e402e8113114e02b4463857f1382384c6118fda822702ec526805d234a)) (q (ReplayFast.packedGroup 6 0x1c5401a87790002185c2fb843f01c6004c126808b251a0b52071c035080e06ec68040dd8192028c2fb909911b9036e0518a950166036c55980c921561c540ce82c514a220fc03a840b04ea028c05980db15660324855820d242e138c658871525a63b2c508860911f9036e46e80a3152a032476380db090203742e8822113d503764ad819f156e154c1aa8d7681b7028c2fb80c921323b1c24080dd09ea02cc3098a1901b60b0419c40dd814640a405940db81462a5403a80db086e13d40d386b11f7603247638ea7107e256c06e80e3053206bc73980ee81c73d0c1538ab703c2154c0908da081bb028c0648ec7090217dc7ce87fc81b7028c54a8075019210fc78288dc819b083485540b3956a0176059805d157502ce46e80a3152a01d420580cd016603242fb909916de2adc557924317e9033606689eb014617dc58b8a1311e503360668091014627ac55991a911b90336051807513d6032476380b3156e17dc0668f091426364421c846f155a23ec424826716a503364f580a300ba03242fb80db168e03345b690991205036e05185f70f1a240a066cab7014601d4205851310922ab421b883f01ba03447a840b393d6017406480a30bee00040598a95022a08843588a1911ba42643c680f7005a00c4676816702da167c2e740b392b627ac2898a950442283c911405d952a028c02e8001156e144c06485f700ea256c2a380cd0b4210ec41680b31b6a037c64480db11a5033605780a300ba237406680c9014617dc84c8aaf00ba1b4c051805d00022adc4ad8547107e038c0518075081601740008ab70c2229b4535855b14d1038e2898c89036232ea06dc1b11a69033673b8cd88197119c0ac40a3814603262c089ea81472a5446e80a308f627ac55c882d1dba2acc02580bb8072308a051ca9513d602bc55c80a30bfe23747718ab701762acc304895b00ae1574804819d1572028c2ff80910f423f345558aa9018326840688942817727ac0578ee3156e2ae402583c91f9a1c8c37286d71572153c05789eb11ba08fc55585c10f9e2aba057c9eb1b722372051ca951572001455d408f9c3a1d5c275911880fb0f3c2fc802b0c3a13040d08dcf23a6346203ccc6314e23172015c02b00f901a602980551de100ae03c8069011e0014550802b122a028a015c0bb00d2028c30480db005606f492c80050c4a09cc6578079015e1f4c54c803d0982067452780910c0a18ac39586f30e52198c39186a1046a090440c8aa5152e034402340bb80f201a40478005154100ae034803b010a02642d780bb018217e427292030ebe075c0ec826909021f94015805f074617d40648137163e3a7495c40c1800a16bc05d80af079502ee04c85811696074c3c588610f2233f43fb40af80d2001401d859b224a194c0ad8fb9263d01a603c8069014630d4168800500fd01a6002806901ce001454c806900f20014048842300722a844f4840d1a6501a60028a9700d201e4048842300760f2439586f30e52198c01c8005262a2a9203fc091154200e454c85d3152d01e603f807d00f2028c057847b232e0014312836c815f11ec0028e3b1dba301203fc07d014601fc23d902280ff124c05582c3113501e603e803b00f2028c144849300760fbc60e847b043603c480b83dd02d2026c4d58065255501e61f7847b01560014397859b224a15ec3be865310c212847d0868902de165c2e7403b80fe01e4002803b0c3a17840578a1305022a82057c079014700144f4407f807617842be882d00f201f600288da80f300ec2f080790afa20b40b14069800a2a6201dc07d00762a6403e803b0c3a023c0518b3f00fa187404780a30c362b8c03e861d011e028c05785fd00d218ac03f80bb0b6e19940608a550e421aa411a92251285030630c8c04817700ec59340a380fe01f42fe861900d200ec057862b0e461b5c30d80a3098206741c88ae51342150c1d78b3522e22c8a057c07d0c3a023c01d8aa100760b4455240a3933a0eca03fc61d00fa00ec2bf807f011e01a430d85fd012218ac39186d70dca028c82383b3058a02bc59b845911e902be30e807d011e00ec59c40a38bfa01a403e803b0c561c8c36b807f0c363bb41628e951c5e2cca03fc5e90bd620143258f5a80fb024430889fd02c601e4051807d00fe01a42c589150c2225ac3088acb0c22186458585470c362ba4057840f155d02be1c3861d0c2217a424391090b8e2a9c19082110ae219348e540a38c2227f403c860902c501fe3088ada80fb01f43088b0c80fb0b4403cc0790c222c1203cc07d00f2184430c8b0b0ff601fc1c88ada80ff184430d8ae880fb184430e8a5e80f318444b540698c3618440404063904a256a027cb410fb1005e00b8619220e13ac833926b0b4e018c043804f0bee01d4034901907da2472034cbb508ba2712031c6190b4e195414d908920ce13ac88381d121e1013e00b86190b4e195414d9089067a4c7c5e08005009e05b4477404f8b4e422400280e3088a261c4358dbc802f005c027806325023024034828325b600145858a5f195e06c44b54069800a0a8c619806900fe465c084833c80d3069c5e14063809e018c35b827680c7013c13b9059029e005c0d6903300c605cc88f40638b5e16b4027827720b2053c6f880172502302414f800514de29245118d76809f1de402785af045e) (ReplayFast.packedGroup 6 0x58e312827700ba24346df416197ba01720aec9d30241056e03d863e82b31fac0904157884e1fd48ad414f89820482074c1210c4a053c77182f704e603a20a7c1210c4a053c0158c92829f04841248ee307f1048603d805d027e0a040a7805b02b20484055806d02ae056c5098a01126a37fa0adcdb902b5056602e813f02422a64213805b029e02ac0ab855500da1f7c54b41578bfe1814533414f80ba04fc2aa812101a6053c0158a99084e155c36e872b20a23f14533414f827e016c02e855505020484312815701b2035c13c806d02b2056c0ae8a010592299431387230df2053a0aec735086a14ac7508ba51d923cbc278861f1b82360a0adc4331051056603d813f0502284c02d415780ba048409f807b00b6404453282810aaa284c42a806d0c4e1c8c37c8a010592053e49a84fe828f166c329413f95420486025812113ed04f603d882d02e20122090c12105d504ee03d8e4c82430484025862504ee3f8c6dc86250f2d04be03d878c81531d4c94580a9027a0852090c07b14260baa087c07b142503d602e80f500022a8c2a286e881eb017407a85490a9a25f207ac05d161615844ac40e989ca0174776857d1d82273206dc05d1d962732069ca9d025e0cec074807500ba03d421b810f0706036c06984f5059226e430640d3824224fc097805d02760b1c09080db021e03a403a80d30816325436d8a3d0d86157c217413b824203a403a80f5086e289a090c0e900ea03d421b812f0242017409d82c5058e29dc5db858b0e2a266c15b8bb88277036c08780e900ea03d421b861501a604bc19d840b0242017409d858b03e604fc4cd8969136e32542a286db0dae198c8888c2715e904fe097833b01d2048403a80f5086e07cc06d805d027e2a1c15b8bf0827f0174097810f070603a403a840b0abe0c7c36086c50d8e1c645af8344827704bc19d80db00ba043c1c180e900ea03d421b82e117da26d42af8dd281b704bc02e810f070603a403a80f5086e034c20581210b6e000409d8bb701b60b1c13a8c95033a1b6c51c91a10d9a0d2a09dc0e900ea03d421b812f06760004170805d05923b8c0d3916f1ae2156449f410f821e024207ac10f01d203d40fd813b027e2fa209dc12f00ba0e0c0a780e901ea034c0a38af103f6048409d8d0701da157c4a7414f81d2043c472812100ea10fc23f8eeb18e5051e03d80e903f6239403a810f087e11fc00081b5147103d608780f5012104fe08788e501d201d421f847f1dba28da07ac0f5027604bc57a805d09160e0c08784b11a0904ee47280e900ea043c21f847f17a63b7451740f5825e01741c180e900ea102c16482dd135204bc02e838301d201d420582c905ba2bd408784b10242122c4a7812f00ba0e0c472812101a603a403a810f087e11fc77580ed1abd034e069810f025e03a403a840b00ba21ec4488437103a03d444981fb0ab20b240cf864723de1bbc87440f581d201d421b881d11ca11fc0908eeb025e043c02e833b0002225c2af82fb261203d2069c13b01a6207209dc1211071034e09783ab021e0cec074812100ba034c0008871112e157c418858b03e607ac827889481a704bc02e82c7021e03a403a840b1122224c1c181fb0ab24134167819f11022bd437780d316ce44b4263410f80f623940878a131061043e07488e508f6048403a84391dd610ec02e810f14ee266c5d580ed18f2157c2ac8bbb00022eda087c12f00ba0b1c07480d100ea102c64a86df0d0a0484087813b01da295a09dc0e900ea10e456f412f958203a45b788e4825b228402e412181d21de454e411f85ae0b7c68e41098ab2017207bc54500b903d64ef883101da28ba074ca9d00f603dc07a88e501d212047bf8af081d32bcc074804b07921c8c01c84f511ca015c0c6819d0fc22f9c82e40f780f603d457980e909ea239446384811efe28f207acaf301d227cc02e800515ea17fc47280f5033a3f2c16282c90f222b0207ac07b0b02381402b40f19ce203be272857d023e003c7e8836901f503a657789f301d22bcc4728609000a2bd42ff917d01de3a2c39187290e421cac36386631bea1bcc4b087b3158202448c1838725f645c42c9858f0b2a084c3af832100ba0d1c51582cb00b2123c33583a481df03a44c28af281d33b8c57840a5814a0852071c55f00b90376166805c81b72a140008a86819301ec3108479007215fc5ff832d1dca1d6c51282ff0b1e16ac3f78291090a09f48398373045605ac385826109ae05742949069088502ee1c2805c815302a40b084ca81670c3c02e407b80f602cc7bb407b817601ec60a80c9184502ee4b480bb183e16fc61140bb8166305a03dcc230166305c60f85bf016618ec2fc863912d20734609818b08aa01ec0d3803506c2303c38f8c1b03260d0c01c80ba819302cc0e58c16817717e42fb89968167308c05985f90bee00e406483dd034e02ea059c0b30bf217dc17a8946819317e42fb82f4816702cc2f08294816702cc2fc85f71812308a059c5f70bf20f740d380b30177292460940b3817617dc13b8c18815f074c8df8eac814710945ac405d91ba017405180c9051d01760578091016601745ab40b39556037455789eb0166017455980db014640a475e895b04de20fc20580d11cae0b3c19088f3055e2c4a02ec05d156a028c81480a31d7a032405190ab01b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e947698edf003e003415d8f5f212a18440d2913300f20ff40f38e4880f301741b78037103a066c1768c8c803301cc027816f00ba10e484f807900323b4a03cc201009e128424f809b015a01cc0b784d100ba10e421d8007213e3b4c00e8f5f023604c40d7407382de10ec03382e1000e01cc73884c080e70b8477084c080cf05bc027843b000e01e40338755032a0172033c07900ce05bc21d804f099a134424f84390156021402e8611023a044c06f805d00e6003417f909e80f3019c042816f08761e0c02784cd00f20a72089ce1d213d01e60b7804f099a1344024821a80cf05bc21d8783009e1334268849f094202ac308809b00f2019c0ee8049203e0acc0ef813102263ebc15684e50315077e6a9919309ca017a0eec57f1ccd01e60b7843b01be013c02e8007035e1d5403c41af81be14dc151419581be01e629b8078809f05bc0ca8611087606bc0ee82e108f2136462781af02de10ec0ee82e108f2013c26c41dd82de06bc21c8195229643042c786110cae10ec0ee918d03be1d040f780df0022005c7708e2d09b20d4c84a826b05320a1a0efc611032a461a0eec16f087210ec29083b0835f05bc21c81952182184402e909f03430dec13a4195a182184432b816f00ba10e40ca909f0c22195c84a825102de06842f884392182065424991f300ba10ec0039231035e4af4170897703c201e423c864f005e13640fe8037026e07720d7c4e5034305bc21c86110cae10ec00380ab03424254125818b047e08f4716872d12ed06860b7805d0872184432b90c1213e065630890fb212a092c0d7416f80ea001c4f4411b81560ba408d869a828f31f42258ce8800f31dc21c81471ede4a8434581ed000e10e40a38f6f2542286417f4147828e001c26981a1015610e4308843b04f2017476e8194828f10ec003814708f606840204147800e10ec02e81470342077c23c8a4500ba02ac85e909e828f001c05584390c2210ec13c805d028e427c1ad816e828f001c05584390c2210ec13c805d028e065684f816f85c200d44bb84790b1a2e2a0a3c43b01be001c05584390c2209e402e8001188e427c2828c9700f220540ca8545028e3684135880f1b1a35747938d20828f10e4308914b09260882003c00700cb11e410b400798ee10e40328007043e021c30881471ede08542d382ae828f31dc02e843b234e427a003c00718ed02c6178805c800f019400384cd0d1a18f477482010c223f6404d81470215001e003808d093e02c2003c05d087210ec0b7800700320bfc10b82e3213d05be10086110136125c8f4411982320172058d1f32182184432b80b1013632648f440b1a182184432b822506f90196308806503d22e145a280b102de1a341698065170a18440f48b45016205bc32b82b51c8247a20b7c0ab09420c72058c0b1010a0b4c37b81f48163019484d843b010e01945c28b4503d21844058801709a205bc32b909501be0174308900304e200dc125881d1202085403c40b1816201960328c76856b026c70b916880cb019423b84790c7a0ad402e84390c22332c84f802f167a0b8215ac065099a498a151cc6314f2317a14bc05d001a3b4c84f4065842e0b4c63b806508762d1430883c10546136424f8297005e0b842c58b3c852f0174308909f1dbe3dbc14b8f6104e90a5e02e909f1ede184410a829725ba089a157c61125ba461a14bc0df00ba184414b917b07fa00dc1b7819b103a24041768d248547005c9744065887646540328c2905c20a7602e8b450c220f0414b92a11992026c883827104ea228214bc05d1996427a0fac07511b5044e0988fef055a48d44bb40a98ea6460c97d837103ea02a203dc07b02250a5603d8fac825701ec095429180f63c82147c07b08010a3603d929e851701ec4de428980f62712143c07b13590a1603d8c6a850701ec294427d80f612da13cc07b134909d603d891c84e701ec7e3426980f60fda133c07b1739098e03d84c284c301ec43f425d80f6465a12cc07b04c5095e03d8f1c849301ec991423f80f619da118c07b213108be03d8732844f01ec5ef41b580f606d2112c07b06a1088603d8806843701ec6fd421780f6383a10ac07b2535084e03d8f7e842301ec485420f80f614b2106c07b07d5081e03d873e83fb01ec22f41fb80f60fca0f8c07b04b107be03d852683cf01ec93741e380f648120f0c07b1db5076e03d889883b301ec77e41d780f6418a0e8c07b1ddd017e03d805e839b01ec41641cb80f643b2079c07b01e5065e03d8196837f01ec840419980f606620d7c07b1dfd06b603d8faa834301ec0f3419380f61cc20c6c07b1c3d062e03d85f482ff113c87a84c882e709342b3416b80f617bc1974169a19e28a20a7c07b0c4610142fa40e98c4a017407485610a7903a602e80e908662072074c0e900ba285c0ac814f033a03a4090862500ba05a40b9816b13dd05ce304801104ee207406f890116e505ae01583e30bfe18144f3416992d200ac0ce862d0e461a840b4816b0bfe207415c898e82d729d45c88f8f10ed05a60ce862d0e461a8439486630dae1b1c015881d02d2255c7c789a682d317fc613895f070a0b1c38b913702d20ca43ce4169858e45720b1c0d1198e26820aec05d01d2285c312827919b50566090917700ba03a450b815d02b203a4312827700ba058c4918e51121d) (ReplayFast.packedGroup 6 0x480c2c7917d012200ac68d89fe80570f24272801522fa02444bc87290cc600e457391831439001600289e9002a36e40154015835e139473b88c50b0200540ac807d00fe01bc00a815907921ca433188c500ba23c446f8c2711da3b8c46d407f804223aa00ac02101d223ac023805d0ac201bc0d788c50042005403f80c91dda125416280d302ae238200ac3c90e521b0c015805d183a3b8c0488eed11be23c416280151bd62a6a064c8c50b02008401588f111d623b412b8f371e2901fe0378873033a008401588e100fe0fc404888f1084617fc3b288df018223b203fc021070101be0d78011035e3bb426088c51a3e0f3c73b80e9020e011c02e8561035e274c015802107e21c8c36b867f118a16042728eed1d820b14312806f087a24446ef401589823bb468f8c1d079e39dc01c8625210a00540b5810720aa3b2c81f88851f1501ee13b8cae80df456c1d980d3071e2462036d1830121015e58192e71589008602580db027e015c01080db00de01b40d3807f10e615ec2f3406d8096036c036805680df015c03280db0151015e06d804b13ee015c06d812f035d015e06d804b13ee036c025817f004208e411b85f307921c8c310803901b6012c04888e900de015c0ce8263035600d49288ac50f722c0c56a842302c6250a037c0db0149008606d802100de01ec03fc625118e24ba03dc02100fe1884434406f89d6008403f862103160f2439186e50072036c025862500de2224064904900f6046c4978005096211146f3411b81a60e3c359924c819301fc0378625087a036c27585a900420604015804b1112069c31082150afe062c1c783c90e4237d439186e500721d6c2778d7b0412046c5e2406f8b5201fc3108215004213ac064806f09de2322064c62110c501be2bf802100fe036c0258625125e00140e680c91495008602580db004201b608788e88043036c010806d00de024403f80db009604842458ae2824300ac06d812080df008406d83c909d618840c5838f00fe1604036802b00962ebc0a783a70256118c22d806f02ff166479f8aa080df024402585810e561bcc3908df50992057c0378e910b1e2d2c4c4929511d104ae39586f30e4237d4025812a829f1cac37987211bea1c8c372804b01a62dec226832102574934791858f1d222fe4037cba70ea6302a036c4eb0c42062c025806d11d100868eb807f09d618840c5838f07921c8c37280db0b5200841ce904908fa085406984ef02560cac03d806f0d663c6a03dc0db009606245bd40218b0213ac310818b071e0f2439586f30e461b94025802b175e06bc240807100f6053c0698b7b004238540bf414f8b0201ec19880fc80ff01fc0a7857f09d6075c069925f0056076c310818b071e0f2439186d701b6012c0dc81bb090201c41c680cf01224be46328bca837700ac3908df50e461b94025892b0f460242034c4eb00d2021404a81d3105506e603f814f09d618846fe818a829f01fc2bf84eb01b6497c02581d70c42062c1c7814f030207344664181809628fa0a7c57f09d6034c01583c901b6012c6328a4a80ff01fc06d8bee80ff053c27581d724be18840c584eb0b02036c01586250096034c1c783c90e4601fc02b819d012231943bb8add02c622a203fc0db00fd053e0a7810f01b606ba0a7c4eb03ae18840c580db09d61894463892f249a2d4415f40db89d615f407482230c42060406d925f1eca062a06dc0e9044608dc26084eb1cee036c0dc81a51a3a0bf42f9908500723b7466d814f049e133412c41b9879e0f4a0c0c01101b715f473b80e9044601741e487230dca42141ea86210072090c275851309823bb4658919b0cfe022c27381c7020e0b5413081d11b763a740c081bb052a0e3c1fd80d30642358c6ca8d9308a607dc0dc408b8c42036c0ec824d0115077e11d818a83bb0e2402e41b78c4a024a0d7c04b11d104860258b068153012c4fb40a580962a82023c04b12ca22c40d780470056048425e862500ba003c33f8969142e00ac090862d0e521cac33186f30eea25744b6918325f64a2c3a9848d091e16540524047835e048402e8159085a00e41e487290e56198c379877512ba2e344b480a9008d06be304893282df4adc0694121926603e6458810f012101b61cc839b0bde160407c81b6809713d4025812080b7273402e404b82de012c03688731b72016a025c04b00720f2439186f9033a13fc08ac2c900b9012e0d7816f03ba012c02d800500da160408a81b703be072c02b819d1cc62b1a0efc05b03ba05bc03681af000a160408a81b708fe13d4014805683bb01b446f41959eda034a09dcbe30315016e09d828102de043c02d413b8072065409d8c4502e904ee09d81af80da2a5a0caca99027701741e48723007201b402b819d1b9247ba089c1950f3601bc0d540fd8b1a0d74173835680db05bc2c6811302de01942c68f0b0c4a03f403683c90e4600e482e819f117201b41e48723007241740cf88b700da0f2439186d702de163497c813b01a503f607e8092832b07548f8416f93d213d446380791189047611880d28237326c3d180d2822712040ad40ab88ca034a04dc27f01a501e6240822e80e7387487d8e7521822dea033c11f04b5013e84f805c803f00d47664019858e0172003c05d00e6427c00c807300ce05bc02784d1093e128421c843b000e)) (q (ReplayFast.packedGroup 6 0x11f400a82d91c0e001416c817f088a02c200ac00501d205fc17a8015014a069c2228b628077003c0ec4031812a397a00ac217090201ba002c06f000a00ec097807c800b001408d803c800b0304077807d021e00f40488057000a0204057806d1f221f2436b858f0b221bbc0548581098e3c8c05380c6800b01f407785b7021e015c048803d022e005400282f5059e41740258739008e391c0548069014612042c68092802b00c4087809101de182402580c702ba02a42c885470c0e03dc3878485091200540a7812b198a0564055415d8312006461783b9034a1b7c11992b4822f01f4077810f00ae024401e819d03ae182402580c701ee02a497981891c5a080a07bc5910a8e181c3879183090a1224388814f02561b1c05583210df60b1495c40c781220e1c02540a796b20572049c15d02de031c0534047890a12240b7403b80fa03dc2c082090096045c01e803b2502011c0488093200e109436b86ef22221d4c24290670152151c06042098b02056c0a7806e84070eac0498327088e034469e40258d5e00945bb420182fe389c27b41ff85c2387415880fc83eb333c0e88cd083cf038c0c083d8835f17c42f6853106f6159a0d2c12b18a1063e2728e7704cd05fe90b806f242e36e403e415799fe112c682415583ba02ec5cd41518a1a14240d2863d2525015602a81628237034404940a782a2055c05340bd817a48da07bc07d019b043c03740c9835e00641dc40ad82362192042c109195100b60168209043901862c580cc805b11ec0b884d9019e05c48e7802d010a02b488282a900c2001c13791f880c305c406791cf005a02b41548277019e05c423d8133239e00b4056910505523a0435692a901260314030808702aa3ffc12a824b055a0924064817f07da07d2016c0cf043603dc1108171239e11ec100847b0d5a05c409992a908723ffc6eb810f239e0a64137862f039a00b40c78e87006e3e94135418fa5b6079c10582270bde09f4711402d834e00b42c4807681ef033c10d86ad02e211ec0998155021e3ffc1048f5d054e4aa4887822b03fe080c0e6821f044209bc31784391d0e05fc7d282ad019209ac0c7822f020a089407b80e3115508be28181a6844b10e4654881b1e9a140414b418f819e05c40c5823b031e088e08281748443043c03e421f8076478210dc47b0425082623b820902e2136418380cf012608240b8901108ee04cc8cc80c5055a0f446f481f484130c1c03742018552056c05681e5132507f66868319190507de06281f59b4207be0e78c8e824307bc88182d705be07b490b8613024107be8199103023e3ea2090c4e320660bfc4d18099024107b630984e317aa440c0c541db91ea060447b41d9827e02aa0ebc19f000906ee0dd810900022c020eac00f027e0f32010c1d5004206ec4a941d592aa042454840f781ee06ec4b440cb860e032a0e9c4430dda18ca02ec2ef00b90746184805c839f0c4402e41c7871601720ddc54d00b906e618b805c836f0c3402e41af885201720d5c2f300b90626210805c8303154402e417f889212ea0b5c4491bf1034e23480d282c711ac069415d8662034a0acc33701a5055e25180d282a3129c069414f88ea034a09fc47101a504ae1cf80d280a7014c15a40ef81de011a090c28b04d1046e27a885c8147028c04941179e0a01ba089c00101dd04160758da109f2041463381c918d103ee0c6802881e3129406940ef80fe03a6771807c81b70e0c02e40c9822e034a002c00516090306002896a815f001484940a9800a2c2a052c005149101fe0028aa680fb00144fe407b800a261a037c00511dd01b60028ae880af0014588404b800a2b2a023c005161900f60028ada806300143e240218a7e017200ad06f01a5003e1cc80d2800b001400785811e0a0052002c031002a015c03680050042011c1f887290cc600f400a800f0062182455e8ad700964b9c56c404b801e00f47718a98808f00f40078021008e152c2ae825f1dc6012a036c03d001e00540028db915b9015e8be8090807b00f400a810f001d00f601e83c90e4600c4260819d0122108c0b181b6807b003c010815d1dc600f4715803100420014260819d008e0fc43948699161229740d881ce807b003c01880210b02139426081510c4a01ec01080051526011c80487290cc615740078031002a45f430484c1033a00f402b8ac70122108c06040578362298404892e714a5012e0108aa28063003c0528ee300ae012c581402b890201c43c4802b0d6206ac01a803102260e3202bc015001e043c0028021008e15741f887290cc616dc025806d160e2c0402b809080db0054097800e805716042798b4b03aa02bc621400f809627dc3128015000a003c8be802100da0dfc1f887230dca130441180d301f60c8401580911bee27fa015c02b02b227ba036c625002a001400789fb000a27fc00a800522fa008403783f10e52198c4fc859100da27b2037c625002a00140078d9e8057001400a86250056003c00a802b17de00e624082128057012c4fb801500f2001426080150c4a03c40028021098203ec27280391cee0cdc0e89227002a1894015917d08823b840584039898200142be80150c4a003411880ee8057001400a86250056003405484e509823c5c4bc80ee8057005423f8213015200540028e77098239c47988e9d1e52) (ReplayFast.packedGroup 6 0x131400a813d1ec5011e04881dd003624ca021c0050ef200143198615029a27c4002814d000627bc002814d02ea015c4ea403383fa00cc0e78076806733e4679844b18fd009e002800300ea3d8c170912700d200046d2803f12d1008601990e68037038c6834009800a038c08488150002244a001c00500de01d4013862f04de00841de8003060e05fc004809902ee1a2c0a580430a650026002801b00ea009c137817f00de00240308021168648cc07f83c30c5e0ef407d8ee3078e06fc039804704d6041407181091149011e0028009168601d401083bd004e09bc31781bf00e60f1c1e1806f02fe0184919801b01fe03ec7718003060e021c0f38969020a0424408401b800a01d4013826f02fe01bc004806100422d0c91980ff078618bc1de80fb1d8e3b8c1e38307003606fc039836f03ca011a039c00500ea009c037862f00420f0c001830704023b5a023cda1103a216c075867918c6027c6b0401b800a01d4013826f02fe01bc004806100422d0c91980ff078618bc1de80fb078e000c183821902ee010c1b74009800a023c0378075004e18bc137802107860ef4001817f008e1bac07f81010036002479880950106025c0de89270d16062c2998291181a15a42c280d4808f00140108075004e18bc13783bd00060c1c023829f02ee1da403f81bf0101011e002808f00de008403a80270c5e09bc1e38003060e011c13582b10eaa02140d3807302ca329a039c00504d605fc40e8da100e606045de8968810b04840024047800a0f1c1de817f010a387434582b10eaa00ec04680990126011c6d08109024201ca049c07f037e1fe2042c00503da069c0b28093010a20ca049cda1018a07bc629408f800a01bc0108075004e09bc1de910705124962043c00500ea009c317802102fe1384345406f800a01d4037802107860992037c00502fe01d4010918d004e18bc13783c7077a000c037808900fe021c14f885f22ca0004919816501fe32a40dd826a810f001403a8021077a009c317806f011209bc04a81c300fe000c040406f800a009c1378075004218bc1de80030ed2078c037807f010300dc456407f9e620634150406f800a009c13780750c5e00841de817f231a04040f1800307860f1c183817b02b609ac0378507044501be002802100ea000c1e181a702ca32a41098118804f00140378021800a01d4010862f02c1002e0058ca8804300840278005004e05fc3bc8274804f18f40bf808d010e025c047804e80430014001807f012e1de4013817f00420f44072804f1c3a0de402e803a8043001403a83070006389c04b817f0736003c1df89cf00423b4c0274021800a017470e911b002a0084062804680ff00143bc817f00fd009e0bf921f22a20f42005cc9f036e3282001c00500ea05fc0018779004e18bc005809700ff09d4027407d9a0e01ee6758017836e33d200ac0150372073c6734015802a33c2005c003002e33c40058d07002b074467d400b800a002c38d8075004e18bc3bc80030029005e002800b0e3601d4013862f0ef2000c00b8ceb039e00546734043832e369200bc00500ea000c013800b0e3618bc3bc81b7037233d400ac17f1c3a068414682751da60c0c04c803b00ba089c744813a801700140138779000605fc3b4800b067e005c7b78bbf22a5002e00280270ef21da40b680750c5e000c183817f002a2ddc005807b17aa04ec2f785351c46010c744805c80f70014183817f002a2ddc0018e1d00ba000c23f81231d120f4202ec1fd008a017403bc157190101760dc8146808b34140dc8cee802b00140018307002a0652005c005004e1de403a8079000611fc3b4829f0c5e002c06b80d9077e048c0f18265008a069c83a4045895e41b40c681508017000c23f83d11d12001423f80270ef205b414f8265026e44a403b800b038241d2013c0050ef2000c0bf90950c6640a42f5802700ba182c0229227025901760028003205205fc04b83050259009e002847f000618cc2f583d101b232fc0138167054a0aa40a98134804f001484a87790c16001423f80030c6617ac1e89095060e05fc00a8b7702fe04b470e8123151100866778d0503a233e2001c00508fe3b1c0028075078e0ef423f817f0ef201ec31780030042162c27186d3134607b489d818b032e084411d402180f20014001807500f618bc3bc83bd24663b2427581de803f077405d89908007000c002807500f618bc1de877903c605fc8c6847f1dd60f1c14c829b009209ac01b8507003d000e002807500f618bc1de877902fe463423f8eeb078e0c1c2be925b03c605fc03e807f0042066465d8c6318f2227c6838ce5005202d453d8367028a07e465481c7072e009c0c1805d000501fe92d807d004232ec6318c79113e341c6728cc1016a29ec1b3814503f2071c1d083970d2606ac0c240218042073c65a8ce1048a31ca03eccfb18e232cc66f8245004101ee002806f82fe40a4036d18d00b501a609c80490af1015e002860f01da08d403a840b01a2486c34186ab021a3ce412340558d76414a028d0290009011e02386431145011e24880468097048c0bc40478912221a002c00500fd00f602880548063387401d400580fa03340024015801e04fc0bf812302da026c0b180311fad0016002858100f9001600a80e9000a01ec0bf844510d6340a00ac00502fe))) (q (q (ReplayFast.packedGroup 6 0xe60478eed098239dc033402d803a094414180a48057002c00e4025804a02ba00ec02d012a00ac028805b07ea0072018c05d01a500761818305003a025c081402b80a2010c0188cd500560242018c043007200c402680e8807300e4023403180620136023804d1bde1ad481d80d6809b04bc03f8140806300c44b4404780a20254023817f009a290c1e38303025901360218081191605d2021c09500f6010c023c0df043a3162021c0690086025403d80a703a601b2021ccd5012a01ec05381f503a60c147d281c50132025c82d80ab028100c60ee8cd48057036c04240298126042c04a40199a0a33e40598d08802f121c2488afe801b33540158cd5002205fc005800d0216317c1e383bf078a01f40e58021002e17c405f81af21fa13dc00c804d0051005e0bf8e1d035a08540c58ed3011a025c01d822d017a0172008c00d18be014c00d807d19aa002c0088053087e003462f83e9004200c46519133008e005a018c4fb1f7602fc7d44021849a083a00bc10119d5003666a810b0126335462f80171f4a003418183e9060202640f8809721160fd4085800b004217c4056826c80433354006830302fe0c0404c81f10216017c7dd80199946011c034400d9efa007400682b101c200c401d809702d6017200bc01719d60f1c7af801719d60f1c8f5929d0da62e3a008cc5f00a601ec04f8f5f00320c0c00b8ceb1ec6004494e4017802e341a00cc05318be01ec06f847b0036006408981b509f60354651401b9ebe3d8c14780208033317c029807b228a037c00c9133232a1c1a00cc05318be01ec06f8043000633ac06e80190036291c0978ba28087014c03d89690006010c4b2405399aa00ae0858092800b014c0024001800200aa003c007000903d600080f48197032c00240e78002039a090c0011cdd04760008ff6823700044004119800230b208bc5d7000904561eb8004821b0d6c002410b800232e2084c00105250416000817c820300044b740ff8002312207cc0011b0903de000810a81e700043c440ef800246ca076cf6f000903ae00088f481d300044ba40e5a59a001206cc001218d035e00089e881ab000450340cda48e0012064c0011c89031e0028001230d030600090868177459c00240b58002444a058d0c1000902be3ec8004815b00040d940ab800203ca054cc770009029e8138004814b392400240a39d7a001204fc4390009025631b8004812718c4002408f8c2e0012043c613000902160008a968107000454d4081800205e203fc001045101ee21d800480ef0004550407580022a92037c001154501a6000895880cb00040ed4061825e04e40ad806b1f3d015e000866680970004025405580022c62023ccb50392341a021c18101ba34fc95e8dd280630c14180817f1ebd00b67c28004804f05fc6f48030803f00044bf40158002236a005c00104e1002600088f680072a64000c0011dc6007c00588ec80030014005801f000600044674003834e0054001800b01be011c6298009195100560b2800b800a011c021826f0006015c8e2810f08f63bac02a8015000245ac17081a7001631bc64f893101da170a005c0050086015c08780150002069c8b5804700aa002c23d826f238a3bac00c80dd0d4a29cc0168b94802b015c005810f003e0054008802701ba291a016c0ed18cd009e0028057021e01d400a801108f604f4023801f19e204245234015800a015c005804308f609bc8e28171039a00b400f8003004e018400c8c5b19e23d7c262801500f5018602b810f003e288202ac057021e007c41a800500ae043c001800122d60b840d3881b015a327a005c00500ae043c030800100aa069c8b5800305c24714016800b18a63d7c262406180ae043c00f80031459015e0028057025e45ac00f89fa80af0014032817501a2015c02382cf00c23b8c00089f680cb000c0308ee313dd01860ba8005003e010c1378a5d00ca1b7c35386d500ae011c00f8003046a01a456982050b7201845fb4069800a011c03286df0d4e1b5402b801f008609bc001806f00c228b42c5807f03d601a2030c01f01a23d9c0ce89fb1dba162c8bd814f07260184584406f80ae000c037801901b60b84675406f80ae007c0018bc7008e000c08a810901b61832034c06903622f32034c0db1969019602b801f00062b6406880c880af015c00f8ac880af3b8c4f64047803e25a47718932803f015c00f8003008e01bc5694057803e000c4af4047808e00b400f800300ae043c06f807318be02ec4c74057805a015a023c01100ca007c0d3804701c632a402ac00302d1011e00f80031275007e1ef804702ea007c02a8069021e01da03fc005008609bc00181f280ef0244037c1dd003501a600180df00e5015607c80550b1601a408e88b080d3401c36f86a704f63d9a02ac005008609bc4a6401f800a011c037810f025e05d403a840b00d2437c02a896500060b8400f819b0302374a02ac005025e043c36d86fd00ea102c02a8155003501be0028075081605d4023806921be1b6c37e804304de01bc11a88af00aa235a039c0e318c501a62ee806900df001403a840b1162414c4744069800a176403a840b021e04bc04881dd003625744b2818120f501867b390cd21a1011e02380579266038c03080570035018600180df18c5015e0028075238a000c23d8c631ebe) (ReplayFast.packedGroup 5 0x5e0158029000e05fc70e804f078e00741e3813100720c2a007c029000e05fc007809b0076466470e804f078e0062007c015005205fc25e813f001e005c02783c7000e007c0d48132803f00a40bf84bd027e003c00b804f078e001c0b1801da33200660118174802f0de493d84b8800f12f40bf800901820aac182801d000e006400b848915d5007625e802b004a007c040847f001205fc06083050236023c02783c7077a03bc00e802d020a00dc03380fa805b3ae496b80c8804b102c004817f097a00ac0608305055604240af80250916009c1ca8fe50dc604441908032804f020423f800902fe046c047800f007a026c01d801d0186048c092826d032a04640ad8eb90be2047c142834f006e25a4908802c804b05fc041402383ee0094062402188ee01ec26e4005800a00aa005c00b172500760f8801c8037093400e401781ca005c00c400981ae006c0408db90011002e2448b968013006c040812f177a0024170801d0146006c082800b000a042404080b5010e008c02783e907ea0fb417e802104da34740358ead04ba219c0a7812700b9008e051843f0037002405180cb013e1344269801b1c3a035c0ff80310292043c788401b8012032c027801b0046035a00dc01d010e028c065804f00360024063817304e6009c0f0802f05c2064c26980d90a6e03f40a181e9022e03e2013cc5f004b318c0e78c5c804704bc1704013839e3412004c01d0146002c01c801d0146002c011800909c610fc009858b245a1824658808a802700740518023087e002c0438e770afa130477690850026081c2034023a2fa0026051808109a64c3a003c1d50096026a002c0a9000e00240bf800505c201e4004817f000e00145e480251161001e027801d00120fb415e81fb049602ba002c00902fe3bb40028d1f0142449a002c01d021a002408a84e501ea3bb48429193124a083426080351d563a5c2be9035004e0f54121818f20aa041c25f8ed901e23a7c002816b013a001c0c3803f1906008c02c866d0cf602e463c4007800e4a04016c0631a0d009e260800902fe4a0403f811d00aa03fc0d18d1f1dda13942bb81071ef500260038009087d009606f821d008d0026028804300d2001c94083bd078e0f0c0128027005a00dc03f810500c200240718ca9033e2852012c01d00860f1c1de805100d24a04047805301760294012868b050603dc01b4053803a001c940825104a600dc082822280a30074021808f00a20ef41e180fb00ce096c044803d04960092028c007087d01360688002808f4a0403287ed01d5010e00e804f01da010c047821504960c8a021c5b106f202c2012c0070049)) (q (ReplayFast.packedGroup 3 0x1c04283870021001e002800700160084048400b801600ac047817f019a024c0848057004d002e015808f02fe002c004800f019a2ddc06083050019003e003848501ca0242005c02100150036686801319f1002e0488007802a00a423f817f097a003c5bb8017000e033c1e3800d0062036c0948359001601146864007803200ac23f817f001e001c5b8830305fe025c0908133233205ac108823925110066015802908fe12f4047804f078e0ef40778019023e062c280815a803300a4015804f077a0f1c003801708fe05fc25e800f16ee023c07d8019233209ac05b801b03264ab401782e50092056a00ccb770065) (ReplayFast.packedGroup 2 0x18bbd0001000e0378003000a01da001c00700060f7c034819f03221bfc38086dd0d4e09042ee80dd076d0016089800182ea001c02680750002001408780d6800b001c06f80731161000603a800701ae0244002800b002a039c0008071090203cc00480408017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28364 : (runProg 6 (evenMask 217) (s28364,get4 s28364 0) p28364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28364 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4698,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),(R (R Z5236 u22 22) u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2237,Z5850,Z2237,Z2237⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z319 71),(R Z4866 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1585,Z5479,Z1585,Z1585⟩,⟨(R u126 Z2394 126),(R (R (R Z6774 u4 4) u68 68) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨(R Z544 u76 76),(R (R Z4994 u14 14) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1814 u100 100),(R (R Z5572 u29 29) u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2592,(R (R (R Z6872 u4 4) u68 68) u116 116),Z2592,Z2592⟩,Z3783⟩,⟨⟨Z811,(R (R Z5127 u84 84) u100 100),Z811,Z811⟩,⟨Z2036,(R Z5697 u100 100),Z2036,Z2036⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7594 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4761 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1223,(R Z5265 u22 22),Z1223,Z1223⟩,⟨Z2253,(R (R Z6014 u4 4) u68 68),Z2253,Z2253⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z337 7),(R Z4887 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1653 u94 94),(R (R (R Z5515 u29 29) u32 32) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2437,(R (R Z6799 u4 4) u68 68),Z2437,Z2437⟩,Z3564⟩,⟨⟨(R Z651 u93 93),(R Z5036 u14 14),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1871,(R Z5598 u32 32),Z1871,Z1871⟩,⟨Z2651,(R Z7020 u116 116),Z2651,Z2651⟩,Z3858⟩,⟨⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨(R u121 Z2123 121),Z5738,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2856,(R Z7728 u116 116),Z2856,Z2856⟩,(R (R (R Z4373 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5293 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2291 u76 76),(R (R Z6718 u4 4) u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3211⟩,⟨⟨(R u65 Z422 65),(R (R Z4919 u14 14) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R (R Z5534 u29 29) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R (R (R Z6827 u4 4) u68 68) u116 116),Z2461,Z2461⟩,Z3653⟩,⟨⟨(R u7 Z719 7),(R (R Z5066 u22 22) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R Z5636 u32 32),Z1931,Z1931⟩,⟨Z2670,Z7167,Z2670,Z2670⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5175 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2171,Z5771,Z2171,Z2171⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7763 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4412 u29 29) u93 93)⟩⟩,⟨⟨⟨Z284,(R (R Z4841 u76 76) u100 100),Z284,Z284⟩,⟨Z1384,(R (R Z5430 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2336,(R (R Z6744 u4 4) u68 68),Z2336,Z2336⟩,Z3333⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4969 u14 14) u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1759 u100 100),(R (R Z5552 u29 29) u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2509 57),(R (R (R Z6851 u4 4) u68 68) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨Z776,(R (R (R Z5107 u29 29) u84 84) u93 93),Z776,Z776⟩,⟨(R Z1976 u104 104),(R Z5672 u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2686,(R (R Z7285 u104 104) u116 116),Z2686,Z2686⟩,(R Z4042 u76 76)⟩,⟨⟨Z1114,(R Z5215 u22 22),Z1114,Z1114⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨(R u121 Z2949 121),(R (R Z7844 u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4736 u14 14) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R (R Z5242 u22 22) u32 32),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z324 71),(R Z4870 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1597,Z5486,Z1597,Z1597⟩,⟨Z2404,(R (R Z6782 u4 4) u68 68),Z2404,Z2404⟩,Z3469⟩,⟨⟨Z553,(R (R Z5000 u14 14) u100 100),Z553,Z553⟩,⟨Z1819,(R (R Z5578 u29 29) u93 93),Z1819,Z1819⟩,⟨(R Z2607 u116 116),(R (R Z6878 u4 4) u68 68),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3789⟩,⟨⟨(R u1 Z827 1),(R (R Z5133 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2047,(R Z5705 u100 100),Z2047,Z2047⟩,⟨(R u126 Z2815 126),(R Z7613 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1230 u84 84),(R Z5271 u22 22),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4893 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5521 u29 29) u93 93) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2441,(R (R (R Z6804 u4 4) u68 68) u116 116),Z2441,Z2441⟩,Z3572⟩,⟨⟨Z683,(R Z5044 u14 14),Z683,Z683⟩,⟨(R Z1897 u53 53),(R Z5610 u32 32),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2657,Z7087,Z2657,Z2657⟩,Z3862⟩,⟨⟨(R Z913 u84 84),(R Z5157 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2131,Z5750,Z2131,Z2131⟩,⟨(R u117 Z2863 117),(R Z7742 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5301 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R (R Z6725 u4 4) u68 68),Z2295,Z2295⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4926 u14 14) u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,(R (R Z5539 u29 29) u93 93),Z1724,Z1724⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6835 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u71 Z733 71),(R (R Z5071 u22 22) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5657 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2674,Z7219,Z2674,Z2674⟩,(R (R (R Z3993 u29 29) u76 76) u93 93)⟩,⟨⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨Z2180,Z5777,Z2180,Z2180⟩,⟨Z2908,(R (R Z7768 u28 28) u116 116),Z2908,Z2908⟩,(R (R Z4422 u32 32) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z4846 u76 76) u100 100),Z289,Z289⟩,⟨Z1391,(R Z5443 u100 100),Z1391,Z1391⟩,⟨(R Z2345 u125 125),(R (R Z6751 u4 4) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3372⟩,⟨⟨Z499,(R (R (R Z4973 u14 14) u29 29) u93 93),Z499,Z499⟩,⟨Z1763,(R (R Z5557 u29 29) u93 93),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R (R Z6857 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z788,(R (R (R Z5112 u29 29) u84 84) u93 93),Z788,Z788⟩,⟨(R u7 Z1986 7),(R Z5678 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2757 117),(R Z7499 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩,⟨⟨(R Z1123 u94 94),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u121 Z2955 121),(R Z7851 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4745 u14 14) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z5248 u22 22) u100 100),Z1182,Z1182⟩,⟨Z2245,(R (R Z5970 u4 4) u68 68),Z2245,Z2245⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z328 71),(R Z4876 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1602 u93 93),Z5494,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2413,(R (R (R Z6788 u4 4) u68 68) u104 104),Z2413,Z2413⟩,Z3503⟩,⟨⟨Z599,(R Z5012 u14 14),Z599,Z599⟩,⟨Z1824,(R (R Z5586 u29 29) u93 93),Z1824,Z1824⟩,⟨(R Z2612 u116 116),Z6904,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3827⟩,⟨⟨(R u65 Z847 65),(R Z5141 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2086 57),Z5716,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,(R Z7626 u104 104),Z2830,Z2830⟩,(R Z4318 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4776 u22 22) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1234 u84 84),(R Z5279 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2261,(R Z6558 u28 28),Z2261,Z2261⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u65 Z1689 65),(R (R (R Z5525 u29 29) u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2448,(R (R Z6810 u4 4) u68 68),Z2448,Z2448⟩,Z3613⟩,⟨⟨(R Z699 u94 94),(R (R Z5058 u22 22) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u117 Z1905 117),(R Z5616 u32 32),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2661 u116 116),Z7092,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3868⟩,⟨⟨Z926,(R Z5163 u84 84),Z926,Z926⟩,⟨Z2151,Z5758,Z2151,Z2151⟩,⟨Z2868,(R Z7751 u28 28),Z2868,Z2868⟩,(R (R Z4387 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R (R (R Z5419 u29 29) u93 93) u100 100),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6733 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3257⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1734,(R (R Z5543 u29 29) u93 93),Z1734,Z1734⟩,⟨Z2487,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2487,Z2487⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R Z5095 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1957,(R Z5663 u100 100),Z1957,Z1957⟩,⟨Z2678,(R Z7253 u28 28),Z2678,Z2678⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5186 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z2187,Z5788,Z2187,Z2187⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7808 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z293,(R Z4852 u76 76),Z293,Z293⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5453 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R (R Z6757 u4 4) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3384⟩,⟨⟨Z515,(R (R (R Z4978 u14 14) u29 29) u93 93),Z515,Z515⟩,⟨Z1771,(R (R Z5563 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6861 u4 4) u68 68) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3760⟩,⟨⟨Z800,(R (R Z5117 u32 32) u84 84),Z800,Z800⟩,⟨(R u7 Z1997 7),(R Z5686 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7544 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5226 u22 22) u29 29) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,Z5829,Z2222,Z2222⟩,(R u121 Z2962 121),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4750 u14 14) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1210,(R (R Z5257 u22 22) u100 100),Z1210,Z1210⟩,⟨Z2249,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2249,Z2249⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z332 71),(R Z4882 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1637,(R (R (R Z5511 u29 29) u32 32) u93 93),Z1637,Z1637⟩,⟨Z2430,(R (R Z6793 u4 4) u68 68),Z2430,Z2430⟩,Z3512⟩,⟨⟨(R Z646 u93 93),(R Z5019 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1832,(R (R Z5593 u32 32) u100 100),Z1832,Z1832⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩,Z3831⟩,⟨⟨(R u65 Z854 65),(R Z5148 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2115 121),Z5725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2852 117),(R Z7693 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4342⟩⟩,⟨⟨⟨Z88,(R Z4805 u76 76),Z88,Z88⟩,⟨(R u121 Z1277 121),(R Z5286 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,(R Z6694 u116 116),Z2274,Z2274⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4914 u14 14) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2452,(R (R Z6815 u4 4) u68 68),Z2452,Z2452⟩,Z3645⟩,⟨⟨(R Z704 u94 94),(R (R Z5062 u22 22) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1919,(R Z5626 u32 32),Z1919,Z1919⟩,⟨Z2665,(R (R Z7135 u28 28) u116 116),Z2665,Z2665⟩,Z3882⟩,⟨⟨Z943,(R Z5169 u84 84),Z943,Z943⟩,⟨(R (R Z2162 u46 46) u58 58),Z5763,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2884,(R Z7755 u28 28),Z2884,Z2884⟩,(R (R Z4397 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4837 u32 32) u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1376,(R (R Z5424 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2325,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2325,Z2325⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z484,(R Z4964 u14 14),Z484,Z484⟩,⟨Z1755,(R (R Z5548 u29 29) u93 93),Z1755,Z1755⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3710⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1972 u104 104),(R Z5667 u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2682,(R Z7270 u116 116),Z2682,Z2682⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z1070 u93 93),(R (R Z5210 u22 22) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2196,Z5797,Z2196,Z2196⟩,⟨(R u57 Z2945 57),(R Z7817 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z297,(R Z4859 u76 76),Z297,Z297⟩,⟨(R (R Z1445 u76 76) u84 84),Z5466,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),(R (R (R Z6762 u4 4) u68 68) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩,⟨⟨Z538,(R (R Z4989 u14 14) u32 32),Z538,Z538⟩,⟨Z1791,(R (R Z5567 u29 29) u93 93),Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6866 u4 4) u68 68),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R Z807 u76 76),(R (R Z5122 u32 32) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2021 71),(R Z5692 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7561,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u7 Z1146 7),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,Z5842,Z2226,Z2226⟩,(R u126 (R u121 Z2996 121) 126),Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4702,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1165 71),(R (R Z5237 u22 22) u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,Z5852,Z2238,Z2238⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z320 71),(R Z4867 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1586,Z5481,Z1586,Z1586⟩,⟨Z2396,(R (R (R Z6777 u4 4) u68 68) u116 116),Z2396,Z2396⟩,Z3433⟩,⟨⟨Z545,(R (R Z4995 u14 14) u100 100),Z545,Z545⟩,⟨(R Z1815 u100 100),(R (R Z5574 u29 29) u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2593,(R (R (R Z6874 u4 4) u68 68) u104 104),Z2593,Z2593⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R (R Z5128 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,(R Z5699 u100 100),Z2041,Z2041⟩,⟨(R u126 Z2809 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4762 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1224,(R Z5266 u22 22),Z1224,Z1224⟩,⟨Z2254,(R (R (R Z6022 u4 4) u68 68) u116 116),Z2254,Z2254⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z338 7),(R Z4888 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5516 u29 29) u32 32) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2438,(R (R (R Z6801 u4 4) u68 68) u104 104),Z2438,Z2438⟩,Z3568⟩,⟨⟨Z679,(R Z5039 u14 14),Z679,Z679⟩,⟨Z1873,(R Z5599 u32 32),Z1873,Z1873⟩,⟨Z2652,Z7040,Z2652,Z2652⟩,Z3859⟩,⟨⟨Z909,(R Z5154 u84 84),Z909,Z909⟩,⟨(R u121 Z2125 121),Z5740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z7729,Z2859,Z2859⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4816 u29 29) u76 76) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R Z5296 u22 22),Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6720 u4 4) u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3230⟩,⟨⟨(R u65 Z424 65),(R (R Z4920 u14 14) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1706,(R (R Z5535 u29 29) u93 93),Z1706,Z1706⟩,⟨Z2463,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2463,Z2463⟩,Z3656⟩,⟨⟨(R u7 Z720 7),(R (R Z5067 u22 22) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5644 u32 32),Z1937,Z1937⟩,⟨Z2671,(R Z7168 u116 116),Z2671,Z2671⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5176 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2173,Z5772,Z2173,Z2173⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨Z285,(R (R Z4842 u76 76) u100 100),Z285,Z285⟩,⟨Z1388,(R Z5433 u32 32),Z1388,Z1388⟩,⟨Z2339,(R (R (R Z6746 u4 4) u68 68) u116 116),Z2339,Z2339⟩,Z3335⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4970 u14 14) u29 29) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1760 u100 100),(R (R Z5553 u29 29) u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z6853 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1977,(R Z5673 u100 100),Z1977,Z1977⟩,⟨(R u117 Z2748 117),(R Z7288 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4046 u76 76)⟩,⟨⟨Z1115,(R Z5216 u22 22),Z1115,Z1115⟩,⟨Z2210,Z5806,Z2210,Z2210⟩,⟨(R u121 Z2951 121),(R Z7845 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),(R (R Z5245 u22 22) u32 32),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z5861,Z2242,Z2242⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z325 71),(R Z4871 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1598,Z5489,Z1598,Z1598⟩,⟨Z2407,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2407,Z2407⟩,Z3470⟩,⟨⟨Z559,(R (R Z5001 u14 14) u100 100),Z559,Z559⟩,⟨Z1820,(R (R Z5579 u29 29) u93 93),Z1820,Z1820⟩,⟨(R Z2608 u116 116),(R (R (R Z6879 u4 4) u68 68) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5135 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2048,(R Z5706 u100 100),Z2048,Z2048⟩,⟨(R u126 Z2816 126),Z7615,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4231 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1231 u84 84),(R Z5272 u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2258,(R Z6538 u28 28),Z2258,Z2258⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4895 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1659,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1659,Z1659⟩,⟨Z2443,(R (R Z6805 u4 4) u68 68),Z2443,Z2443⟩,Z3574⟩,⟨⟨Z689,(R Z5046 u14 14),Z689,Z689⟩,⟨Z1899,(R Z5612 u32 32),Z1899,Z1899⟩,⟨Z2658,Z7088,Z2658,Z2658⟩,Z3863⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5158 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2136,Z5753,Z2136,Z2136⟩,⟨(R u117 Z2864 117),(R (R Z7743 u28 28) u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,(R Z5302 u22 22),Z1368,Z1368⟩,⟨Z2310,(R (R (R Z6726 u4 4) u68 68) u104 104),Z2310,Z2310⟩,Z3254⟩,⟨⟨(R u65 Z431 65),(R (R Z4927 u14 14) u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1725,(R (R Z5540 u29 29) u93 93),Z1725,Z1725⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z6837 u4 4) u68 68) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R u71 Z736 71),(R (R Z5072 u22 22) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5658 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2675,Z7220,Z2675,Z2675⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨Z977,(R Z5182 u84 84),Z977,Z977⟩,⟨Z2183,Z5778,Z2183,Z2183⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7774 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4434 u32 32)⟩⟩,⟨⟨⟨Z290,(R (R Z4847 u76 76) u100 100),Z290,Z290⟩,⟨Z1392,(R Z5444 u100 100),Z1392,Z1392⟩,⟨(R Z2346 u125 125),(R (R Z6753 u4 4) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3373⟩,⟨⟨Z500,(R (R (R Z4974 u14 14) u29 29) u93 93),Z500,Z500⟩,⟨(R Z1764 u100 100),(R (R Z5558 u29 29) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3757⟩,⟨⟨Z794,(R (R (R Z5113 u29 29) u84 84) u93 93),Z794,Z794⟩,⟨(R u7 Z1987 7),(R Z5679 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2758 117),Z7515,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4083 u14 14)⟩,⟨⟨(R Z1124 u94 94),(R (R (R (R Z5223 u22 22) u29 29) u93 93) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2219,Z5818,Z2219,Z2219⟩,(R u121 Z2956 121),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4746 u14 14) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1201,(R (R Z5249 u22 22) u100 100),Z1201,Z1201⟩,⟨Z2246,(R (R Z5974 u4 4) u68 68),Z2246,Z2246⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z329 71),(R Z4877 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1603 u93 93),Z5502,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2423,(R (R Z6789 u4 4) u68 68),Z2423,Z2423⟩,Z3505⟩,⟨⟨(R Z621 u14 14),(R Z5015 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1826,(R (R Z5587 u32 32) u100 100),Z1826,Z1826⟩,⟨Z2613,Z6956,Z2613,Z2613⟩,Z3828⟩,⟨⟨(R u65 Z849 65),(R Z5142 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2089 57),Z5718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2833,(R Z7628 u116 116),Z2833,Z2833⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4778 u22 22) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5280 u22 22),Z1235,Z1235⟩,⟨Z2262,(R (R Z6562 u28 28) u116 116),Z2262,Z2262⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z387,(R (R (R Z4908 u14 14) u32 32) u84 84),Z387,Z387⟩,⟨(R u65 Z1692 65),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R (R Z6811 u4 4) u68 68),Z2449,Z2449⟩,Z3620⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u117 Z1909 117),(R Z5617 u32 32),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2662 u116 116),(R Z7093 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3875⟩,⟨⟨Z938,(R Z5165 u84 84),Z938,Z938⟩,⟨(R (R Z2157 u46 46) u58 58),Z5759,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2869,(R (R Z7752 u28 28) u116 116),Z2869,Z2869⟩,(R (R Z4389 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,(R (R Z5420 u29 29) u93 93),Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6734 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u26 Z460 26),(R (R Z4954 u14 14) u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1743,(R (R Z5544 u29 29) u93 93),Z1743,Z1743⟩,⟨Z2493,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2493,Z2493⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R Z5096 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1968,(R Z5664 u100 100),Z1968,Z1968⟩,⟨Z2679,(R Z7254 u28 28),Z2679,Z2679⟩,(R Z4006 u76 76)⟩,⟨⟨(R u117 Z1053 117),(R Z5190 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2188,Z5790,Z2188,Z2188⟩,⟨(R u57 Z2939 57),(R (R Z7810 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z294,(R Z4853 u76 76),Z294,Z294⟩,⟨(R (R Z1442 u84 84) u90 90),Z5458,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R (R (R Z6759 u4 4) u68 68) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3385⟩,⟨⟨Z519,(R (R (R Z4979 u14 14) u32 32) u100 100),Z519,Z519⟩,⟨Z1773,(R (R Z5564 u29 29) u93 93),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6863 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3762⟩,⟨⟨Z804,(R (R Z5119 u32 32) u84 84),Z804,Z804⟩,⟨(R u71 Z2016 71),(R Z5687 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7549,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5227 u22 22) u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2223,Z5830,Z2223,Z2223⟩,(R u121 Z2963 121),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1212,(R Z5258 u22 22),Z1212,Z1212⟩,⟨Z2250,(R (R Z5998 u4 4) u68 68),Z2250,Z2250⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z333 71),(R Z4883 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1638,(R (R (R Z5512 u29 29) u32 32) u93 93),Z1638,Z1638⟩,⟨Z2431,(R (R Z6795 u4 4) u68 68),Z2431,Z2431⟩,Z3545⟩,⟨⟨Z647,(R Z5022 u14 14),Z647,Z647⟩,⟨Z1835,(R (R Z5595 u32 32) u100 100),Z1835,Z1835⟩,⟨Z2632,(R (R Z6996 u28 28) u104 104),Z2632,Z2632⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),Z5732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2853 117),(R (R Z7695 u28 28) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4806 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5287 u22 22),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2280,(R Z6702 u116 116),Z2280,Z2280⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4915 u14 14) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,(R (R (R Z6816 u4 4) u68 68) u116 116),Z2453,Z2453⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z5063 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,(R Z5629 u32 32),Z1924,Z1924⟩,⟨Z2667,Z7154,Z2667,Z2667⟩,Z3883⟩,⟨⟨Z958,(R Z5170 u84 84),Z958,Z958⟩,⟨Z2163,Z5765,Z2163,Z2163⟩,⟨Z2885,(R (R Z7757 u28 28) u116 116),Z2885,Z2885⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4838 u76 76) u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1378,(R (R Z5425 u29 29) u93 93),Z1378,Z1378⟩,⟨Z2326,(R (R Z6740 u4 4) u68 68),Z2326,Z2326⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1756,(R (R Z5549 u29 29) u93 93),Z1756,Z1756⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R (R (R Z6846 u4 4) u28 28) u68 68) u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3712⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1973 u104 104),(R Z5669 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2683,Z7274,Z2683,Z2683⟩,(R Z4026 u76 76)⟩,⟨⟨Z1103,(R Z5212 u22 22),Z1103,Z1103⟩,⟨Z2198,Z5799,Z2198,Z2198⟩,⟨(R u57 Z2946 57),(R (R Z7825 u104 104) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4511 u100 100)⟩⟩,⟨⟨⟨Z298,(R Z4860 u76 76),Z298,Z298⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5474,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R Z540 u76 76),(R (R Z4991 u14 14) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1802,(R (R Z5569 u29 29) u93 93),Z1802,Z1802⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z6867 u4 4) u68 68) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z808,(R (R Z5124 u32 32) u84 84),Z808,Z808⟩,⟨(R u71 Z2022 71),(R Z5693 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7562 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,Z5844,Z2230,Z2230⟩,(R u126 (R u121 Z2997 121) 126),Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),(R (R Z5240 u22 22) u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z5854,Z2239,Z2239⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),(R Z4868 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1588,Z5482,Z1588,Z1588⟩,⟨Z2401,(R (R Z6779 u4 4) u68 68),Z2401,Z2401⟩,Z3439⟩,⟨⟨Z547,(R (R Z4996 u14 14) u100 100),Z547,Z547⟩,⟨(R Z1816 u100 100),(R (R Z5575 u29 29) u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2596,(R (R (R Z6875 u4 4) u68 68) u104 104),Z2596,Z2596⟩,Z3786⟩,⟨⟨(R u1 Z823 1),(R (R Z5130 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2042,(R Z5700 u100 100),Z2042,Z2042⟩,⟨(R u126 Z2812 126),(R Z7596 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4766 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1228,(R Z5267 u22 22),Z1228,Z1228⟩,⟨Z2255,(R Z6286 u116 116),Z2255,Z2255⟩,Z3071⟩,⟨⟨(R u7 Z342 7),(R Z4891 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5518 u29 29) u32 32) u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2439,(R (R Z6802 u4 4) u68 68),Z2439,Z2439⟩,Z3569⟩,⟨⟨Z680,(R Z5041 u14 14),Z680,Z680⟩,⟨Z1876,(R Z5601 u32 32),Z1876,Z1876⟩,⟨Z2655,Z7074,Z2655,Z2655⟩,Z3860⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5155 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2860,(R Z7738 u28 28),Z2860,Z2860⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4817 u29 29) u76 76) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,(R Z5298 u22 22),Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z6723 u4 4) u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,(R (R Z5536 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2472,(R (R Z6832 u4 4) u68 68),Z2472,Z2472⟩,Z3658⟩,⟨⟨(R u7 Z722 7),(R (R Z5068 u22 22) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5655 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2672,Z7211,Z2672,Z2672⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z969,(R Z5178 u84 84),Z969,Z969⟩,⟨Z2175,Z5773,Z2175,Z2175⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7765 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨Z287,(R (R Z4843 u76 76) u100 100),Z287,Z287⟩,⟨Z1389,(R Z5434 u32 32),Z1389,Z1389⟩,⟨(R Z2342 u125 125),(R (R Z6749 u4 4) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3337⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4971 u14 14) u29 29) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1761 u100 100),(R (R Z5554 u29 29) u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6854 u4 4) u68 68) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1981 7),(R Z5674 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2749 117),(R Z7358 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R (R Z4065 u14 14) u29 29) u93 93)⟩,⟨⟨Z1118,(R Z5220 u22 22),Z1118,Z1118⟩,⟨Z2212,Z5808,Z2212,Z2212⟩,⟨(R u121 Z2952 121),(R (R Z7848 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R (R Z5246 u22 22) u32 32),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R Z4874 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u93 93),Z5491,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2409,(R (R Z6785 u4 4) u68 68),Z2409,Z2409⟩,Z3471⟩,⟨⟨(R Z569 u28 28),(R Z5005 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1821,(R (R Z5584 u29 29) u93 93),Z1821,Z1821⟩,⟨(R Z2610 u116 116),(R (R (R Z6881 u4 4) u68 68) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R (R Z5136 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2052,(R Z5707 u100 100),Z2052,Z2052⟩,⟨(R u126 Z2818 126),(R Z7616 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4314 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4774 u22 22) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1232,(R Z5274 u22 22),Z1232,Z1232⟩,⟨Z2259,(R (R Z6550 u28 28) u104 104),Z2259,Z2259⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5523 u29 29) u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,(R (R Z6807 u4 4) u68 68),Z2444,Z2444⟩,Z3575⟩,⟨⟨Z691,(R Z5048 u14 14),Z691,Z691⟩,⟨(R u117 Z1900 117),(R Z5614 u32 32),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,(R Z7090 u104 104),Z2659,Z2659⟩,Z3864⟩,⟨⟨(R Z915 u90 90),(R Z5159 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2140,Z5754,Z2140,Z2140⟩,⟨(R u117 Z2865 117),(R (R Z7746 u28 28) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R Z5310 u22 22),Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6729 u4 4) u68 68) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3255⟩,⟨⟨Z436,(R (R Z4931 u14 14) u22 22),Z436,Z436⟩,⟨Z1726,(R (R Z5541 u29 29) u93 93),Z1726,Z1726⟩,⟨Z2481,(R (R Z6838 u4 4) u68 68),Z2481,Z2481⟩,Z3675⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1955,(R Z5661 u100 100),Z1955,Z1955⟩,⟨Z2676,(R Z7222 u104 104),Z2676,Z2676⟩,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨Z983,(R Z5184 u84 84),Z983,Z983⟩,⟨Z2185,Z5780,Z2185,Z2185⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7801 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4446 u32 32)⟩⟩,⟨⟨⟨Z291,(R (R Z4848 u76 76) u100 100),Z291,Z291⟩,⟨Z1393,(R Z5447 u100 100),Z1393,Z1393⟩,⟨(R Z2347 u125 125),(R (R (R Z6754 u4 4) u28 28) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩,⟨⟨Z503,(R (R (R Z4976 u14 14) u29 29) u93 93),Z503,Z503⟩,⟨Z1765,(R (R Z5559 u29 29) u93 93),Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R (R Z6859 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩,⟨⟨Z798,(R (R (R Z5114 u29 29) u84 84) u93 93),Z798,Z798⟩,⟨(R u7 Z1990 7),(R Z5680 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2761 117),(R (R Z7529 u28 28) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4091 u14 14)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z5224 u22 22) u29 29) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2220,Z5825,Z2220,Z2220⟩,(R u121 Z2957 121),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4748 u14 14) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5251 u22 22) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2247,(R (R Z5978 u4 4) u68 68),Z2247,Z2247⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z330 71),(R Z4878 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1604,(R (R (R (R Z5509 u29 29) u32 32) u93 93) u100 100),Z1604,Z1604⟩,⟨Z2428,(R (R Z6790 u4 4) u68 68),Z2428,Z2428⟩,Z3508⟩,⟨⟨Z629,(R Z5016 u14 14),Z629,Z629⟩,⟨Z1829,(R (R Z5588 u32 32) u100 100),Z1829,Z1829⟩,⟨Z2619,(R Z6982 u28 28),Z2619,Z2619⟩,Z3829⟩,⟨⟨(R u65 Z851 65),(R Z5145 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),Z5719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2834,(R Z7683 u116 116),Z2834,Z2834⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4781 u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5284 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2269,(R Z6622 u116 116),Z2269,Z2269⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2450,(R (R (R Z6813 u4 4) u68 68) u104 104),Z2450,Z2450⟩,Z3633⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u117 Z1911 117),(R Z5618 u32 32),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2663 u116 116),(R Z7105 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3880⟩,⟨⟨Z940,(R Z5166 u84 84),Z940,Z940⟩,⟨(R (R Z2159 u46 46) u58 58),Z5760,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2876,(R Z7753 u28 28),Z2876,Z2876⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4829 u32 32) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1374,(R (R Z5421 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2322,(R (R Z6735 u4 4) u68 68),Z2322,Z2322⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z462 u14 14),(R Z4956 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1744,(R (R Z5545 u29 29) u93 93),Z1744,Z1744⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R (R (R Z6843 u4 4) u28 28) u68 68) u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3707⟩,⟨⟨(R u71 Z746 71),(R Z5097 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1969,(R Z5665 u100 100),Z1969,Z1969⟩,⟨Z2680,(R (R Z7255 u28 28) u116 116),Z2680,Z2680⟩,(R Z4010 u76 76)⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2189,Z5791,Z2189,Z2189⟩,⟨(R u57 Z2940 57),(R Z7813 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z295,(R Z4856 u76 76),Z295,Z295⟩,⟨(R (R Z1443 u76 76) u90 90),Z5463,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),(R (R Z6760 u4 4) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩,⟨⟨Z531,(R (R Z4985 u14 14) u32 32),Z531,Z531⟩,⟨Z1787,(R (R Z5565 u29 29) u93 93),Z1787,Z1787⟩,⟨Z2560,(R (R (R Z6864 u4 4) u68 68) u104 104),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R Z805 u76 76),(R (R Z5120 u32 32) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2018 71),(R Z5688 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7558 u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5228 u22 22) u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,(R (R u121 Z2964 121) u125 125),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4754 u29 29) u76 76) u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1217,(R Z5259 u22 22),Z1217,Z1217⟩,⟨Z2251,(R (R Z6002 u4 4) u68 68),Z2251,Z2251⟩,(R u121 Z3057 121)⟩,⟨⟨Z334,(R Z4884 u76 76),Z334,Z334⟩,⟨Z1640,(R (R (R Z5513 u29 29) u32 32) u93 93),Z1640,Z1640⟩,⟨Z2433,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2433,Z2433⟩,Z3550⟩,⟨⟨(R Z649 u93 93),(R Z5029 u14 14),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1839,(R (R Z5596 u32 32) u100 100),Z1839,Z1839⟩,⟨Z2634,(R Z6997 u28 28),Z2634,Z2634⟩,Z3840⟩,⟨⟨Z864,(R Z5150 u84 84),Z864,Z864⟩,⟨(R u121 Z2119 121),Z5736,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2854 117),Z7698,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5289 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2289 u100 100),(R (R Z6713 u4 4) u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4916 u14 14) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R (R Z5532 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R (R Z6822 u4 4) u68 68),Z2454,Z2454⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R (R Z5064 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R Z5630 u32 32),Z1925,Z1925⟩,⟨Z2668,(R Z7163 u104 104),Z2668,Z2668⟩,Z3884⟩,⟨⟨(R Z964 u84 84),(R Z5172 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2164,Z5768,Z2164,Z2164⟩,⟨Z2888,(R (R Z7759 u28 28) u104 104),Z2888,Z2888⟩,(R (R Z4403 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4839 u76 76) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1379,(R (R Z5428 u29 29) u93 93),Z1379,Z1379⟩,⟨Z2332,(R (R Z6741 u4 4) u68 68),Z2332,Z2332⟩,Z3319⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z4967 u14 14) u29 29) u93 93) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1757,(R (R Z5550 u29 29) u93 93),Z1757,Z1757⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R (R Z6847 u4 4) u28 28) u68 68),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3713⟩,⟨⟨Z754,(R (R (R Z5104 u29 29) u84 84) u93 93),Z754,Z754⟩,⟨(R Z1974 u104 104),(R Z5670 u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2684,(R Z7276 u116 116),Z2684,Z2684⟩,(R Z4030 u76 76)⟩,⟨⟨Z1105,(R Z5213 u22 22),Z1105,Z1105⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R u57 Z2947 57),(R Z7826 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4518⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4861 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R (R Z6771 u4 4) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨(R Z541 u76 76),(R (R Z4992 u14 14) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1805,(R (R Z5570 u29 29) u93 93),Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6868 u4 4) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R Z809 u76 76),(R (R Z5125 u32 32) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2023 71),(R Z5695 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7590 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z5233 u22 22) u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,Z3018,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),(R (R Z5241 u22 22) u32 32),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2240,Z5855,Z2240,Z2240⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z322 71),(R Z4869 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1589,Z5485,Z1589,Z1589⟩,⟨Z2402,(R (R Z6780 u4 4) u68 68),Z2402,Z2402⟩,Z3441⟩,⟨⟨Z550,(R (R Z4997 u14 14) u100 100),Z550,Z550⟩,⟨Z1817,(R (R Z5576 u29 29) u93 93),Z1817,Z1817⟩,⟨Z2605,(R (R (R (R Z6876 u4 4) u68 68) u104 104) u116 116),Z2605,Z2605⟩,Z3787⟩,⟨⟨(R u1 Z825 1),(R (R Z5132 u84 84) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2044,(R Z5701 u100 100),Z2044,Z2044⟩,⟨(R u126 Z2813 126),(R Z7610 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4199 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1229 u84 84),(R Z5269 u22 22),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,(R Z6310 u28 28),Z2256,Z2256⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z4892 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5519 u29 29) u32 32) u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2440,(R (R Z6803 u4 4) u68 68),Z2440,Z2440⟩,Z3570⟩,⟨⟨Z682,(R Z5042 u14 14),Z682,Z682⟩,⟨(R Z1894 u53 53),(R Z5602 u32 32),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2656,Z7082,Z2656,Z2656⟩,Z3861⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5156 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z5742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2862 117),(R (R Z7739 u28 28) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4379 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5300 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6724 u4 4) u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4925 u14 14) u22 22) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1723,(R (R Z5537 u29 29) u93 93),Z1723,Z1723⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z6834 u4 4) u68 68) u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u7 Z725 7),(R (R Z5070 u22 22) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5656 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2673,Z7212,Z2673,Z2673⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨Z971,(R Z5180 u84 84),Z971,Z971⟩,⟨Z2177,Z5776,Z2177,Z2177⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7766 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩,⟨⟨⟨Z288,(R (R Z4844 u76 76) u100 100),Z288,Z288⟩,⟨Z1390,(R Z5442 u32 32),Z1390,Z1390⟩,⟨(R Z2344 u125 125),(R (R Z6750 u4 4) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3341⟩,⟨⟨Z493,(R (R (R Z4972 u14 14) u29 29) u93 93),Z493,Z493⟩,⟨(R Z1762 u100 100),(R (R Z5556 u29 29) u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),(R (R Z6856 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z787,(R (R (R Z5110 u29 29) u84 84) u93 93),Z787,Z787⟩,⟨(R u7 Z1984 7),(R Z5677 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2755 117),(R Z7375 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R (R (R Z4067 u14 14) u29 29) u93 93)⟩,⟨⟨Z1121,(R Z5221 u22 22),Z1121,Z1121⟩,⟨Z2216,Z5810,Z2216,Z2216⟩,⟨(R u121 Z2953 121),(R Z7849 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4742 u14 14) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1175 71),(R (R Z5247 u22 22) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,(R (R Z5954 u4 4) u68 68),Z2244,Z2244⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z327 71),(R Z4875 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1601 u93 93),Z5492,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2411,(R (R Z6786 u4 4) u68 68),Z2411,Z2411⟩,Z3501⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z5009 u14 14),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1823,(R (R Z5585 u29 29) u93 93),Z1823,Z1823⟩,⟨Z2611,(R (R (R Z6883 u4 4) u68 68) u116 116),Z2611,Z2611⟩,Z3826⟩,⟨⟨(R u65 Z845 65),(R Z5138 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨Z2825,(R (R Z7625 u104 104) u116 116),Z2825,Z2825⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4775 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1233 u84 84),(R Z5277 u22 22),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2260,(R Z6554 u28 28),Z2260,Z2260⟩,Z3107⟩,⟨⟨(R u71 Z368 71),(R (R Z4906 u14 14) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5524 u29 29) u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2446,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2446,Z2446⟩,Z3611⟩,⟨⟨Z693,(R Z5049 u14 14),Z693,Z693⟩,⟨(R u117 Z1903 117),(R Z5615 u32 32),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2660 u116 116),Z7091,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3866⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5160 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨(R u117 Z2866 117),(R Z7750 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R (R Z4385 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4823 u29 29) u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1370,(R (R (R Z5418 u29 29) u32 32) u93 93),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6731 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3256⟩,⟨⟨Z440,(R (R Z4934 u14 14) u22 22),Z440,Z440⟩,⟨Z1729,(R (R Z5542 u29 29) u93 93),Z1729,Z1729⟩,⟨Z2484,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2484,Z2484⟩,Z3677⟩,⟨⟨(R u71 Z740 71),(R Z5094 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1956,(R Z5662 u100 100),Z1956,Z1956⟩,⟨Z2677,Z7223,Z2677,Z2677⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z5185 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2186,Z5782,Z2186,Z2186⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7806 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4450 u32 32)⟩⟩,⟨⟨⟨Z292,(R Z4849 u76 76),Z292,Z292⟩,⟨Z1427,(R Z5449 u100 100),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R (R Z6756 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨Z514,(R (R (R Z4977 u14 14) u29 29) u93 93),Z514,Z514⟩,⟨Z1767,(R (R Z5560 u29 29) u93 93),Z1767,Z1767⟩,⟨(R u121 Z2548 121),(R (R Z6860 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩,⟨⟨Z799,(R (R (R Z5115 u32 32) u84 84) u100 100),Z799,Z799⟩,⟨(R u7 Z1995 7),(R Z5681 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),Z7543,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4099 u14 14)⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5225 u22 22) u29 29) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2221,Z5827,Z2221,Z2221⟩,(R u121 Z2961 121),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4749 u14 14) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5255 u22 22) u100 100),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2248,(R (R Z5986 u4 4) u68 68),Z2248,Z2248⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z331 71),(R Z4880 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1605 u93 93),(R (R (R Z5510 u29 29) u32 32) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2429,(R (R (R Z6791 u4 4) u68 68) u116 116),Z2429,Z2429⟩,Z3509⟩,⟨⟨Z632,(R Z5018 u14 14),Z632,Z632⟩,⟨Z1830,(R (R Z5591 u32 32) u100 100),Z1830,Z1830⟩,⟨Z2620,(R Z6993 u28 28),Z2620,Z2620⟩,Z3830⟩,⟨⟨(R u65 Z853 65),(R Z5146 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2112 121),Z5724,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2851 u53 53),(R (R Z7692 u28 28) u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4334⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4799 u29 29) u76 76) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u121 Z1276 121),(R Z5285 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,(R Z6666 u116 116),Z2271,Z2271⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4911 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R (R (R Z5529 u29 29) u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,(R (R Z6814 u4 4) u68 68),Z2451,Z2451⟩,Z3644⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5061 u22 22) u84 84) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u117 Z1914 117),(R Z5619 u32 32),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2664 u116 116),(R Z7133 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3881⟩,⟨⟨Z942,(R Z5167 u84 84),Z942,Z942⟩,⟨(R (R Z2161 u46 46) u58 58),Z5762,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2878,(R (R Z7754 u28 28) u104 104),Z2878,Z2878⟩,(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z4830 u32 32) u76 76),Z247,Z247⟩,⟨Z1375,(R (R Z5423 u29 29) u93 93),Z1375,Z1375⟩,⟨Z2323,(R (R Z6737 u4 4) u68 68),Z2323,Z2323⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z473,(R Z4960 u14 14),Z473,Z473⟩,⟨Z1746,(R (R Z5546 u29 29) u93 93),Z1746,Z1746⟩,⟨(R Z2503 u128 128),(R (R (R Z6844 u4 4) u28 28) u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3708⟩,⟨⟨(R u71 Z748 71),(R Z5101 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1971 u104 104),(R Z5666 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2681,Z7268,Z2681,Z2681⟩,(R Z4014 u76 76)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5209 u22 22) u32 32),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2194,Z5796,Z2194,Z2194⟩,⟨(R u57 Z2941 57),(R Z7815 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z296,(R Z4858 u76 76),Z296,Z296⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5465,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z6761 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3412⟩,⟨⟨Z535,(R (R Z4988 u14 14) u32 32),Z535,Z535⟩,⟨Z1788,(R (R Z5566 u29 29) u93 93),Z1788,Z1788⟩,⟨Z2570,(R (R Z6865 u4 4) u68 68),Z2570,Z2570⟩,Z3775⟩,⟨⟨(R Z806 u76 76),(R (R Z5121 u32 32) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2019 71),(R Z5691 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7559 u104 104) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5229 u22 22) u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2225,Z5840,Z2225,Z2225⟩,(R u126 (R u121 Z2992 121) 126),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1222,(R Z5262 u22 22),Z1222,Z1222⟩,⟨Z2252,(R (R (R Z6010 u4 4) u68 68) u104 104),Z2252,Z2252⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z336 7),(R Z4886 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1649,(R (R (R Z5514 u29 29) u32 32) u93 93),Z1649,Z1649⟩,⟨Z2435,(R (R Z6798 u4 4) u68 68),Z2435,Z2435⟩,Z3563⟩,⟨⟨(R Z650 u93 93),(R Z5035 u14 14),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1844 u4 4),(R (R Z5597 u32 32) u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2635,(R (R Z6999 u28 28) u116 116),Z2635,Z2635⟩,Z3854⟩,⟨⟨(R u26 Z879 26),(R Z5151 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 Z2121 121),Z5737,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2855 117),(R Z7723 u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5292 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6717 u4 4) u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4918 u14 14) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R (R Z5533 u29 29) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R (R (R Z6824 u4 4) u68 68) u104 104),Z2459,Z2459⟩,Z3651⟩,⟨⟨(R u7 Z716 7),(R (R Z5065 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R Z5632 u32 32),Z1928,Z1928⟩,⟨Z2669,(R (R Z7165 u104 104) u116 116),Z2669,Z2669⟩,Z3885⟩,⟨⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,Z5769,Z2166,Z2166⟩,⟨Z2897,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2897,Z2897⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4840 u76 76) u100 100),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1381,(R (R Z5429 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2334,(R (R (R Z6743 u4 4) u68 68) u104 104),Z2334,Z2334⟩,Z3326⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4968 u14 14) u29 29) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1758,(R (R Z5551 u29 29) u93 93),Z1758,Z1758⟩,⟨Z2507,(R (R Z6849 u4 4) u68 68),Z2507,Z2507⟩,Z3715⟩,⟨⟨Z758,(R (R (R Z5105 u29 29) u84 84) u93 93),Z758,Z758⟩,⟨Z1975,(R Z5671 u100 100),Z1975,Z1975⟩,⟨Z2685,(R Z7284 u104 104),Z2685,Z2685⟩,(R Z4038 u76 76)⟩,⟨⟨Z1108,(R Z5214 u22 22),Z1108,Z1108⟩,⟨Z2207,Z5801,Z2207,Z2207⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7828 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4534⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4862 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1578 u32 32),Z5476,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2393 126),(R (R Z6772 u4 4) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨(R Z543 u76 76),(R (R Z4993 u14 14) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1813 u100 100),(R (R Z5571 u29 29) u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R (R Z6869 u4 4) u68 68) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R Z810 u76 76),(R (R Z5126 u32 32) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2035,(R Z5696 u100 100),Z2035,Z2035⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7593 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z5234 u22 22) u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2236,Z5846,Z2236,Z2236⟩,(R u57 Z3019 57),Z4671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28364 ok28364)
