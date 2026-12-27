import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s32163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14630469643) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 117659287601196) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758963857) (lf 9150548947436481200212) (lf 13758963857) (lf 13758963857)) (node (lf 16175194345) (lf 7305703376888051138596) (lf 16175194345) (lf 16175194345))) (node (node (lf 221195) (lf 7822194189957278826520) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 1008922871206674484) (lf 4228243495) (lf 4228243495)) (node (lf 8120885273) (lf 9150639029324633423974) (lf 8120885273) (lf 8120885273)) (node (lf 3211529) (lf 1071965570347876420) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 85765396955164) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 123157785346106) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 13690830888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 126459138850916) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1071957876316946452) (lf 66527500738633) (lf 66527500738633)) (lf 3449251))) (node (node (node (lf 1597573) (lf 1053954470104891403) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 8043744281021662281772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 1053958869493825620) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 918828891648401540) (lf 8412535036313332006936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695639569) (lf 119855223881780) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909905995) (lf 5534689829625983565832) (lf 52232909905995) (lf 52232909905995)) (lf 3195157)) (node (node (lf 954848893111279762) (lf 100066027552796) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 69823216672799) (lf 117661166649416) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474425509) (lf 828743704692031500) (lf 128108474425509) (lf 128108474425509)) (lf 3277145)) (node (node (lf 1946329101) (lf 1117002666804314152) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 7896161336625625464904) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 855785094336987158) (lf 132506789388489) (lf 132506789388489)) (lf 10200743947))) (node (node (node (lf 2483200005) (lf 1053962166686400523) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 963872580610506804) (lf 26940786647049) (lf 26940786647049)) (node (lf 1745106) (lf 1026938371241181270) (lf 1745106) (lf 1745106)) (node (lf 7986667575) (lf 999900284157935664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 8265042148516679974936) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1080992560946430004) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 7305604282303086018568) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 963853893275631750) (lf 10470015004) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235375299) (lf 136353133035596) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 8781343810401557757964) (lf 128108608643239) (lf 128108608643239)) (lf 3424613)) (node (node (lf 6375596059) (lf 1026943867054456872) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212802) (lf 8412724213885960978504) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943843) (lf 101165405077530) (lf 16040943843) (lf 16040943843)) (lf 116557292929064))) (node (node (node (lf 1368199) (lf 8043483061248158040088) (lf 1368199) (lf 1368199)) (node (lf 128654538801314) (lf 918844280247222324) (lf 128654538801314) (lf 128654538801314)) (node (lf 135804116066455) (lf 9150612004428334268512) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563509310) (lf 130854232637508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1450129) (lf 8412679151501408124952) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708973774) (lf 8781388844198808289288) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473717)) (node (node (lf 84122774184073) (lf 94566456066088) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821735768226848774) (lf 131955757547606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 999900281742016524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 123156108116112) (lf 136347898544168) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695943) (lf 9150539935839179931724) (lf 1695943) (lf 1695943)) (node (lf 132507192058063) (lf 999900283084193824) (lf 132507192058063) (lf 132507192058063)) (lf 117656804573236)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 16175079625) (lf 8486511196778003169364) (lf 16175079625) (lf 16175079625)) (node (lf 1974505) (lf 1044936279626416164) (lf 1974505) (lf 1974505))) (node (node (lf 81000833945388945089052676) (lf 8412490000317058220056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1080980466318344244) (lf 11879702695) (lf 11879702695)) (node (lf 8120868937) (lf 1117019159881777254) (lf 8120868937) (lf 8120868937)) (node (lf 3326217) (lf 8781650087062056714310) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 7822194192156302082076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325107) (lf 131953878499386) (lf 12819325107) (lf 12819325107)) (node (lf 15772475619) (lf 891787497708224520) (lf 15772475619) (lf 15772475619)) (lf 3342663)) (node (node (lf 120407060603027) (lf 15033172008) (lf 120407060603027) (lf 120407060603027)) (node (lf 7047028807) (lf 15301853284) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 5903651740395191353366) (lf 66528037642281) (lf 66528037642281)) (lf 3416479))) (node (node (node (lf 1335443) (lf 1117009264881107028) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 8855419034664868462636) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916739) (lf 8486484176279750525014) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 1080987063388209204) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224209946) (lf 7305577260705321746440) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326229)) (node (node (lf 1237015) (lf 8633913981795782049820) (lf 1237015) (lf 1237015)) (node (lf 12819316918) (lf 128656283091016) (lf 12819316918) (lf 12819316918)) (node (lf 15369781412) (lf 7453151215494289850380) (lf 15369781412) (lf 15369781412)) (lf 3440987)) (node (node (lf 88521223348365) (lf 1008922871206674472) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 9150539933640156676168) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 1071957876451164182) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1008889888475185176))) (node (node (node (lf 11074084997) (lf 119855223881739) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 13422362676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1745044) (lf 1053959969005453398) (lf 1745044) (lf 1745044)) (node (lf 16577781975) (lf 891809487940780080) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 9150485864056349065240) (lf 2214731785) (lf 2214731785)) (node (lf 3557187621) (lf 131949851967540) (lf 3557187621) (lf 3557187621)) (node (lf 53332690001951) (lf 6493974564656153624584) (lf 53332690001951) (lf 53332690001951)) (lf 3211559)) (node (node (lf 1253401) (lf 8634031075386093895708) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 123159530176596) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 7453205258689818394636) (lf 135805324288199) (lf 135805324288199)) (lf 3359079)) (node (node (lf 1318945) (lf 1035953265466703912) (lf 1318945) (lf 1318945)) (node (lf 182524098199564) (lf 8486529204579442917448) (lf 182524098199564) (lf 182524098199564)) (node (lf 1957999) (lf 7305649331493499338784) (lf 1957999) (lf 1957999)) (lf 131948911853579))) (node (node (node (lf 79791760533807327459983364) (lf 774702701744554008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1035937872303685684) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 1035951068054077536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1974497) (lf 1071965575314260038) (lf 1974497) (lf 1974497))) (node (node (lf 1812127763) (lf 963853891597418520) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 954863185017077814) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 7305658325498614562824) (lf 122610177982670) (lf 122610177982670)) (lf 3424567)) (node (node (lf 101715094462601) (lf 125351036878888) (lf 101715094462601) (lf 101715094462601)) (node (lf 127007083520195) (lf 125358956118106) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 7453376395475658784780) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 11208532131) (lf 1026915279751774252) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 8855446073854818779212) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913796814) (lf 8560145022098342395936) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 128651921014836)))) (node (node (node (node (lf 548875) (lf 16644104312) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 11543756844) (lf 125355869642914) (lf 125355869642914)) (node (lf 1080987069697327304) (lf 8486529211176512684116) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 974947) (lf 8560289139485441769508) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 900803493190074392) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564847) (lf 1008923970718318644) (lf 1564847) (lf 1564847)) (node (lf 6510157849) (lf 5460866824533992112136) (lf 6510157849) (lf 6510157849)) (lf 3260685)) (node (node (lf 117108257235091) (lf 10469408796) (lf 117108257235091) (lf 117108257235091)) (node (lf 483381) (lf 918836587021303866) (lf 483381) (lf 483381)) (node (lf 15772442787) (lf 8560181037701221892104) (lf 15772442787) (lf 15772442787)) (lf 3375437)) (node (node (lf 119857237680274) (lf 16107044904) (lf 119857237680274) (lf 119857237680274)) (node (lf 4899512329) (lf 15436071014) (lf 4899512329) (lf 4899512329)) (node (lf 108807751456828358694338600) (lf 7010483406417541988374) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3441023))) (node (node (node (lf 1089541) (lf 1008923973335646294) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1026915281496997932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 8486511197877514797142) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8560181054193896308774) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 125354526933016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 1053967664244621364) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 6051207670890045292552) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 84023517546404981246148614) (lf 117658213859356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 5682272791614206427148) (lf 61029942616103) (lf 61029942616103)) (lf 3211615)) (node (node (lf 86321998758028) (lf 1080980466318344232) (lf 86321998758028) (lf 86321998758028)) (node (lf 129207314784459) (lf 8412679177889687191624) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 999881586957123606) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 10470088732))) (node (node (node (lf 738671712145571973) (lf 1080987063388209163) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15772016813) (lf 14630469684) (lf 15772016813) (lf 15772016813)) (node (lf 5839052823) (lf 8412724223781565628506) (lf 5839052823) (lf 5839052823)) (node (lf 206716307161192) (lf 891817192172601406) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 8265096191712208519192) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 8560009900915381501960) (lf 69825364451359) (lf 69825364451359)) (lf 3326247)) (node (node (lf 18143619768329) (lf 8265105201110486532124) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 828753600296828940) (lf 131407143526567) (lf 131407143526567)) (lf 3309929)) (node (node (lf 10625756950164884619280) (lf 1053968763756265512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1695823) (lf 8855473093253559795784) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 7305658338692754096160) (lf 62129856897103) (lf 62129856897103)) (lf 11543085063))) (node (node (node (lf 110511187370117) (lf 954846689523728408) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686285) (lf 109959619084340) (lf 11879686285) (lf 11879686285)) (node (lf 5839167561) (lf 1080987064327864416) (lf 5839167561) (lf 5839167561)) (node (lf 3195139) (lf 1071978769453793374) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 8486511163792654336024) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1008906380545622070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 7010555456314998652936) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 101715631349897) (lf 12214255656) (lf 101715631349897) (lf 101715631349897)) (node (lf 118211393151171) (lf 136354072559706) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 8781559983183671934988) (lf 62129454243913) (lf 62129454243913)) (lf 3506545)) (node (node (lf 1368227) (lf 100067101294636) (lf 1368227) (lf 1368227)) (node (lf 16040845519) (lf 1035940072937799756) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317645164718) (lf 8560181050895361425440) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12482723851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8855337969871575646252) (lf 1368103) (lf 1368103)) (node (lf 1080987069697294480) (lf 1026937271729553492) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811059) (lf 7305703377987562766374) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 1008889885857579032) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 1026940568519524404) (lf 16040583343) (lf 16040583343)) (node (lf 12691900401952093700120) (lf 7010393326728413020168) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3260687)) (node (node (lf 117108257235077) (lf 1026906483658752028) (lf 117108257235077) (lf 117108257235077)) (node (lf 434205) (lf 8634085135074296856634) (lf 434205) (lf 434205)) (node (lf 1603338648727339076) (lf 5903624713299868942348) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424597)) (node (node (lf 18143888236557) (lf 1008916274136809512) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490512009) (lf 136355548954736) (lf 13490512009) (lf 13490512009)) (node (lf 128108608659657) (lf 828753600967917590) (lf 128108608659657) (lf 128108608659657)) (lf 702645113813434392))) (node (node (node (lf 4630585349) (lf 117656804900950) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 12214255668) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 1008923972731666518) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 855785096081817648) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 136349643374616) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1053968763756265524) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 8191029983444245594120) (lf 122060489244826) (lf 122060489244826)) (lf 3195163)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624729795) (lf 125358016593996) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 7010456379322219577356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490145)) (node (node (lf 4228128799) (lf 1026938369496236072) (lf 4228128799) (lf 4228128799)) (node (lf 981897982156300482) (lf 963880279876485192) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 199018987479114) (lf 7010483408616565243930) (lf 199018987479114) (lf 199018987479114)) (lf 1008892087498440732))) (node (node (node (lf 319495) (lf 136348502573176) (lf 319495) (lf 319495)) (node (lf 15772016803) (lf 15704342580) (lf 15772016803) (lf 15772016803)) (node (lf 118211661586583) (lf 1080983765792981082) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708339384) (lf 108863999754308) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 11879456905) (lf 9150539907251877609496) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195735) (lf 738665110243147784) (lf 123710025195735) (lf 123710025195735)) (lf 3211569)) (node (node (lf 2214797333) (lf 900814488306286632) (lf 2214797333) (lf 2214797333)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 8560081960708442816524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441003)) (node (node (lf 123705863905425) (lf 1080992560946429992) (lf 123705863905425) (lf 123705863905425)) (node (lf 6375989319) (lf 1053952272424058952) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 8560081971703559094304) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1105972))) (node (node (node (lf 900799099506311300) (lf 1116976278524985368) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1117004865827602484) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 1035953267077333092) (lf 8120967255) (lf 8120967255)) (node (lf 3318163) (lf 8191246185913173721150) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 8486529178191163850776) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 112162668904506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 101164197117960) (lf 1859683) (lf 1859683)) (lf 3260741)) (node (node (lf 828750302635278472) (lf 12482723880) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486430125394151096454) (lf 128657893703776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 7305631310497920057364) (lf 57731273269289) (lf 57731273269289)) (lf 3252619)) (node (node (lf 1859747) (lf 8486340038001930223660) (lf 1859747) (lf 1859747)) (node (lf 15101190345) (lf 8265105231896812109908) (lf 15101190345) (lf 15101190345)) (node (lf 202317723713640) (lf 7305658340891777351716) (lf 202317723713640) (lf 202317723713640)) (lf 13690830859))))) (node (node (node (node (node (lf 90117) (lf 15033491552) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 16175079629) (lf 963886876946251860) (lf 16175079629) (lf 16175079629)) (node (lf 16175194345) (lf 8191147092427720228900) (lf 16175194345) (lf 16175194345))) (node (node (lf 614411) (lf 7895981166252251250712) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026937269984591924) (lf 7449468967) (lf 7449468967)) (node (lf 6510256201) (lf 1053968765098475622) (lf 6510256201) (lf 6510256201)) (node (lf 3227913) (lf 1071984262045827140) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 10469310492) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475160) (lf 125356808634426) (lf 136351858475160) (lf 136351858475160)) (node (lf 15772459235) (lf 855758700554993672) (lf 15772459235) (lf 15772459235)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 14227767336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528773) (lf 128658162139236) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 891794094777991188) (lf 66527500738601) (lf 66527500738601)) (lf 3473785))) (node (node (node (lf 1204359) (lf 112158642372619) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8265105209906579554348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 9150666041026793046100) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 918828892453732493) (lf 102264782405656) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11215841098488869093392) (lf 1026943867054456884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232909840411) (lf 5903624711100845686792) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 954846693886673028) (lf 102265050841116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732412989545260630046) (lf 123158724870216) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15571132642) (lf 7010429357724455305228) (lf 15571132642) (lf 15571132642)) (lf 3342681)) (node (node (lf 88521223397525) (lf 1053954470104891432) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 891813891356016662) (lf 136904835899593) (lf 136904835899593)) (lf 900803497418096664))) (node (node (node (lf 4630683653) (lf 1080983764853276683) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 1026922976333217844) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295908500) (lf 9150621006130030886998) (lf 14295908500) (lf 14295908500)) (node (lf 16712130791) (lf 1044936280431722544) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 8486403077401597247512) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1117021358502264884) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 8559982879317617229832) (lf 53332690034775) (lf 53332690034775)) (lf 3244321)) (node (node (lf 7896026202252887867526) (lf 8855337961075482624028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1017928978064261315) (lf 13691240524) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805726957799) (lf 828750301761896460) (lf 135805726957799) (lf 135805726957799)) (lf 3457381)) (node (node (lf 4228112407) (lf 1035951066443415592) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 8634085142770878251080) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 891813891624452122) (lf 16040943819) (lf 16040943819)) (lf 117656804573224))) (node (node (node (lf 1630343) (lf 8264843990133075312664) (lf 1630343) (lf 1630343)) (node (lf 128655344124076) (lf 954873077803057204) (lf 128655344124076) (lf 128655344124076)) (node (lf 1108007568553951430) (lf 1026943868799320160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884026638398) (lf 909835988728627270) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1204243) (lf 8486466127796380549144) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373654) (lf 6494001586253917896712) (lf 123160269373654) (lf 123160269373654)) (lf 3506485)) (node (node (lf 101715094462613) (lf 426024) (lf 101715094462613) (lf 101715094462613)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1044936278015803404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935)) (node (node (lf 123156108083344) (lf 11543150636) (lf 123156108083344) (lf 123156108083344)) (node (lf 1827023) (lf 8412679180088710447180) (lf 1827023) (lf 1827023)) (node (lf 132507192058031) (lf 1044936279357980704) (lf 132507192058031) (lf 132507192058031)) (lf 119855827861556)))) (node (node (node (node (lf 155655) (lf 15704342539) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 128654404042796) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101141137) (lf 8855446078252865290324) (lf 15101141137) (lf 15101141137)) (node (lf 16175145137) (lf 1071957877390688292) (lf 16175145137) (lf 16175145137))) (node (node (lf 81000834017446539126980612) (lf 9150359763266782461976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1117009263874179124) (lf 12819243183) (lf 12819243183)) (node (lf 5704851481) (lf 9150666053121420951658) (lf 5704851481) (lf 5704851481)) (node (lf 3178765) (lf 8781695123058330501190) (lf 3178765) (lf 3178765))) (node (node (lf 83418980732527781374738436) (lf 8264916049926136627228) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819325083) (lf 136351925076026) (lf 12819325083) (lf 12819325083)) (node (lf 15504007363) (lf 999873890375729160) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 120409073885339) (lf 15301640232) (lf 120409073885339) (lf 120409073885339)) (node (lf 4899528713) (lf 128658296356966) (lf 4899528713) (lf 4899528713)) (node (lf 62129453998121) (lf 7010456384819777716246) (lf 62129453998121) (lf 62129453998121)) (lf 3359103))) (node (node (node (lf 1597587) (lf 116557293273172) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8412724198492798189612) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 8855419057754612645974) (lf 14295916691) (lf 14295916691)) (node (lf 135255098540210) (lf 8560145025396877279270) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253963) (lf 117657945423896) (lf 253963) (lf 253963)) (node (lf 132503030833297) (lf 1117015860944044084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 8191020976244990836744) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819316910) (lf 131954818023496) (lf 12819316910) (lf 12819316910)) (node (lf 15571132580) (lf 8191020978444014092300) (lf 15571132580) (lf 15571132580)) (lf 3473755)) (node (node (lf 720662262378037388) (lf 1026937269984591912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509478091) (lf 954873080621727816) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461640) (lf 7305766419586253045782) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 1116976279532273688))) (node (node (node (lf 10000375941) (lf 1026943869403299936) (lf 10000375941) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 13690830900) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8191246178216592326704) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 900803496814116888) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 136347898544180) (lf 3557187605) (lf 3557187605)) (node (lf 69825498701855) (lf 828750301493461000) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 18143619768341) (lf 8855392004271011168284) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 125358553464916) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 6125057699778824273932) (lf 135805324288167) (lf 135805324288167)) (lf 3408231)) (node (node (lf 53328528777241) (lf 1080989262411497512) (lf 53328528777241) (lf 53328528777241)) (node (lf 182524098150412) (lf 8855464086054305038408) (lf 182524098150412) (lf 182524098150412)) (node (lf 62129856929895) (lf 8560027928508030550048) (lf 62129856929895) (lf 62129856929895)) (lf 136348502523944))) (node (node (node (lf 79791760605864921497911300) (lf 83566373699608) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 1053952271081603124) (lf 3288703013) (lf 3288703013)) (node (lf 1108007568553853078) (lf 8855491120846208843872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16644964576) (lf 999910180299456586) (lf 16644964576) (lf 16644964576))) (node (node (lf 10134659219) (lf 8265123213309972791320) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8265105215404137693238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 8560036922513145774088) (lf 1843297) (lf 1843297)) (lf 3244351)) (node (node (lf 88520954912905) (lf 131948911951912) (lf 88520954912905) (lf 88520954912905)) (node (lf 118211393167559) (lf 126458467762266) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 8191246158425383026700) (lf 57731273498697) (lf 57731273498697)) (lf 3441009)) (node (node (lf 1351843) (lf 1035922479140732972) (lf 1351843) (lf 1351843)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796782) (lf 891800691847757856) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 136348502523956)))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1008919579920498832) (lf 8634103163766457532500) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974931) (lf 8781695104366632828964) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 954846689523826712) (lf 112711552868493) (lf 112711552868493)) (node (lf 1958063) (lf 1117010363385823284) (lf 1958063) (lf 1958063)) (node (lf 8120967193) (lf 6051162634893771505672) (lf 8120967193) (lf 8120967193)) (lf 3162383)) (node (node (lf 117108525670547) (lf 954848888547082268) (lf 117108525670547) (lf 117108525670547)) (node (lf 483373) (lf 8634031091878768312378) (lf 483373) (lf 483373)) (node (lf 8634112179769926238370) (lf 8781695088973470040072) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457357)) (node (node (lf 119859250946194) (lf 16643981352) (lf 119859250946194) (lf 119859250946194)) (node (lf 57729259970569) (lf 131957099724906) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 7305631311597431685142) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473791))) (node (node (node (lf 872488965) (lf 1008923970718318603) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8634112148975479734316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 8634085150467459645526) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 8560289140584953397286) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (node (lf 131953275027600) (lf 1080989262411497524) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 828744803935240200) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 84023517546408279848181766) (lf 119857237147676) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7010438364923710062604) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 87971467526284) (lf 1117009263874179112) (lf 87971467526284) (lf 87971467526284)) (node (lf 120410416439491) (lf 8486466154184659615816) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227)) (lf 10469212171))) (node (node (node (lf 1105927) (lf 1117015861950873696) (lf 1105927) (lf 1105927)) (node (lf 12550774947) (lf 15033172020) (lf 12550774947) (lf 12550774947)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 999903583229689918) (lf 16712130793) (lf 16712130793))) (node (node (lf 11879456909) (lf 8486457120597125791768) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 6125057697579801018376) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457321)) (node (node (lf 2214797335) (lf 9150611967044938924060) (lf 2214797335) (lf 2214797335)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 7453232280287582666764) (lf 135805726941383) (lf 135805726941383)) (lf 3342697)) (node (node (lf 88521223381137) (lf 1080990361923141672) (lf 88521223381137) (lf 88521223381137)) (node (lf 5302214727) (lf 9150620998433449492552) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 8560036935707285307424) (lf 69826438324327) (lf 69826438324327)) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 1008889885857480728) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185293) (lf 954875276826345524) (lf 11611185293) (lf 11611185293)) (node (lf 8120885333) (lf 1117015861346893920) (lf 8120885333) (lf 8120885333)) (node (lf 3252619) (lf 1071984267011932264) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 8855446045267516456984) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1035927978309894198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321377) (lf 7305703361494888349704) (lf 15101321377) (lf 15101321377)) (lf 3178821)) (node (node (lf 720660063086346376) (lf 954863182198259752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023044291) (lf 14630764634) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 8781650055176219508748) (lf 62129454243881) (lf 62129454243881)) (lf 3359091)) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 13893214409) (lf 9150666036628746534988) (lf 13893214409) (lf 13893214409)) (node (lf 1076488969238724782) (lf 8781695102167609573408) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 963872583899070522)))) (node (node (node (node (lf 1106053) (lf 963880280480464968) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 7896161321232462676012) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069563076752) (lf 9150621005030519259220) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1026904284635496472) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1053962166686400564) (lf 1450033) (lf 1450033)) (node (lf 12691900407449786056728) (lf 7305541231908302716936) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3293455)) (node (node (lf 117108525670533) (lf 1035913683047710748) (lf 117108525670533) (lf 117108525670533)) (node (lf 368669) (lf 8855446063959214129210) (lf 368669) (lf 368669)) (node (lf 1603338648727339044) (lf 6051198665889813790732) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490133)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595147913) (lf 16107159664) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7305658333195195957270) (lf 132506789404873) (lf 132506789404873)) (lf 83571943735320))) (node (node (node (lf 1409392645) (lf 117656200593419) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 963870381587218484) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933445) (lf 8486529212276024311894) (lf 5704933445) (lf 5704933445)) (node (lf 8523800631) (lf 101166881472560) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 10201579544) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1080990361923141684) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 6125012661583527231496) (lf 122060489179290) (lf 122060489179290)) (lf 3244315)) (node (node (lf 118209782161559) (lf 128653330300956) (lf 118209782161559) (lf 118209782161559)) (node (lf 14161600707) (lf 126457528238156) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 7305604284502109274124) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3514795)) (node (node (lf 6375612447) (lf 1035945568885194792) (lf 6375612447) (lf 6375612447)) (node (lf 1053955576194228418) (lf 8265123239698251857992) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 199018786078794) (lf 7305631313796454940698) (lf 199018786078794) (lf 199018786078794)) (lf 1116978478555529244))) (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (node (lf 15772115119) (lf 16107044916) (lf 15772115119) (lf 15772115119)) (node (lf 135804653068487) (lf 1117012562812010586) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826438225983) (lf 111063023042628) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187977) (lf 954846692342661144) (lf 1187977) (lf 1187977)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195727) (lf 7305649318299359805448) (lf 123710025195727) (lf 123710025195727)) (lf 3244337)) (node (node (lf 1677893641) (lf 963864884028997672) (lf 1677893641) (lf 1677893641)) (node (lf 98530627489893313900199942) (lf 125358687682646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 855785093665898508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387)) (node (node (lf 88521156264080) (lf 128651317035048) (lf 88521156264080) (lf 88521156264080)) (node (lf 7449731143) (lf 9150666034429723279432) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 101165807730720) (lf 132507192090855) (lf 132507192090855)) (lf 425995))) (node (node (node (lf 900803497552822404) (lf 774702702281457688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719399) (lf 112158642372660) (lf 3288719399) (lf 3288719399)) (node (lf 6510272537) (lf 9150666049822886068324) (lf 6510272537) (lf 6510272537)) (node (lf 3350935) (lf 8560289153779092930622) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 8855464059666025971736) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 116560715481146) (lf 136901614297241) (lf 136901614297241)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (lf 3293509)) (node (node (lf 828750302635262088) (lf 963872580610506792) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8486466154191170060422) (lf 131956428636256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 828753600833699860) (lf 66528037642341) (lf 66528037642341)) (lf 3375481)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 16174932169) (lf 8412679184486756958292) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662138928) (lf 8560036937906308562980) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 15033171979) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101173905) (lf 8265123246295321624660) (lf 15101173905) (lf 15101173905)) (node (lf 1974511) (lf 8560081973902582349860) (lf 1974511) (lf 1974511))) (node (node (lf 1155085) (lf 8043555118842196099096) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1035944469373550644) (lf 7449600047) (lf 7449600047)) (node (lf 8120967253) (lf 9150666050922397696102) (lf 8120967253) (lf 8120967253)) (node (lf 3260681) (lf 8560199086184591867974) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 954848888546983964) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513944) (lf 126456320278586) (lf 16644513944) (lf 16644513944)) (node (lf 15369789635) (lf 7305766411889671651336) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 14362001448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259987013) (lf 131956697071716) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 8191264177221939052564) (lf 57731139051561) (lf 57731139051561)) (lf 3187075))) (node (node (node (lf 1335431) (lf 963886877550231636) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 8855401020266358947884) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430150867) (lf 1117009264277127252) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 109961363914776) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 1035951066443415604) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275530) (lf 6124985639985762959368) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277077)) (node (node (lf 954848892909928580) (lf 7822257242551085383708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911309487) (lf 125357748158536) (lf 105015911309487) (lf 105015911309487)) (node (lf 127558718603428) (lf 666609715228344332) (lf 127558718603428) (lf 127558718603428)) (lf 3359067)) (node (node (lf 88521223397517) (lf 1117004865827602472) (lf 88521223397517) (lf 88521223397517)) (node (lf 99739700883462732043010058) (lf 8412670170690432434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 999900282413105174) (lf 136905372803273) (lf 136905372803273)) (lf 954846692946640920))) (node (node (node (lf 9463472261) (lf 1117012563415990362) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 1035930175722176564) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295908500) (lf 1035945570495938646) (lf 14295908500) (lf 14295908500)) (node (lf 16712130775) (lf 1071957878195994672) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 8633977029991542095896) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 128651317035060) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701915) (lf 6051252706886319079432) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 963870386017198214) (lf 8043735265026314502172) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 46734143692867) (lf 117661971955796) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777095) (lf 7010483400919983849484) (lf 131407277777095) (lf 131407277777095)) (lf 3506533)) (node (node (lf 6375596055) (lf 1117015860944044072) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 9150593976835685220424) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772442827) (lf 999900282681540634) (lf 15772442827) (lf 15772442827)) (lf 123154362794024))) (node (node (node (lf 1122313) (lf 8633778871607937433624) (lf 1122313) (lf 1122313)) (node (lf 128655344107682) (lf 963880277192015924) (lf 128655344107682) (lf 128655344107682)) (node (lf 999917328870719638) (lf 8855473106447699329120) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2040049) (lf 999907981276201030) (lf 2040049) (lf 2040049))) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 12214845494) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269373646) (lf 828753600028393480) (lf 123160269373646) (lf 123160269373646)) (lf 3522869)) (node (node (lf 88520954929289) (lf 116553870114856) (lf 88520954929289) (lf 88520954929289)) (node (lf 113812943986883) (lf 14362329174) (lf 113812943986883) (lf 113812943986883)) (node (lf 1908841) (lf 7453340366678639755276) (lf 1908841) (lf 1908841)) (lf 3342703)) (node (node (lf 1335331) (lf 954857684640104492) (lf 1335331) (lf 1335331)) (node (lf 1958095) (lf 9150548943038434689100) (lf 1958095) (lf 1958095)) (node (lf 131407411994831) (lf 1071957877122252832) (lf 131407411994831) (lf 131407411994831)) (lf 123154362794036)))) (node (node (node (node (lf 155659) (lf 16107233392) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 131952938975276) (lf 125905692565637) (lf 125905692565637)) (node (lf 16174882961) (lf 9150593983432754987092) (lf 16174882961) (lf 16174882961)) (node (lf 16175145137) (lf 8560145024297365651492) (lf 16175145137) (lf 16175145137))) (node (node (lf 86321394720901) (lf 774702707247513624) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040468655) (lf 116556688949300) (lf 16040468655) (lf 16040468655)) (node (lf 8120868889) (lf 1117021358905032810) (lf 8120868889) (lf 8120868889)) (node (lf 3195149) (lf 8781650089261079969866) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840614172431630340) (lf 8412490002516081475612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824091) (lf 12483280954) (lf 12550824091) (lf 12550824091)) (node (lf 15504007331) (lf 1044909887320522760) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 120409073868947) (lf 15435874344) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259986953) (lf 131956831289446) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 6051252714582900473878) (lf 66527500509225) (lf 66527500509225)) (lf 3383707))) (node (node (node (lf 1597603) (lf 116556688949259) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 9150566962934502342742) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 891803990382641190) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 119856968712216) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 123153758814260) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287405265141786) (lf 8559955857719852957704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 112160655638556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819284142) (lf 136352864600136) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 87971467575444) (lf 1035944469373550632) (lf 87971467575444) (lf 87971467575444)) (node (lf 120410282221763) (lf 8043744296414825070664) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 8191210135125922136086) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 83571944439832))) (node (node (node (lf 11074117765) (lf 1035951068658057312) (lf 11074117765) (lf 11074117765)) (node (lf 11745468579) (lf 14227767348) (lf 11745468579) (lf 11745468579)) (node (lf 6376054855) (lf 1080981566769725526) (lf 6376054855) (lf 6376054855)) (node (lf 16577650871) (lf 8560181059691454447664) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288604689) (lf 7896161310237346398232) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 102266795671606) (lf 3557072917) (lf 3557072917)) (node (lf 69825364451415) (lf 7010483398720960593928) (lf 69825364451415) (lf 69825364451415)) (lf 3260711)) (node (node (lf 13745439023113) (lf 9150539909450900865052) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 8560027917512914272268) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 10625473221738958618640) (lf 1117018059967332392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13758980237) (lf 9150611991234194735176) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574827) (lf 6494001599448057430048) (lf 69826572574827) (lf 69826572574827)) (lf 9060728872))) (node (node (node (lf 79791760605869319544422404) (lf 10200875032) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 1080973869248479284) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 9150639026026098540640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1044946176573243466) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 8412697165899917639704) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 9150548930943806783542) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 8781397851398063046664) (lf 6510338081) (lf 6510338081)) (lf 3309887)) (node (node (lf 101715631349909) (lf 136347495333928) (lf 101715631349909) (lf 101715631349909)) (node (lf 127007486189767) (lf 128657491050586) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 8560181039900245147660) (lf 57731273498665) (lf 57731273498665)) (lf 3457393)) (node (node (lf 12013838499) (lf 1053936877918650412) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 8855473095452583051340) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 1044923081460056096) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060728884)))) (node (node (node (node (lf 548883) (lf 1106046) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 7896107278036934131756) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080977173958426768) (lf 8855464092651374805076) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974899) (lf 828759099599880230) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 963853888912785432) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 117656200593460) (lf 12819226791) (lf 12819226791)) (node (lf 8120770585) (lf 6124949611188743929864) (lf 8120770585) (lf 8120770585)) (lf 3211535)) (node (node (lf 86321931657349) (lf 963856087936040988) (lf 86321931657349) (lf 86321931657349)) (node (lf 483357) (lf 8634040099078023069754) (lf 483357) (lf 483357)) (node (lf 1876069) (lf 5534689831825006821388) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 1286173) (lf 1032232) (lf 1286173) (lf 1286173)) (node (lf 7047028745) (lf 136355146301546) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404901) (lf 8191075027137100775446) (lf 132506789404901) (lf 132506789404901)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 1053959967663112203) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 8855473077860397006892) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 8855446079352376918102) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8781650069469870669862) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (node (lf 131953275011216) (lf 1117018059967332404) (lf 131953275011216) (lf 131953275011216)) (node (lf 120410684874907) (lf 675614715459846152) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 119860458373196) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7453160222693544607756) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 2214846491) (lf 116556688949288) (lf 2214846491) (lf 2214846491)) (node (lf 129207314800843) (lf 8855401035659521736776) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 8560181045397803286550) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954848891969896476))) (node (node (node (lf 73735) (lf 123154363039840) (lf 73735) (lf 73735)) (node (lf 15772000419) (lf 15301640244) (lf 15772000419) (lf 15772000419)) (node (lf 52232641372183) (lf 9150593986731289870426) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 1044939579503476798) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187981) (lf 8634031073187070640152) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578662) (lf 117659958689846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424395685918) (lf 6493992579054663139336) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522857)) (node (node (lf 1677910025) (lf 8855473069064303984668) (lf 1677910025) (lf 1677910025)) (node (lf 97926681115943859833552900) (lf 14228111444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805726941351) (lf 8191102043237306908684) (lf 135805726941351) (lf 135805726941351)) (lf 3359083)) (node (node (lf 123705863938201) (lf 1117019159478976552) (lf 123705863938201) (lf 123705863938201)) (node (lf 6375989323) (lf 1035937873914544200) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 828759099197227040) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11543085067))) (node (node (node (lf 684626317392527492) (lf 1026904284635398168) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390243469) (lf 963882476215304244) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167513) (lf 8855473108646722584676) (lf 5839167513) (lf 5839167513)) (node (lf 3260675) (lf 891817184522174526) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 9150593950447406153752) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1116992771602710582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321377) (lf 8560081958509419560968) (lf 15101321377) (lf 15101321377)) (lf 3195205)) (node (node (lf 828750302635278484) (lf 1008906378532012072) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127008023109831) (lf 125359358771296) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 828744804740546580) (lf 66527500755017) (lf 66527500755017)) (lf 3391859)) (node (node (lf 15235080355) (lf 7822257251347178405932) (lf 15235080355) (lf 15235080355)) (node (lf 15101190349) (lf 1117004866230616140) (lf 15101190349) (lf 15101190349)) (node (lf 1974385) (lf 6494001601647080685604) (lf 1974385) (lf 1974385)) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 1008916276754251848) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8265096202707324796972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 1035944470984310868) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 855785095410728998) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 774704907479523460) (lf 1080947480969248792) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62125695688745) (lf 1080983764853276724) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449651839000) (lf 7453115184498247565320) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3326223)) (node (node (lf 702645114753925252) (lf 1053928081825628188) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564735) (lf 9150666026733141884986) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 6124985642184786214924) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178841)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012041) (lf 16644030584) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 8191102048734865047574) (lf 136904835915977) (lf 136904835915977)) (lf 83571943833624))) (node (node (node (lf 2483134469) (lf 1008926169741606923) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 12482723892) (lf 57727649128487) (lf 57727649128487)) (node (lf 5704818709) (lf 8634103164865969160278) (lf 5704818709) (lf 5704818709)) (node (lf 7986798679) (lf 891813893100847152) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 7822320290746845429784) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1117019159478976564) (lf 3959873587) (lf 3959873587)) (node (lf 120410617757850) (lf 6493947543058389352456) (lf 120410617757850) (lf 120410617757850)) (lf 3277083)) (node (node (lf 118209782145171) (lf 131951865233436) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 128656551526476) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 7453178237092054122508) (lf 131407277777123) (lf 131407277777123)) (lf 3375461)) (node (node (lf 2080595991) (lf 1117010363385823272) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398221003) (lf 8486484168583169130568) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545429098570) (lf 828753601236353050) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100064618266664))) (node (node (node (lf 1122439) (lf 7822122132363240767512) (lf 1122439) (lf 1122439)) (node (lf 15772115107) (lf 16643981364) (lf 15772115107) (lf 15772115107)) (node (lf 122609976533143) (lf 8486529217773582450784) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640414) (lf 122058139484228) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879587985) (lf 8043744270026546003992) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162959) (lf 8191093033839028895752) (lf 123710025162959) (lf 123710025162959)) (lf 3309873)) (node (node (lf 2214797321) (lf 1026915279751708712) (lf 2214797321) (lf 2214797321)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 891813890684928012) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506539)) (node (node (lf 1008894837687255184) (lf 1117024657037197352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7449862223) (lf 1117002667207360584) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 891813892027105312) (lf 132507192090831) (lf 132507192090831)) (lf 112159246352436))) (node (node (node (lf 900803498022609030) (lf 94568200896536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228259887) (lf 963886874261880884) (lf 4228259887) (lf 4228259887)) (node (lf 8120885321) (lf 1080989263351119972) (lf 8120885321) (lf 8120885321)) (node (lf 3482023) (lf 909835981346619460) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 1026904286380720152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630936) (lf 117660227125306) (lf 12416630936) (lf 12416630936)) (node (lf 7181475939) (lf 999900281473581064) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 1269787) (lf 1053944574500093992) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093574) (lf 136354475212896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 855785094202769428) (lf 62129454227529) (lf 62129454227529)) (lf 3408249)) (node (node (lf 29139809902627) (lf 112161729380396) (lf 29139809902627) (lf 29139809902627)) (node (lf 15101173961) (lf 8486466160781729382484) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792662138928) (lf 8781397866791225835556) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14227767307))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (node (lf 16174915729) (lf 8412724220483030745172) (lf 16174915729) (lf 16174915729)) (node (lf 16175194289) (lf 855785095276511268) (lf 16175194289) (lf 16175194289))) (node (node (lf 80999653353768227677749252) (lf 8264916047727113371672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450159) (lf 1053958868151468084) (lf 1450159) (lf 1450159)) (node (lf 6510256153) (lf 1080990362862747750) (lf 6510256153) (lf 6510256153)) (node (lf 3293449) (lf 8560289158177139441734) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8560145008904202862600) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 102814874558611) (lf 14630469672) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8781695095570539806740) (lf 66528037642313) (lf 66528037642313)) (lf 3219847))) (node (node (node (lf 1597575) (lf 1008922873824018516) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 8634058105779951190060) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 8412697199984778100822) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 1044936279760633894) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 112160387203096) (lf 385041) (lf 385041)) (node (lf 11216124826914795094032) (lf 1053965465221333044) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275482) (lf 828743704423596040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293461)) (node (node (lf 954848893111279748) (lf 7896044218846057807900) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015844192430) (lf 126457259802696) (lf 105015844192430) (lf 105015844192430)) (node (lf 127558718603428) (lf 7305577262904345001996) (lf 127558718603428) (lf 127558718603428)) (lf 3391835)) (node (node (lf 86322065875085) (lf 963886874261880872) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 8855392028460266979400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063176) (lf 1044936278686892054) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 963853892201398296))) (node (node (node (lf 10000343173) (lf 119855828156506) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 1053944574500094004) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295908500) (lf 9150639020528540401750) (lf 14295908500) (lf 14295908500)) (node (lf 16712130743) (lf 8560145030894435418160) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 8855337958876459368472) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1117024657037197364) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 6125039683181291503624) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 8412670146501176623132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412161093) (lf 119860995244116) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 7305631306099873546252) (lf 131407277777063) (lf 131407277777063)) (lf 3539301)) (node (node (lf 6375858207) (lf 123153758814248) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199620) (lf 1008916276150272072) (lf 182524098199620) (lf 182524098199620)) (node (lf 130857656139978) (lf 6125057710773940551712) (lf 130857656139978) (lf 130857656139978)) (lf 126452897726504))) (node (node (node (lf 79790579942186610048679940) (lf 8855139800492854706200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344124066) (lf 1008916274136809524) (lf 128655344124066) (lf 128655344124066)) (node (lf 1108007568553951382) (lf 9150621011627589025888) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040033) (lf 1044943977549987910) (lf 2040033) (lf 2040033))) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 918834387998048310) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269340878) (lf 7010510420318724866056) (lf 123160269340878) (lf 123160269340878)) (lf 3359031)) (node (node (lf 101715631349911) (lf 119852807651368) (lf 101715631349911) (lf 101715631349911)) (node (lf 118210990497987) (lf 123159932829786) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243941) (lf 891789696731480076) (lf 62129454243941) (lf 62129454243941)) (lf 3375473)) (node (node (lf 2617548835) (lf 1008900880973856812) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 963882478899740748) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 7305766425083811184672) (lf 131407411994799) (lf 131407411994799)) (lf 126452897726516)))) (node (node (node (node (lf 286731) (lf 16107044875) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 16175079569) (lf 1008922873220038740) (lf 16175079569) (lf 16175079569)) (node (lf 1974449) (lf 1044925280483311652) (lf 1974449) (lf 1974449))) (node (node (lf 95118293082253) (lf 10200973336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433767) (lf 981902372551442484) (lf 1433767) (lf 1433767)) (node (lf 8120967241) (lf 1117024657439916144) (lf 8120967241) (lf 8120967241)) (node (lf 3244301) (lf 8781695136252470034526) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657363) (lf 8486276978811053899804) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466155454618) (lf 8855337977568157040698) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772442819) (lf 8191246156226359771144) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 102265051635858) (lf 15704342568) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047028805) (lf 136354877866086) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 828750302432985110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408255))) (node (node (node (lf 873787397950718084) (lf 981902375571374166) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981061849222) (lf 8855464070661142249516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 8191246172719034187814) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (node (lf 131953275027628) (lf 1035953265466703924) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610245066955) (lf 8781316786604770230280) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 116558702215196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844192430) (lf 13422805064) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616135) (lf 8781316788803793485836) (lf 61029942616135) (lf 61029942616135)) (lf 3162463)) (node (node (lf 87971467575436) (lf 1053958868151468072) (lf 87971467575436) (lf 87971467575436)) (node (lf 129206375243971) (lf 8265105225299742343240) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664621465800) (lf 891795194289618966) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 85770967089180))) (node (node (node (lf 11074183301) (lf 1053965465221333003) (lf 11074183301) (lf 11074183301)) (node (lf 12550791341) (lf 14362001460) (lf 12550791341) (lf 12550791341)) (node (lf 6376054807) (lf 1117010363788755030) (lf 6376054807) (lf 6376054807)) (node (lf 2039929) (lf 104465953226814) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 8043735262827291246616) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 109963377180726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451407) (lf 7305631303900850290696) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 1677910037) (lf 954848891365916700) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 128657088397396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 6494001588452941152268) (lf 131407143526599) (lf 131407143526599)) (lf 3457383)) (node (node (lf 87046200935750735069642768) (lf 125352782102568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758972044) (lf 8634112164368642523208) (lf 13758972044) (lf 13758972044)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823)) (lf 8456044555))) (node (node (node (lf 79791760605869320014209030) (lf 900803493189976088) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879686309) (lf 1117002666804314164) (lf 11879686309) (lf 11879686309)) (node (lf 6510272597) (lf 9150666047623862812768) (lf 6510272597) (lf 6510272597)) (node (lf 3187075) (lf 1044957171689521246) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 981868290106933272) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 963870384271835190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818464) (lf 828759097586614280) (lf 193520556818464) (lf 193520556818464)) (lf 3350935)) (node (node (lf 101715094446217) (lf 8456142888) (lf 101715094446217) (lf 101715094446217)) (node (lf 127008023060679) (lf 131956025983066) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 8191264172823892541452) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 15235063971) (lf 94566456131628) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913600174) (lf 7453376406470775062560) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 8456142859)))) (node (node (node (node (lf 548899) (lf 1032203) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 8633977040986658373676) (lf 125355869642884) (lf 125355869642884)) (node (lf 1080987069697327248) (lf 9150611997831264501844) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 811091) (lf 7010555472807673069606) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 981868287690702872) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 1008926169741606964) (lf 16040452263) (lf 16040452263)) (node (lf 12691792315561036808216) (lf 6493884492663606050824) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3244303)) (node (node (lf 117108525703317) (lf 981870486713958428) (lf 117108525703317) (lf 117108525703317)) (node (lf 434221) (lf 8412724206189379584058) (lf 434221) (lf 434221)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 18143888236565) (lf 963880277192015912) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012103) (lf 15704506474) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 8191093041535610290198) (lf 136904835916005) (lf 136904835916005)) (lf 112159246352395))) (node (node (node (lf 2483101701) (lf 1117010364392734806) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8855491092258906521644) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 8781695105466144456742) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 131951596797976) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 125352782102580) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 7305586267904576503816) (lf 122060489244874) (lf 122060489244874)) (lf 3162395)) (node (node (lf 100615582834835) (lf 125354795368476) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 123158993305676) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 828747003226963980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408225)) (node (node (lf 2214846487) (lf 1008923970718318632) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 9150548940839411433544) (lf 129207314768067) (lf 129207314768067)) (node (lf 199018987479138) (lf 8560289131788860375062) (lf 199018987479138) (lf 199018987479138)) (lf 963856091224653852))) (node (node (node (lf 188423) (lf 123153758814219) (lf 188423) (lf 188423)) (node (lf 15772115117) (lf 15435874356) (lf 15772115117) (lf 15772115117)) (node (lf 122609976631495) (lf 1026940570264436826) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712016057) (lf 1071961177267748926) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805715081) (lf 8855392002071987912728) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 119858981978166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658223678075989245982) (lf 828752500516749320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178801)) (node (node (lf 18143619751945) (lf 11543085096) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8560036924712169029644) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 123705863938193) (lf 126452293746728) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731147) (lf 9150639012831959007304) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 7305703374689027883040) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1053936879865249836))) (node (node (node (lf 7379382255801213173892) (lf 1080947480969150488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768634421388) (lf 1008918473160097844) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510272585) (lf 9150621013826612281444) (lf 6510272585) (lf 6510272585)) (node (lf 3293443) (lf 1044939574134472766) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 1008889887871205400) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843361) (lf 855785093397463048) (lf 1843361) (lf 1843361)) (lf 3227973)) (node (node (lf 828746454143238280) (lf 1035927976698888232) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7896134315035445444742) (lf 126458870415456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 828750302298767380) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)) (node (node (lf 1466531) (lf 8412553061706957799468) (lf 1466531) (lf 1466531)) (node (lf 16174932173) (lf 8043744303011894837332) (lf 16174932173) (lf 16174932173)) (node (lf 62129856913457) (lf 828753601907441700) (lf 62129856913457) (lf 62129856913457)) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 981896874993221643) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9150539918246993887276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 9150639019429028773972) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 101166210383910) (lf 2023651) (lf 2023651))) (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695672361) (lf 1117012562409111604) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 7822122132367603810436) (lf 1080949679992504348) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 69823216705591) (lf 116561655005256) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727093284) (lf 6493920523659648335884) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227993)) (node (node (lf 2214830093) (lf 1080973869248479272) (lf 2214830093) (lf 2214830093)) (node (lf 127556839325832) (lf 9150503904843137646664) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803301) (lf 8191147084731138834454) (lf 136905372803301) (lf 136905372803301)) (lf 10201653272))) (node (node (node (lf 4630618117) (lf 1035947770123173978) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 954865381221548084) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 9150611998930776129622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 909828291610361904) (lf 7986798647) (lf 7986798647))) (node (node (lf 113261375783046) (lf 7896107267041817853976) (lf 113261375783046) (lf 113261375783046)) (node (lf 12550856883) (lf 126452293746740) (lf 12550856883) (lf 12550856883)) (node (lf 999919527894007962) (lf 7010456377123196321800) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 819738705199775878) (lf 136349911810076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 8191048000041778364428) (lf 128108608643271) (lf 128108608643271)) (lf 3391845)) (node (node (lf 4228112411) (lf 1035947767908483112) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173263995074) (lf 981894678385999944) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411962059) (lf 855785094605422618) (lf 131407411962059) (lf 131407411962059)) (lf 100059182333963))) (node (node (node (lf 1237127) (lf 7895909108658213191704) (lf 1237127) (lf 1237127)) (node (lf 102266259734690) (lf 1032244) (lf 102266259734690) (lf 102266259734690)) (node (lf 135804653068439) (lf 8855464099248444571744) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884563640382) (lf 127555697705028) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319057) (lf 8265105198911463276568) (lf 1319057) (lf 1319057)) (node (lf 105015777091735) (lf 128655075131446) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099727) (lf 8560027915313891016712) (lf 122610245099727) (lf 122610245099727)) (lf 3391797)) (node (node (lf 88520954929301) (lf 1080958476085461032) (lf 88520954929301) (lf 88520954929301)) (node (lf 98531217821732469624815622) (lf 128657222615126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 909828289194442764) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162479)) (node (node (lf 123156108116120) (lf 131949851967528) (lf 123156108116120) (lf 123156108116120)) (node (lf 1695947) (lf 8412670172889455689804) (lf 1695947) (lf 1695947)) (node (lf 132507192090799) (lf 909828290536620064) (lf 132507192090799) (lf 132507192090799)) (lf 116557292929076))) (node (node (node (lf 106507) (lf 7379472332187444281368) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 981901273039798324) (lf 7449485359) (lf 7449485359)) (node (lf 5839069209) (lf 1117018060370149476) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 1044943972181000260) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 119859250413626) (lf 16644513974) (lf 16644513974)) (node (lf 7181492323) (lf 1044936277747367944) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 50031738724379) (lf 13422362664) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489704943750) (lf 15033417824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 999900282278887444) (lf 62129454227497) (lf 62129454227497)) (lf 3424633)) (node (node (lf 55528088969251) (lf 116559775957036) (lf 55528088969251) (lf 55528088969251)) (node (lf 16174915785) (lf 8855401042256591503444) (lf 16174915785) (lf 16174915785)) (node (lf 202317723664432) (lf 828759099465662500) (lf 202317723664432) (lf 202317723664432)) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p32163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c0a1414180be050203cc05d00f10dee031837a86fb018c1be437780c60dda76cc3391db13afe0248ebe9e8b036c7a24e9780c23a5a7ecc2991ec504fe02f8167027d3dee7bd80669e57017c0af8f2a9faf05740e74fd58a1e00ba7e9c05f027d3f4621284409eaf032c7ab4fcf80be059409f4f6580be05947b24fcd816a17c2768c4f31da13f2e025811c86ff018c1bf4fc98d5e1baa7e3c4e509ce3f1621684bc9f87037c20a46ed8e6a1bb2387c6ef0e1d3bae0248eea80eb011c03a46b78f0a1ada7e0c07f018e09b401e80869f7f081c7564fbd80c20b8409f4fbb826e03f27dcc36f08d13ede14985f29f6b017402480788d3315c420d40b18d3202c27d9c0491d953ec61cd80789f5f03847d6c3e1017d3eae0708fa987c602fa7b2c13f003a3d9203ac16100e91a963b086a49f4f1bfc33f4fa58d721c024a4c94903a13cf679e80b09f4703847cf4fa18e021c363c3870c9f3f0a1c05f469380aa02c434987850cfe01ac00382169e7f0aac05f44d78cb6135a381c0b11e7e04ba34bc0b10d261a5c3c287790cfe1c0c034800906b5277e0698f9c93b3274c4ec85d313bd3e760308289017d3e6e16986ce9f3302dc1594f978a2a084a7cac03301153e3606583d31f193e4e05886970d0601aa34ec69d01613e4602a8151025d3e3e07581249f1b091c1c6867380aa19ca7a8c1511ea11e2634980b0842f085c10f47758f121dd430e4f8b8c1a0aca7c4c055046e00dc0334f878d061b6a7a3c151019208ec13d86ce9e53015401c839300d11b3e02a8f470e6a1b3c10e8013000e3ca27a3c0550d0e1acc7a34f3d9e7a08827c2c6af0d753e0e05e84188def1de437b4f8183d60852384c6ef0e113dfe02682731efb07ac10746958d2a02c27bdcf5d03993cd60f48f349ef30154061808700d23dde341868e9eeb108c26184a69ee7130c6314f1180c23c427b8c28b06553dbe1888b069ea3015406481b7039a04b44a4c6af0d8524a6188892891ab034c13a8f5090cb219408081051291219646a810710c91b4e3b786d29e230a247884f6d8c5e19427b5c78f0e4f1e24393477f8f021dfa34dc69b01611c5e3c487169ed318e426386609ecf15a4756478b8f1a1e2c78546a18d421e1c3404f6581ae059403a4f6387ca02fa7b0c3f109c91b1e06786c69ebf017c16f813e8d971de43654f5d8d861a0e3bc86829eaf016411d8f569eb705440e64f5980ae02c479f81349dbf011c76f4f57806a019a346c7870d193c5e78b82a49eab3a7439e4f538a363c7e30e8f1f0e793d46026809c9e7b3cf43654f39818e09b415246c7808a027233dc045008e06c233cc709016219ec34e466f8d8e1b3c33786790cfe1c1c79c4f4f8d2e02c2339c0b10d261a5c33786730cfe1c0c79ccf3900d53d363bc87029e971b3c39a87069e930cdc22a83629e8f019c002812c9e8b012476346d98d1a1e1c36c4f4387be02fa7a0cf3f01613cee79d80b08d5f1de43574f3f8d5e3cf63bc86969e771a6476d812c8dbb19e436e4f3980120d72355c7850d553cde0338f1581623c5433f4f35852a018416e822a8d7b1d8435e4f259e4a1b1a799c1bd02593cc614a82f49e5f1e143634f2d80ba01d235cc7870d711bfe3c286fe9e5703ac09f46b18d621d843664f29825a019c793c6ab1e4b1e1433f4f238d823c863c386a09e3f1e343b94f1d8cf21b3a78dc78f0eaf1e243ab42178d9e02c433c869a8423084400f82169e3303cc0c94f1781621b5c78ac7850d253c4e03082951e2307a4115407b80ba01ea3b6c061052a07a4116467d8cfa1db2787c021005a083a74fc62f1d3d07ce0f981f50c553c3609d82f49e1718bc3304f098efa1b7e3c486de9e0f037c0f04f05817a139a781c1ed005d3c0631d86608dcf1e343734eff884a3bf608b84428eef1ddc30e47198f021c62392c78d0e493bee392878d0ef50ab606e82ac9df30c3c1628260812302440eb81ae9def0a4412f4ef5851e098220dc65d0bf21e2c3c687668823104405b841a9de70c3c778c1eb1ddf0a441304eed88ba115c07e4eeb80ba036403a446b867211aa774c3e706720f025f7c0eb02392fb65f685670af62fba5f6cbf30ad22fb2000c007000209ec10f8ee7854a1b1c3c286d69dcb02dc2724ed79dae1962771c3ed08ba1382770c06306f219241bb4edf80ba035c0b580769dbb1c1476dc7610d6115261bc853f0a9218aa0f7c0bb005d07b60f681ef0c553b6603183e706ed3b5e32284e29dab0fc405f4ed38c3e18942334ed187c61382767c6430cb13b3626284ee83bb035c0b281dc9d97035c02e817100e91cbe3c2872e9d9302cc0f04ec780ba0e7403c4ec589e63b0e1f184189d8316c42d586430c553afe02e80d900f13af606e82b29d770a342f8446b87ce0ee2232c46b0c421192758c3e11d613ae62798eb787c6139275ac05d07c20e641bc4eb387c20e641bb4eb187321062757c1f104bd3ab6328851b1d571df439fc7890e7d3aa61d184aa9d4f155c74b4ea581e203ec0d64ea387f2102c05f4ea18c5e157c2b185650b923a7e328865f0ef63a763c6878a9d3703ec0c84c0b8c4a18842af8559052e08aa5ffcbff181611cc61a4bff88f212145ff4e99885210ac0174e9783e20a3c1194e958986108c2524e939d2611e423e8b229d272c842478b589d232d8c5be84771659) (ReplayFast.packedGroup 6 0x6f407481809fdb010c7f650ef852202fa876c43d092d1a861c8843d0d4201a2875c0e501d2345a350c6a1021543a607c81928e07015c38150e78a164396325862aa1c702dc05a85eea1c30f6c297835c8db31b6415250df817a02dc116801f00f143760798146a1830f9c8604f41836e3d0409950d986163bda86bc72d0f2a1cac3aa85cd0b6a184432e42b581a60282157c2b5016a0aba4b6c09b036525a686b896912da15fc55a49698b1215ec4b450d7958e25ac2c18ab2a1ab436486b831121a9435e86b90d9062219145278621088611bc52650db8b9e15cc2fd50d9a1ae436c3228afd0c42110c2378afaa1af191486b90d90632248c57e811715f611bc86dc6671601436651e90d786220c543228911149e045c526846f21ab199c52950d389f6146a868c5370e921cf2867c73f0a353d4e27d8f52824f10b425c4121824e007409050cd8b9a197a865d0a908814326148832ca18f109c22050c587e217c2861c0d5082d430619c8378a17f146485ec7410eb142ee06a80a0a1730d2c28c50b7884e111a85ac5a10a4542ce04d90b1831606c2857c5c90cb942b632682f2a13b427485150ab8eaa16ea854c6250a45429e2128442a14b130478550a38b9a16e2850c5030b8d427e1d884b6a13b1d4c388509b8c9a04ec2335099831612e2254c4c50951425e148832aa12b046c22350938a0e14140174f3f85523cfa848c1d7017d12b621184aca11f140c292508d8e261caa845c1eb04c14226041807f0791421e3bf8758a10b0f8c20780bea10713f42dd44ab884212aa840c29106160cba83fc0590e0e3d3478e8f4f001e087a83ec08307ae1cea83dc0d1017d41e600e820ea02707348098086a0ef013c10a502581be409283ac337071a41ce1ae8fa700d541c606f8fa8a0df015c22a87871dba04d2836c19d010d41ae13e8322a0d300e40658247072601aa833c5090b8d419613e869b0dda0c8a831c0c7078a00fc045506180720e1c1ae905f9f4e01a2724c38b072239226b4cd710a6a35a282ec28b1f15416e022809ea0b3137c82bc42d096d4156079818ea0a712c474d4feb816e02d47f585090bdd41460e182d30259413e21684d9096d413607681a3031d3f562888fd4a0970a3482350498a9e154c31550478c0e0aca822c33d067618aa792cf25043d410e39084d4a08313dc30782b3056a02f404d8416a07f0f841bc503d8eb61ca4252503b85a23f4a156c28b055940e616681089f1703847c5503787da0dfa81ac4f303c540ce03490319eee02227f4c0d91fd140be30782b2a05b05a47af801d1e5940ae28185229fd3011c7f4502982d23baa813c6690565409627981e0a047017c05f502185a20cb280fc28b1f554076199835aa037177405f501981d6051a7ecc05f1fb1405e0a0802b06ed40560e7808920271a34360501187e23faa807c2d10441403617682e70c55402e13d85310bee175276ac2991da94026351868ea00f14242af50058d6e060a7cac6830d461abc7ca80689d8f036c763500382de0bf2800c3e106ed3ffe0f682149ffb04bc76d86749e7b182479e4ffb87c2104a79ec0d11e793fe605a832c9fef12f42744ff5816a0caa7f9c67f1ead3b9e13d85310bee3b9c10f4ff1825e1b26355869e8b23087c36486d10cee1c243a8835306be11cc2c84fef88aa04d27f6c43d02153fae14c85f09fd305bc7964fe7825e3e140c1432785be0c9a7f2c2d1064d3f8e0248f2c9fc313dc0f04fdf87c20dfa7eec3ef017d3ef639284a49f631aac7994faf860e0c9a7cac10b08e204ba7c8c29906593e3606b8f7982d63d2e0238f2c9e930bdc0a04f4782a23cca79ec4f708310bde32682f085df0bbc31182f69d273d2c1ae421780b2085a748c0591e79152603185488f1b020c7c6466f80b619ba3c4c27d054d135e1ee84d68f0f0f547a4478580fe3de23c0c0dd03c11de67498e908eef018c7d8477380c63eba3b7c1b71f211d960db8f468ec701fc7ca4761809e083a035c05500d5019e02a806680db0154036406980aa01a2037c05500dd06060408180843b016410e408b80fe022a0c1c08103050616040818486bf016c1af435d80b60d72043c07f010d0d6e02d835a86c7016c1b1436180b60d82111c0590445087e02c821e84430164110413580ae04d2097c057025d04c602b81308267015c099412d80ae04b21d2c0830749022603f8088874f020c1d3407580be01d23afc1671f791d6e3c087768e9b1e043a646e98f021ba23a0c7810e811c7e3bc871e8d471de4351473b8f0a1e22336c7850cd91c2e3c2875e8de31e1438546e58de21b9236ac6f10da91ce639d87388e5b1cec396471b8e761c6a38ac73b0e291d563b7875a8e9f1dbc3a747138ede1c4a3a1c76f0e8518763c6861c8ea71e343aa47498f1a1d22377c6ef0ec91d4637787528e471bbc39146fd8dde1bf239ac7350ec51cce39a87508e431d8439946f58ec21c82362c7610d8919c63c386708cef1e1c37a461d8ee6187200cc677003119d633a80188ce319c400c466d8cda00627bdc0c900aa3dea799c0e900ae3cca7edc0cf008a3cb2759c0631d653ac606d8eb09d8b037c7624ea780c23a9a115c061045508ce0308232845f0184117422d80c208b2118c06104610de60318378828b017c0a2414780be051a03bc05d00ed01f602e807c8287)) (q (ReplayFast.packedGroup 6 0x328665087a299530e241c78d089943130487c806300be01746508cb7089e1ffa650c4c121f211343ff47cd817202cc81747b786321eda3e5c391072a39fa3d1c7a3194202e403187cb071613c472583951f163a1a3e5c38b00c601843e584f11c5d1f2e13d823b1952032c1ca81550f96070c7cd47cb8cce1f343c587ca9953018c02f84f11b651e2e3c58f6c99431e8c2788ca0994b34441c18d0c994708d48d24ca180c6017468783831a15213605c80b30565212e0c591a08f7341843de87b910a51e8e83087bd10a61e8c3dcc489104d1e8e83087bd10a61e8c24a87a9022e1ee418c87e48f47017403187a319520e446c147a387161e8c33387bc8f471e8c02e8061194a32ac8308381017602cc650914d10a6328c65685330b02106442690091095328e830805d19561e8c650914d0702328a8a6c05f00ba32be2798172994701740308ca500c6017c8a68caf0a6a213432485630c4a11a2650c4f10f52125442947a380ba32ac1c091c30f46017402f8ca109e6471465151c78c3a1dea8e2c15308a21e9a8e1c05d1956017c65090612386328c22884f31061470e02e805f039205ca8e0c7051e9a3b6c7a7800d025d41862759060a37b14042924cf58c4a187c2344ceb99ea33aa8ddc5b10b5e46c62808528a24341f433f507385023e6a830d0610f7a123c241849110521eac08b87eb0ac30c643dd455d8ac2187c2ae50618f7a123c24184771052429c41b4db7833a36da6ddd0611b76066c6a35061833a065c69d4d7980c6017c6c9814d1af140262ca864923613e26317865c9d1f0ec42e34e19866e0e926fcc1bd224132e6059814903c632e26dbc0892012042a6d8c017000e41ca6cfc03900d236761a88d978cee1a026cac4fb0a3132e602f805d1d1d20761999060903737e41208e188f8b3e1c15247bda37a1ef23e0c0bb00c6017c27391bb09c91e8e3d187c11062124440d47c188f611fc40e47a38f521e8c23b87a68f7b46fc3de87c10cca470a3e0cd950292017c0318db300c2367465c8d971b6e14cc11f87c50f8e11bc321855f0f8218942204d9780be018c6d9838b00c2367405d80b90166006c01285a30b4a3e2c10a8db1082e367c6cb803906660f0c065823b1f121f14340846f0cee0d3a6caccb900be01846ce80b90166078c6ca815d0f3608fc11d8db71f16367a3ded1bf08a232e40aa87bd238a1e6a3dec06100c646fc2288e2f1972470405c82fb238a1ef4169832d1cf1471603080631c5e02e411f823b1d0e3e2c7254cb980c6017c02e8cb908a2343a8dfc05f00c646fa8e0d1bd2381470e05d80b3083147060318e6500be369422891bf88ca1ffa8dec0bb00c6017c27384e50c8a46ee2168468a373054c6594e8f9d1e46e4653805f00ba052c65951b980be3a3c02e8cca9d1f3a3c0a881571ae93a3e6bb814d1b1d04d611186b1026938d630484189c673a3c7198e2f0a5e38d2747ce8f1d0e14c47444e8f8a6614d474751b79cca14d47384cf5846a33d28dac18b03593326663823d1991373605c80b3208d1ebe11f82471b991e763d7879ca36708ec11b8dfea363018c03091af8a02157a8d6c23b1c79453605d80b3229946ae79691a9803e08aa8d3c5c30b8a1562835c1b920d5469613d82168cdf19bc10f51a384ce468615f830ea33f0ccc1c1835aa33b079c8cdc283043d46662208122a32f01140678076a32b0084013802d23273a64222519187de0de28c7c54d225137666ec823b1ba5463605b80b50be5462e073819b030512c62588192a31307cc1155187894606128c2c1bd01d204d28c1c3410c5546060af8140a2ff12cc235517d838604d28bdc0cf00f145e60278528a2ef06bc0d980ed03251f7e1f585bf06820eea3dac7550e551e763cc87a5020e1e723d7c7df0f5e04143da47df820604043ef517580c202fa8b9c77d0e7e14628b8c42522df19343154fdf9fbe0e7a8b6c04700f545ae30c82cea2d30d2c8b3c4fd0a313c2632684668c2b15ec30a87430a36184430c86511e120b3a30ac6e10f060b3c30a8650a2cb13148b186170c2616d478d865ca2c7131486b915aa2c30ec41e7514f8a02453a8afc7150e8945763268462a17f173427e90bf0b69456e26284a4a2b3172c27f85b4a2af398468083871cd145566728e1f070e38828a9c7410ed5454607f82ce9e4b3c94035514f8b32148a8a6c6030831452e74e865ea2931d0c3704fb98c923ee28a3c4fd0a3545161d185b4a28715fc28d51418746129289fc3a30b7544f601980668a7b14f4315507587a641d289dc4c5094d44e601980691eee1d8a89bc75b0f2144d614781f1045944ce793812ca2630a24894512f83ee44aa896c2c5225707e4315512983d208b2893c0e1082d449602c81e70cd9448e1eb83370a6a0d8a890c0e90e05447e09383c0a23b020c1ea873aa237091c713511981a609c405051178616063a88ac6370cbd444e06e80bea2230fbc1be510f850e443a7cbc2691f2d443e13781eb04bd3f8e06b8fe28f171e2c3bd510d8af6147c755ceab0ca1442e1b3802ea1f3017c87c5109885a4262883c4fd0a3943f687e8302a10f421c2db51058bf6440e33e8782a0bf417c1ad510182aa345287fcf6b094d43f633381e2a1f7126c3918688a1f3018c23250f789460e9287ac04f024543ce05a81e2a1e31af434880888303) (ReplayFast.packedGroup 6 0x3ab28ebc4831491475614382b2a3a7466c6ec51d1839622c28e7ca4d0fb30c6449747b18f621f628e6c48308de2c828e5c48308de29928e4c1f1051e099a8e3c0ed02492ede241848508de2eda8e2c48308de22fa8e1c479119945ee1d483ad0132024c8bd51bf849e02fa8d5c311063224928bdd1ab22f524a618c8928a357466c8d2c24f017e1ec618c87b0a3370c641888922a3230c6449d5187852617ba8bdd17b031a37628bdc7d9005e094c6ec5173890a11bc54951658b06258a523c483090a29ba48eca47062a24726ecc911062a28f26b6c5671ad9209e2b488269a13031468447af8f5e37627ebc0c91fad45361f184e6a0df07148374ee7847a3b9a8a1c0dd03c536de0738db6811700f40455125851246aa3e5c38b0f9544862e69164a22707048c350d18516444a836c03b20d91e26066878889af071c26b478780b61e1a3c2c0330f093b5e3338ed6996f00ec65b50618ace434a3bbc0d90eed1d8e0618762a0bf01148bd4eaf851e3aba804d00920a2028282dc3bd077600b419f909904c9414600f8021205f098405e83baa04f14d43375013831612ea804c0b5016e098401683ba9fe70fc47f8c293017d3a5618b87d4906b020c41a8e9510813e563bf86509f0b07a41154f57857e0bc277ac20722853a2e8ae8f2a8ee31c543b84e878ada08148694e85851208c2740c029003a085234bc6970006004482f4e7f83d208ba73ec6270abd3936065866e9c9718a417a4e4986660d7a6d8c145203205ea2f6c3eb0526170c2f6466f9b6219ba71ac311111d38c602781249c5f0d348834def8c7a18cc31c8c8897ab15f46f74bcf979e2f542e58bd8979f173c2e68bce9c5b192c28085589c0303641594df19bde2f342c4899a9bdf162c2c389cc9bd7454c2fd44b181f612c26f3c6b10265375e022839d22f53746067905a9b93011c0758161023d36ee0f582129b6b14340174db38a8a464240dc1f11de90c9e1858291064d1e7640d823b0f3936be1f484b309c9366e28783af0b8d17ae06e902703c517a62f480bd0bd535e62e7865f0f221ba43a682d50c3214da6b6c4fb21a6173c8684d67851208b26a3cf85030920c623a847b09023032413c63109f645cc32848259062209c23c8824906312142398830996b471c32847998a6a466a029c0530f320e2c02f805d070632d2687c1a50321342601d8d0e9947079c6514ccf89660642660c1b7019a1c0a3dcc20f0a511ea616890808f4b00ec0ce87a3818a404a3ccc7a300a6114407f87990f4a13cc8df47a5870202ec05984190f4a20c42478665106d1e96031805f08ca429c26087b88f33053c22880ff00c6017c02e81730f4e119426084f10f521ef424787aa8f2f188431482f8868b33e42094157838a115409740538f4a018c3e58053070202ec05984f71c69014e3d2806300a6055c6eb83950c1637c20abc7a300c6017c0298d9301ca01846e880ff0f4a35e40118f570cfe1aac8288de702ae06541a291171b750d163d187a500a6018c0ab819501fe35e40308dd11eae1a1c36e827b0476032c059801b013a09a4151415780c6017c6c980e501fe35e40308dd11eae19fc3408f210d1a032c01a810b1bd60d1c1a280891a8e3dfc6e4912501061e5c1e68dee80a7014c0db805f00c606ec6d987a509e2017c0318381017602cc20c86091b6a0e4c6d740538f4a1e8c1c080bb01661e642098419199e014c1e18157019200d403186090c1e33041c9823f00ce1a043468cb71acd33060ab80351ada393465b8f771ead014e05d80b30702106420983cd02ae032401a806300a61824307860519820a0c6848393047e39f489080669a130a0c0ab80c900c6014c7428e4d20fa3fca667c0bb01660e0420c87a500c601847168609072638c2660ce8107263a2a3cec2371c011e663d287a319821b0c3ce868302ae032401a806300c2017c3cc8d9b01ca3e523ccc79d02ae017407f8381017602cc02f8f5702e61e646678cf98cd21052667c0b90166018c4b6840305623922660c4eb0f4a1e8c0ab80c9039e1e8c3cec19501fe017c02e817308921e723d2c7a319f21e9265bc19d018a022264dc64d05f11e963d2806300ba10f468447a580ba018c02f8cb7029e03fc0118e2f1c96326c6678cc1032206943d24ccf81fe39fc6678e8708922092743c06300be119427a8ec8999f0174031805f196e053c07f8ccf02e6065c3cc4e7f80ba018c02f8cb7029e03940de812f0d5a3c840ca810b008634223d2c1730f4a429c3d34e4b80ba018c02f8cb701ca392c66081bd1fe236da725c03b00ba018c02f8cb701ca018467480230322064c0ca810b0d3e1aac828830b1a0938be031805f216e209423284c109b21ef4413848f105136de01d819b0215360e35186ba9a1f067480a4cf99a1e33e2688c3c50111343e02e806300be32dc22784f11a1d343601d80c51b6d342e312844699f30174031805f196e113c23b847d0f7a214a656c06300c219242af4ca185a61d92045c26d0115213628085228c17182c426446d80c6017c312861f08d91f36314862308d91f0e3e18cfb072239623e1c38b070633e23d1cca10716328403180610f460e4471647a39942018c02f87a3072236ba3d1c7cd1942018c7248ca104761e8c26090f90f8532ae065823b04f61cec381867f000a019a3e1c44f0f85))) (q (q (ReplayFast.packedGroup 6 0x10844948ab50c5e121455184fd0b761d643ae875b0e5a0adc25584a502fa13341878a91091a0cb491b8898956b12145564929956a2b2c4948aaaa48f199454f8485152d48f691e8a8694db122453652459586487455c524381760f028f7c60907be47ba920c34107812b0e5618a86a47f1cb43ca865ca47b19943348ac290cb21948e952098c92118a65ac4ff0c6232d249ac4ff0c6e24d23a2c71b0e8924ce1f58293126507e60fc8267017a47be1e08a478682148a0fcc1f903d61492499c267005a0f02432c01b074221945238933239d464653f9209150d24ce90b923d063246444b5893323de24e4244914f125548f690b8a5914be29448f78a57229e12245245217a42e297291dc56f242247a68f48790a47310c401752378276119290fc6250c3e118a8f7c6370ba616f490f8755063a47ba90fc42109fe18dc2de87590eba1d6c39682b7243e12aa91ad2010e561d542de8483190a453c5ed523381e60642918c0df083148be2428a52a45b04a42324a4790ca024c00d83a1241a3a245239217063225ac7ca8936a42f0c6449f4a47a39e297c85185cd0eb21d543c98a5d0c5e197c18e8a5514a2291c27e842102fa485a744ce8914b548ae1f585eea41348245464f958af6428c3178f950eb148a654c9121156d489e54f9121159524a64949200a44b121452e486587be2192911c96b14bd488618e921f82fa0c3a90ec5970a02483a90dc597109948660be831d242f1d6c15b830e9583481456090a3242b1d5c610c7690bf12b0654e8c2115752556266895495732a9c5608ac5150e2a6c55c84c524023dac908c6370b9e1972904ca8922422a028e5c4fd1de9308690087b50b79250e83085fb046a14da432c01b0126094c1278ee907420f048c3802b00420cfc1a081250cce0f3443292110a4614a42d185970ca6195c7a2841908c6037c61090bf128625aa610c17b2412472c52648658cce0f040158021024a0d0419f91871dd2485429185290b46194c32b8f450832118c31580df061205ec52c886516f235fc610521587820084129824f2421484e3228462a423085413b8c4981c20aca610cc2108de3122907c6430ab148368c88a58a4170c644994e89863224f24aac3591d11250e18c8943224224ca4a1c94312aa455e2e9915692d70c644a0496792d644844b3520991322a4423a8a80a40f17342e98c6497ef13142638bf6a38b121c8e252058b9a174c55d409387ee024a901c479091e2e82900c42122b53bee5288a4d14a6297452f842122b618bc77d51ff805e0b1c8fec4310c5547ee2398a9095872a9c2428ac2a3f313143c540938c1e006c1e0834101261824291409384a6006c1e08021042a006c1e0802704ee093c04980bea3eb0c6449051e389fa3efe2c18fbea3c311e453e50b38042085277dcefb0ca1376639284aa948f294452a84ab125313f4855872a80370eb41d489290136291c00d91e3031242cc6ec809b1ede47e41d081fb23c207ac10691f4a3c30c445868b0912f2478458150b3875a0ea404d801b23c6062485991fb03d647d402784f712d947ee6ec809b23f33e8c13b51e3836206bc25c843523c609dc0f5804f23e9478e6ec80dd1f3d42ce523801b07520eb40c484b50136296485991e304ed42ce859866aa3c70e840fd81eb23ea083452f8a5b12c629548f0d0a309fa15fc8d250b39bb20a1c7cf826701ba036400f912f12da048c32a86470c8a36c66d881789bb3009405c82668037026c1d483ad049e062c12990b3221206bc25c80f123021884314830f1bb2006c0308cb90245376601790d1162f013c13b4a4787520eb46ec8b17148e477e52691db86222bea58bcdd9013606c40d784b901e219a458b8407163304540f14b17a3be47d2523c3ad0752376404d818923be099c8fa828704ee07ec10683ff080619945238b1906222c5c586897923b62c2a58bd1e3162d2c6618891e11631476e2c191da948f291c52951df804a07ac79f82769bb3026c127818b216644240d784b901e246043108629080e0c3c33490ef03c6018465cc32d02da0bd249ad1df0b7924a665c89288b7b13fc2e985bc925324d48cd89351bb12476494891ca3ef158c2ad859d06ed47d613380b9005d47ae2ce855a926b12e43148127061e47ac49a8667239e0c6449f8473126124d68fa831912760e8449a831d128224f44988f691e36428a8fac665239e47b618c893f090a24d28f5c4b90c520c3c18e8127074247b48f5866714b2297c52d90a30b9a1d543c9865f0c5e18e454951f38f263da28f8c75523df1e4c32f51ed824e19a48f5d1cf14a646fe2378a4e9b0308342944cb9997246fc8e94d7f9afa360432d8d7ea3d31dfc7b651bf87521ec420291bea3bf1d6c3ac51dd8b9e445265cccb922f7294c85fc31912693d0602b8f40997345ec8e983a9075a0c3418590bf23be477400d91c70166018402f805d0832182433281e10a46187c17c82ff02e632e43cf51df84a606348df802f01c2083413b51dd875210048ee50bfa17e473a8edc4fd23b1469685e851aa17f0e848ed91df234a42fa8f3c483090a2f328f2c62f2219478e241848516594786241848517ad42fe8c891e1063224f44a089370afa0d2c85f51e1863224aa8d2d1db075210048d251df8752101c8eec7b1237d476e1d487b1237e10048eb51d98c5e) (ReplayFast.packedGroup 6 0xc5c4fd5221862e282290ec2bf22e148161138562985f1334617511588fa30ba4b7c20512dd3c2e324862a8e53131439487910952244e9108f0a8037006c4898b4e9e37174c2de8f1b2229244e3328912929f0afc323862a922719a400d8913129e2d4c5a483ff2403123c58f4b1b9d56459a4a7cee907420ef41df80bd07d600b419f8341168e2d545a98b49098a31b45a68b1b0f7219244a74c6d8b7a3c6c8ed4907920e31b28f9c209040e255a8f6c33f08c531b66368910920f0c64483490d8632243277dc7350e0d1ee611585628037199433489131df6006c3dc83c107ee0efa8edc5d30c6e197277dc01b12263bea8e8c317141d464618b8a049df70e8477d8317140a12145075165862e280a77dca551df6459452e512594be40be18b8a108037244c00d83df07793d9e322862a98df03648924c478e661c1a4b0c20712c12b2e263865c92330c6c48c4a8389f618c47b34947857218fc30e4913959640bc4899183239d244e3348665074240bc637891315962d3c4a3910916922d4c4a7c4791689251e4a78909128e253410484fd0c5e311a489ca8712262a345418a810316442425c8a7d0c52420c1878755063a47ca8c1c18b097245a631286291de614a28b1c6271de5455e32582f4a17310b48ae502fa05e2b2c332905b941e0c5c52e502fa05e31bc565890722120c5c2398a00a0a30c5c503502f8cd248ba804c64906de118a7cac58122d1241e18b890697a318c45e84c47988e3ab265cc33f230531962398485185d1ee601680210f7107de63290512012206c82d818b221206bc05e83b303de12e40d88ef903ee1884091918119713dbe18b89fe921b0c5c4864e8b862e282a637cacb063231b618d89e298cb00a4015902e8f730d043dc4c478b062412619c04d013d2c363198b649597006c3328b0d1596473a586c01b161a19a456591ec8b2b14042ca8522961b19a45864c27840e434a5ebc3df07752f462b486509787081c4814b1d8c92156258dc2bf21cd2c662c18900961f0ce41f383ba9597062c25c8435067e094c1dd8669016e07bc04a81b1163206ba55ec0bd065929be5658abd22ae29ba586d22514a51fbe54c87ee95930cfc07d81ef07812b1e1ef84410852109c1e04ac59d161192561c3df08312b0632185628aeb16342ba89c8957f19242b14ab9822600ba4aac5d312a92ac626684a495373a64220496787be0f0249ac20712fd23168e8893683f324d40fc8bc30926231249acbd718da11dc6234933898e309a3fbc7f7149121963ac874122cd1fde1888af683f3123c23e8c328127014c3fb4027a37614aa00dc01b10ca026c01380931536064c0d881af156207540fc91db074246420fcc09b1536064c0d881af156207544b38f6f03f20aee327866a83f324cc77483a1157e07e454c85b908422ae42108ac1057624d45618c6f243a3192561c483246a48742d18bd095832c7458d85a309062c3a55fd24308422a6455a8ab9a2c62aea55ac31116112ac687a812304ee007c54ec28704cd2a6e014802b04ce02f41e04a6d81b601e24b3c3a112ce2a6c52c8a5115622a7452f90a30b7a29b2558c09b07421d74923872d017a0a1c2559177078209dc0be81d5005643d40d84a9b92ce199c52e4a6b805600840914967a45e24cc77483a112ce07e42b29245240a48742d18a6b1582294a535cac9157e29c44b785cb22b2492491549679266472477483a114d62a743ae872d14be259c9008a5294d72a6c5628ac3154e2ac455c92010c8615742ce87290ac61594535874109f242e2049c02723be009c3348093156a121455dc31116012ad6049866515670c445854a9986222c322dcc31115fd024e334922f0cca2972013c86500360e840498abb0b72009c54c8b5116aa428c3ac877f1eda15bc2c38b4d229e2c7a54ccb5116963e545aa40278b722aec127802715662a645634ab3804e0e8455a924721062acc8518b8895670e848418a9915652ad65b78b731f2a2da2559c48518bd16e655d83a10b722d445a98b4716aa199c8908b488b732aec12783a10b722ad45b89247173a428c5cc45b9957616e412783a12486491c55990a321062e12921cb6f16d22dcc27e90a30eb21d0477a8986a457162c2fc522985720b3a55dcb4f1576093c013848515322de2913c48516f147be20080be958f19ac55ac24f0136009c1ef83c1067e0d0455a8523061a194c3154027804e490a55dcb6d169e093c9158ee907422aec5bc866717292aee5cb84c524021cb43ca8b93172a48445c58643090611bc5948b5f0b3a484c3128558956716ec27e8b88925312145b345b9849e24a48f785b91566294452683a1248e16ec27f8ac714da428c55f914f091229c2536cabb229e29b2563cac721462b2a902cac7244e2aaa559d22b1dd20e843f4924515330f7c20280be8b7347bc9158ee90742487433391911572294492385b90b76481427f8abe9253093c1d0892914b248a454c8a9d0eae491c3b48a8315122a34545857b24792a762dd84fd156e428c5594a9995322a7c54e8f95154149263a98766a4530e84333919112ce491c2dd84fd154648a4559524781360e843ae872d095605f41ef83c1004e2ad24b3ca99153a2a8454b90a30eae1da491e857f12cd48f62e685f8956b06bc06f80be9253093c774923d149a19a433283a1248e)) (q (ReplayFast.packedGroup 6 0x109c187831d0fa612ec00d924d031612ec1d091cd1ede2a123e9c18b14ca07de0fb8645221210b426f84bd161e0eec234802b0042435c8cc815f217606ba0fbc18b225a18a42138eef061e007c01282910fa6062c0fb84baa25b062c84c8a878fda12f2532c18b14ca460c5438645221210b43e084bd075a0b14895925a950f29949248a87062e3dbc2378a00950f062c5329249150e0afc3238eef225a10b48df8a4c950f062c5329183150e1914884842d0f8212f493c83ad0589460e08a809703612a1e0c592ad0c5249e2542ca8d150e3c6c5424a658316460c2208a65058e458c20081e2a307109c8c152ad831612f484c83a909cd21ae102886aa5570c5c50652a7a54e27fa954d1530bfd4a9e24189faa54b13fc31f85cb2547086c29b52a182c6059c0d64a6594ca3bba8f7c3f323dd4a7e255929d8f6a16d27eec0631fb94a6e20090eea53307e482843c787460f1a828d05114a94a5e9128a48a2cb459452852959d16296221bceef005210da941c7250e794a06822837e886f00b421b912ea3af119c23483ed09c9458e0d681af0096048a5d5c297231107e60fc8baa97434a045d0847b11791f4e85d9071035d07e63e981f914a529be9418baf08ea23020fcc1f903161f4c53791630b46475a949c49117514a461d09158a51f037c0f1528d853e260a746c42f06ce0d0a0fcc1f90fa629620fcc1f90fa62942236c5fb24ee1da20fcc1f90fa6294a0fcc1f90fa64a345538a6f0b46458c291846d1d1a1f943de528d94de1f4c900928b8cca296a944c3e907794a1e217862aa20b173488252859e421c0293bc757107d07e63e981f924ed4a0e238848b11bd4a0623b8491119949de52991d71499460e0c592768fa7460c3e9818b22c51f4e8c1919114de0c5c8178e8b14061f4c4fe83a3224249fe3328a0c8fa71f4c5538e8d0a4549f617d8658a307464453785650b3e165c18b902f1d16283450485cd0c6e106c26084c52306280a93dc3a322b149e6864830e94cb007c0148a64a4ef18a421a8eef003e299293ac621097949ce2e58c68a4e307a42af526f8ed21d9c3ab8e9d0cba18442db526d8b9a18ec32e4ef9865a3be2935c3e90775499e3c1874f0a6d29be5378a5d14de07e491aca5324071214526520194be285c52550e58c9243928e8cb1d052e08aa514c1eb145144ee1b78b1ca1cb0dbc2af4a6f94de474286bc1ad036203440504c9b8276326a843c4211d5135e628090e494df29bc6bc4ef3884244ea746c5070a0a496a6bcc1f91edd2a9655288c8978b1214244848d11812ede8438650975707e4554cf6f14992a9e010809712cd2a96243848b17892a86607848f1755236e607849311b52a3e14f910494ef18ec6bc446d830e062c283850503de11b492d4a6f890a4642533d201169129960918a3692ab15dc52b48c991ea232424188d88fdb0fa427347e98fda2edc90187e88fdb29944aa87ec94cb2fe4606847d174525562398489175d1fb65e28471186d1fa6600847717511f8e31786350c622bca3ebc14105dd0dee27f85cb0b6d07e686381f906f649247e886650fae1f8c22086250fce168c29147e78fce224423d8a648fcf124423b88948fcb1f9455084c315291f9626384c5151d0dee224837b088107e67e881f888db139423647e3952e2a4453b8aa7155a2aa43eec3a321ad1806300889909022a42300c49308f222520fcc1f90cd50dee3128629085214a477981a712cd07e627187d70b2a48d40fc85a10a4618942838505088e0efc089811b005e07bc05c87e30fda1f743f487e50fce17cc26285d307463a320fcc5950fae492422084490c4a10a4291837b0c0225548b6830503f24984537495589c62a5c5488aa5154e2ab44aa8a66a46b490c91a5265858a0c3a930c49308f2123c45f525b858a00bc0c38eeea4a7494c2408495175d494e460847d11bd0b1616282c7005d476e0e981b3019e05ca8b4cae115be456456e4f23817a02dc1584a37835a06c406881e292cf259c1e74a35879e28ce06a841894530a1c1304a2782163c8c0e747d7a18e1f5a50cc5cd1f11285e1d191208faf1f5c817483f89fe174c2db47d7a2ca1f5c8c88ac7142e0c5c7458a19107d28862cb865894330f3c22091690891285e33291d08faf2b1c8c892670fae285c18b84791fa2288250bc3171d1620fe4fe83a324a51f5e563919124ce0f3c04b87d7144e20fc18b8a28907f18bc2e6926124ba17e42b285230a0220fc93247d78c5e13143eb831724b61dec74e91db1f1217342478a35229e28623ebc4c5012e18bc18b87d7146e285c932914f0a4628cc2b285cf0835499e91a85951d16499c8b25269898e2d5a933c4c5062e27f450483a318d948d61e786090a4614ac3128627246a3bca932c6250a0e141455ccab9088d458e29191630a55498e20e8440a4c31dac3bf925aa4bf15944265105a20a3db292ec5cf0ade17e292dc6510aca432a92cc55f0ab6495e1f78376a4ab0fa42725253a24228328b4c1a722d1435e21184cd21ae1292928c4cd0cb9493e0f6820e9563108c558524d8c86062c88483ad075212e440d91870c4a47da513c317144d285e2478a16a49703fc30a5249822e1122499c4c51265491e26684c5186d491619f8440a40b18943109204a4872b1c00d5235834e111a777ceef061d48ae2c0897ea44b) (q (ReplayFast.packedGroup 6 0x2a969238aa518a94c4670e823719ed4c3e326813b08d14c36017818724c94c2e2178342a61304e407e52bf857e3c32943c64d250d3eee0878fba9bdf37bc95f53078cd21de2958d2b108e61224590530589b2049a3bccb23088210943bc4b1186222c42981cac7079d47f632491fca60304540284e4f9c9e397432d8e60a5ff3f148a684baa5fb0c4457e52fb8a0a148a957c55d255e3b62961c189258545be216916ea5f307ac13252f78c4e148a97ac0f31fa541e60149078a5e71c9425452f181ca04ba977c29104cd4bb619f83b8a5d7050417a52e98c4a14a2929c449022e494a973c7c121f14b9609d8f0d215a0a5411652e3853217ca7a4c3ed06f137e622a8df885df3d2417752e1886a0624970926b09794b8625b84b9077606240f752618c964b6431551b3806a01a24bcc97912e1215642a8cd7236637da929d26124a54b7e17a92dd81ee18aa96dc64d23f94b6616092d899df04dc0b9485590aa33ba96cc2c3005d4a4e1f184129c8f391c683823b1c5525e618f897899570a5c11648c1918222f42498ba29183123424288c0985b01646554bf796160c7c5714aa5898e30b246fcbf711bd232655288c92526303296bcda51c4a390467e8e531942378242ac241046a3392423c855108e130c41c482b905611bc41c52b5a56e4ad295eccff1c8608ec71351c58c9a10c4161862a95733a6455c4bdda57a258a550c193036129be5ee8a6f15413c363268f0c9c1704ec1774c058c520bc2591ca67165a2d4c2418b7c94cf299c244848516452f765ee8c25090631ca537c489090a2f1a475ca6f1c15237e5fc84cd1809237646e88eb099a237a5d0d1c5174123be47784c311d133be70a91b319dd1a5e02d8696a5ab044c2214ab395662972969c1d50cd54b4657d831f15a52a6654c8a5ea59f03bc078862aa4b718bc92d52cd816e078a965c0f103614b260e980bea5774aec70a823f19dd49f6323927ca58f0bec17852c5a12202fc0479176a58710d425c52c194a2133452747d7860a1f5a95fc63118894af61888978a57708f41238ce4a57328e418f8a3ca3d347a47c452b5a56a2d4a95bd2b708e64adc24688aaa4d3173420d426b803619a494a926904d613f450889e30c5e3efc4ab52b7968a120445452b596c611d445c426ba24a09ac18b8a5a9427224c24a8a6292bf160c4af487f94261224246887e9427284c24a8880942b4ad450a849511054ad623e848110fd4ace18b88949437286c24484731429286e50d847d14254ac658f847d16894abe324855aa55b4a2492152ab8c5e18cc62652a7831612f294dc62108813a2e7458ea88b770e842dd499f8b02160c2bd899ea53319a400d528b8c96156a93fc58313212e7e1a68b9ea4e71364884526f8e7e3082934d24d20b5496e31c863b15d900961928024a49b199c00d50ff8c72133421190ff0cb9024605b84e8804b006c0c58eef0122009405f83a909b6404a5cfc34b173d481e210842318010fd620283f5017d1ed63da8ea897f711e45fd52038c521102900c5cd0afa106a8f8c6490c5636d62858db4a39b11cc61c51bf83160c3a8d2c48d10e544de26689129f7b120447b401b92c2006c23c91371f7a0c5c7e88a00a3330c5c4ab426b8b9a09aa8c1c42112271df43bd87271d3a244c25351378036124c89b914b1dfe223a8a5c479149d44de901801aa25711e42428a1aa1e7062c93c50d787461ca27b5c2b90c761d6a785c42f0a163c2a780c4c51de63dac780426b8af609ac542876890cb219453249c38ad2160c4e14fbd92c22aa4242801b8036416a77cc48d08e6237a745d283220d382e4688bf908fe2e8a551cfbd0e7928ae5158317154530ae8a58766947702c439084d293df206c7ab4097812e06ca4b0d19114a5006e00d919112c125be903927318e1258600d8a5283f317342bf865d1eaa451a0fbc1f7062e25ba0fbc96113dd006e00d928b062e49fa00dc1f7003644948b281f90fce0c5c90041f993fa285c50541f783f2414433281f7154d27b674589ec83ef44940fc866503ee191400d8a3b1dfe45946158a0b13c64a9c4ff85cd08423be486b86590b3a08448f985e91c15435e27e82fb23e627c48a3863b05723c7a77cc57f12ad30ae61587e6947707dc51d887d1fa2121c4ff4a3b8fce006c8928a3b185713142e6926f04d615fc18b89628fcf0c5c52c426b89fa17ec13591a514c907de0fb817d0cca006c89287e7154f4aac52d47e78fce30ac5008a03154e282a615c7e714760c5c5278a59154f18e47ba85cd247d28ee18b8a50886f13142638c2a83ef4a640fb801b086e006c0fb912514761994553831d061e0adc3f3831713e228045068a03141618ec86b4aa7803607dc8928a3b0cca4aac74587e70b9a198e5538662947728ec21bc2bf0c8e492421b4a3b8fca199477c831d061e0adc51d8a5114b228e452d8a4f21af13f49368423226d3be63f286651df2296251dc6390c7628ea77cca3914b63c042e68aa78f1e2a163ab8a6491bb131426388dc8fcf131493441f7803607dc51b82c70c52110455381228fa747c453241f783ee1f9c18b87d294cb13f42db47d3940211dc4fd41f787e63bbc18780252535006e0c581f70316006c3229109085a130425e87bd075a1f4c15f82c5012e3be48c190f3035d1f4e8958eee803745340c592ad0c52) (ReplayFast.packedGroup 6 0x164e019859327261d443444df5847e091c1228df49cfb188c73e53c59a36145c69253c38332073a7d2c7871f4a444a547c5cd151d4f06129802f031a49921d6c3ad079d4efe283820b0a513dde1a691668d8f09c436347639eee1d8a9dec36b08d14eee25984e0a2bf039409843cb8796457c28f53b98dfe1c7277dcefb06c14ede7d38802a76b0f3406a83df08293c7e78f8518996f1a3465b4d09837634229d9c67f00cd4ec60e192f0a3cf48cc93c4c61982e479c63048f1891223c25e0cbc123ce2e92478c48f180d234e604849311a523be242848d11e11ede02187b691bb237447788f686eb0dd423253af8c960be2109c25704ba084a951c63f25452ede27f85cb0ade2eda9d6c0ed199d4c7e98f802ea0270ec48094dfb87e20fa48334ceb885a4bb266fcdfb19d6337a6fdcdfb047608dc7024dfb9bf6090470d53ab83d241da7c3d37304823e1a9d4c4c51f11289e07281b7144d033e02280ce9547108427e834d0a320e8c55153a7884645029d2c5cd0b6d4e8e1f89384a1770f3402590baa743173c31b841aa73f176c833539d85264c929cdce510a6638729ccc281044130163108c04a72f2e44582831f15b9409e1ed9026a72b11449964d9d80720cd41e28d9d2727030c03553918526099a9c7d38f1c12390c11a8e26a71f4e3c12182391c294e3e6ff823d1bed361e29985351b0d401e2f790070be14e36010807898f70f6c63d51039a4a347469383db03ce31ee19983831d2527264e48c7b139a27742b389d498eb440c2ff49c998ea4e344e5856f13914e362b4857b13a531d62bb85830b1231d2927c049249d31ee9c68c7b0ae631da9c6c56d0afe32129c5c58518f54e2611d8d56a6e700dc9b95387848e01ba9c2c2990bdd46e60ae91b8996305740a98cb0a70708ec9955381846208b417181f2807b00cc01e8cdea6ff03a4097537da59e04729bdc0e903054de6897825e908f06dc0a88846a6ef07c42a3822c9f0f3e1c1514d8b8372362a9bac2d302654dce1208066a6e3114424b536f866e0f4c1ae536d806601a29b5c451117d25260db894902594da60a58d20a6cf01242918214a6cb036c1ce841920be10441ef83cea6c707c49b0c28f04554d7e06c828905652fbe0238bee98233174608848518ed4d761f3833906fd4d6e0709359873201e29abc531233a1b443a8858ea6ab004400b8216a6a72dfc45d81cb12813aee1468f991d753bee77d85d4a6a30f742ec534f876212f29a6c0eb02854d2e14b8230a69304ec0bc534781961f1403553458c8a19629a1c6310ba619729a0c625097212f41a0926a945b0fa41dc4a1f8c52188c2334881a682221c24288809117287c516848711154d06249848d14394cde26981830d721cc290ac5cd24de451a8a9c5f922a614628eec5090ab5430e1db84b6a06710c42344f55a3ba3d548304fef9eda3f5e3c1867d24b93e4e3aa8a649ed348542da4efd879a430a766c05f24ca03cc0174ec98a6a14c47334e4d84f639326c9c73f0e2e147c166843e90b3096c127801a90a7037c7a14845834e064241cc0551f2520de0f9822e905f071422792f090570f648cf482981b601747d44825851e02fa401c3d3066e0d6a3fac0e7036a060a3f5c391078a40ca3f0c4ed03763f5a3dec0f3199d1a8601a86a08f7707147f747b786660e0c21e834e8f5b170c8c347ab81aa0f7c1e6809f00420ee239cc0cb00d51586327830482ff3b6c09740bb8176200c23c87fe8177200c2b080bb00be01743ff84c708f611bc3de87ab105205cc85b81c9108a1ce418e84ef0e6e1c9c7ba817d249211143dd862902fe0c3c3fa47399ed21e5439c8ecc8ac302ec401856110b21ef441790b7105515863f58838817702ec41c85611006018c02f847908f621643d687bd02da113c22684ed1b2515862b080bb1072200c02f805d08f61eb408b8ec902f1158605d882b100502ee40180bb0ffe131c3de88528177200c05d882f0f7a15843f0883709264cda2b0c0bb105e1edc3f587bd1006158423d87aa8ac31ef42b047eb88f2200a3dbc7bd0fd6200a05dc8030176139c41287bd0f6e3bf43f5c4790fd53bf63de8427100611e418c93410f751ede21387b6904b109c05d84e71006131c3dbc7e106221eda3d3c7b110064cfc24984850c421e9c3fd8eff0f3d1e9e401849308f2209477e87a6a683200c429847b1dfa1eaa99fc80310221ef43228815098e1ffa99ece570a6a394299dc3db03ce3a4a99cc3a10b8d4cde99b87a68fe7170c1dd47b78fe642643db5337822e1eda423c0c9039a3d74034482f9006211c26384c5105d158608b8560a66b13148c15103a2061942999cce50a6a33ea4a1c4fb0f1e1e443c9873f0e9a19f44a14d0b9a1614a2547c589151d214e2258825105211bc4294d6d8c6e35b2996c14b26594cc604d83ce8117031c045506d818a41b28c0c0eb23014cbe06a8fe09e77015c79d506583724192820c0d52081470602b91c09d2714d47498798a65b06dc978532b8d9a1a140338007043d4ca60248f02a64f1cfc28f532581be3d8a991ceaf0ac54c8609e82f4a63f4b6496d4b1d8bc22c7298ec6210c4603f2984c2c5005e043c0c384312611033e06780a0a63715543155319884210fa98bc64b0abd4c56283820b0a494c4e0d981af01da43d2923c189021e06c262ac2c30325))))) (q (q (q (ReplayFast.packedGroup 6 0x7c49b193fd18dd38b613e82851a3e34bc07083e51f3932ae2288d1498df3454144822d18de036403c83811e5a052414485911a3234b416882b326b6181c6928d271a5e0ccc9c48edd21c131be68a8d250a5a164468c80d91a5a0b441c7815318de01f41cc8d2708a24e2476e8e4898df34b4692838f009246f49e280711649037606e902287370e6c6964c479a4a0ccc623459198de3bac6938591280634b402e8d25066634847d98ecb278a007c00e875f1a2a11447168f65045a32ac1448d2f285e347a7b2c229237a41c423289b89c5b4d8c2c84c6f9a423d9468a8eeb1a4e16448d48d23280634b406b805d02e23ecc7658d1b278a007c1218d1f051231bc8259071045a34bc2328d2b1c5a114432d8c409ecb16449fe8f649fc70e649c68eb49dd70f842c880d700ba20922c8cd1d280634b406b85911a5e3f8c68f94011dd601f468d82390732440a7f1d401280634b42fb823d01ae01f47f18381208f346c9e293568b2334748238d1f0b2250b46934591a802500c696823d1a4a0ccc1c4853304f6035c7968fe30062346c9e281e70b21411e14680d7208d46a68d48d20a85f17dc62351a9852a0b748d48ecaa85b0fbc06b805d1fe14fae9f583628027070c02b82d3026a3d3c7ac86cb0026088a09ac00d001e04d2a14c1b70372509e68a82e91a454b76174814701ea4b72a03c14902a23f4c68a53df88961154a034ff78b863fda0bfc44b01b605fca138d2707c250b4a14852d0a623ad49ef8d2ca85b01743668edb02660b4ca15d0ef1a4550a68ce8fb51a351ac600a8017025e1ac410f542788960a0c29a9423284b150c69254238e0a1c1c76d8f1d025e3a4e009821e82ff0e041cc8d271a4a0ccc1ed85431d261c14009817ea6eb01742258d15036e3494a10839d073234b46938465047a150c68f8705203e4dd2a10cd2501b601e47da8de71a36349c11a82390a86347c696870520ba4dd676d93751a45379e0248d1b046a347c9f18d151a42036403e81711a3206dc0a482391a5a079c0108db31a5e0a0c82e903f1d66348c296844b05a6379c11150df8736153486f8378a83f017406c80bea83b0c1ca0cc195031d3e8e0dc827d0e750b9e1739419178b059c69042ed84f63e8c68f42e7827605945e28d2305ce0bb4a0d8d2707b6501414c8d2ea8374114759541982f60b7c6918bc58276017c5e280b501c2036c68f8c9102f60b8417d8d1d0476264c4c2847908fa2624751897e978b04ec02f814905a202a41e88bc5192205ec17082e505b63474a0b8d27250241142969001072e34946968f29047e19fc7979398a82f0f441ed94159fe234baa09c3391d65504669082e11a39503e033940d80723492a05cd2128130b8468a537784f209ec13f8d1d26ee34baa03c1471a2950161ec88291a55500ea0080d7073a01f2a00c1711a414ffe14983eb0b8617ca9fec2e11a41311e2978d25278a0e148708c470b1d4fee036823f048a34749fccf851a354fde9408d26a7eb4d8c9b4c2dd1a413cce8e483070616345c799818102924da40ca81db1a314fce19a8d24a6f3016434e82170e1e005c1d3500b84423a44797800327650a9e06d82a707023ed2153c2a7019a34647d98d20854f3d1469685f705063c5c77782a69e2f08f411a823b1a5a346c7a28c909ddf14d41ed8f4d0d960d7400b87989dcf032c8138387870e3492131c0cd0376098a377c4b31dd11b461f6805d052243bc18580d7096234640db8d1508ba415486e82ed11924de2184c531047a09ec80583db07ba349c6958063052241c44148d1919220c248108220854f1b6c15343099e5e19fc0ae938684c717dc298823d04f60c24040800f1a2e3b9c10f830b052209a436882630dde16cc2ea430984f6016410b869b1e2e079439a82690baa436477b85b306123bba6fac5311e4a37d29f8c1c7037e34ac2598d169e4b000c0078f24a7df13cc2734f9b9a2a44047cd53ed83661ef29f5c3331a494fa61208d1aa7cf34849f2c16925c70e2c64850fd8b824b8a7f5c3db1a5e3b543ef84071fd50c9e1938d19027e059c0798d17037e348c7fc90fc864f06d40dc8d17064e348a814d3e51a5a08e468d90291a414f961ce93e381b24f865e2807ca7bf00847634bc582d234822a1c53506660f6c1b1453d8a8614f2464c08f0365230646488c1178a125424788d0a7bb2dd42428b4aa7b74f3c1898a3ca7b32b6c18f8b0293e727c44f9831f14214f5e22b845b03e5363e66581551b1d2fde5fb8b9c9eb72b6418f8b00911703247ad48819102222a9eac4610c554f4e96c90aca7a3108c94e53cf862e0c444f948a39c6a228a9e6c15102654f2e19990e0963b0db458e5389836e114409952bd80420de289cc0c32271477602581249beb0a0c11f86929377310c2c189ba9b8f0f345874d598bb647726a7c7032382338e00a835a99c3335c7048e27046e33fa66bcce1047e08e466b4ce19bee09146724c9799c2338c64b823d1929338e11f82471a9d33866ac9389193d332695d92bc8f5f1ebc6648cd099bf08e411f8ce099ab33544364cc7998e371c11f8cc4998f091411c8cc699ab26240e5890299a7337c6718df519a6337c6718df519a94f2621e838311792e9628b8ba4a78f258c8f9898a99c7337c12182450472338a669c23d19a54a761d1929d09491d4631186270ab1) (ReplayFast.packedGroup 6 0x8c05281c1036a06fc6958d191a463b542c890d1052a34bc6488d1f1a3a08ec7b28d270716409a004c02303ce02fc0048d231a420b7c7fc41e783ce02dc0048d23223e34740798d1701ee084c69783e107c60f7c6938d2b097e34a429a84a3064e0e9c64880cb0192347c68c844d0716407c6148bbd02720fe48a143a79a2e0f7c69483e31a56128c1f08d2f0b2234640668d1f074e31ec2ae43a79a3a0f846938535137d0c9e78b8d1f044632448168d20844708fc82e8d2c83cf002469181e71a420b7c19341e787be03cc68b80810be60f4488f8d1d00b202c435e80e3005234a40f38267060e444c11141e79a520f4404085f300b21a7438785b303ce128c111c3e31a55079e1e893f3074d002688f8d1d00b203cc68b808101ea17cc014831d037e0024109822307a20fbc1f883eb0d3a349c6958d290e1e128c19b81e7074d088e004821301e6345c0df831d223e347404080f701ea17cc01482230a5a412429e8d271a5a135c98d845f0b66170c6958d2907b2128c9bc44d7847a08fc68f941f1921117e98d85c10b8618ac25e845e84470024079831d01ea00a4111802b0012176426b8d27042603cc68b80810be606fc88f8d1d00b203d407b8023017e16fc34e870f063a00a419b931b0b660e9c24f845f0b8218aa22fc45f09d11766004821301e6345c04085f3037e447c68e8059005603d407b8023017e16fc34e870f063a00a469585d91a52128c98d85c10b6618ac1d383371a4e118477545d98b8612e41e045bf8bb234ac1ec83d51a4e34a477585bf27a9176626b8d270bb20f4c69445d98be2101c20787df0c56117c27344d788ba3baa111cd290b864c6a109c02301823d8a004c0f31a2e447c68e80231a5e002406080bf07c20f8c1ef8d271a5634a4251844d22464d5c26b40099a5e03cc68b81bf223e347402c80810be6176477680b11e9e1c847a680090896084ca128d268427112c0798d170056008c22e8d2b09ae127c2518d29207e47bc235400981e6345c04085f3037e447c68e80591dda1a6c39a802b001234ac10985350a62349c8218d2c8427196c18e80f501e617cc014935103cf16cc98d40099dda00ac81b8d271a42447c68e853500b203cc68b80810be606fc7a786831e9a079c0a2814902d24f940048c9083cf447c68e853500b203cc68b80810be606fc34d8f1d063a03dc07a801d00520b4417282231d2218ac0f38f172346346c68f85030426443a776c0f501e60f741ed83d71a56349c6948eed26b91766697911f1a3a0164079802b00465064324864b028a50842ec83d107ba0f6c6958d2709ce3a8c80045d98b6614b46978d17037e02042f9869b01621cd436285d90cb634ac6fd8149037e008c05f84e709d607640e88d18a84303cc18e80f500524c6aa0cc0f3063a03dc07a80290c56142498dc30f04cd447e9fe94188be709e4014911f0be608aa96dc0df01c2036c68c8d1f192205441c693868be750b469794211a4e17cc88f80e305a20b0ca1f852d0aa2179498d92db01ee10d468a84e91a5641bc2e18d28a87f447c13c8029045950b688f8279005208ac142943f1a45508688f9421285a0b0c2f9911f00560a1469785570b824b6c775543fa6d2447aa10d11f04f25066014822a8be7447c13c80290be608aa9f1d1131a5117ce88f85f31a5e0a14a1645f387ca09e4014826704f2008c88f802b003a00a416285f3045a4c6e2a8931a8be700ac183911f04f2038c07b843501f610c468a83c11a2e34a42f9852d0aae349c7d284e91a553fde7fb843509d1447e68e802305db0a0c69783e505d916fe1f585bf223d4d7e0e3832705be348a821c39720013dee3b98d269bcf05440db80e3000a43aca0c8f7a8e7308ec39c4c7b8b2234641ce80e100fa05241c48d2b0376017499d8d2f07ba01e40108d251e8a346c306852d26be34740f3828318f6349c3b983e11d620ddc6f3828b09d6112c10f8d230d9a196c8214c7b8b2234640a483891a5606ec63d93e31a2a1154a10535f8c1a4d7a99dc28d1ec540a6064815d00d1407e2e483570aba18346c3c2871d791d7e3af8d20988f44d468e438981b60f8c9ba8d2700ba407c6968389017e361c1498d1f1a5a036c6938d2f0bee3ed468d8243188d361e02e83e301b634b405f8d271f3a0a3468e8d870aba50544ce501f81b60f8c9ba8d270b22346402e8f451a3650fc68f8d25017e3e7480f833307060a3468e8d231a5e06e499d90291a2a1144a10543f81b60f8c9ba8d2700ba34941998383017e34849bb85911a320334a1b8d15036e11449c683db287b0a4c697538da3820d6a9bad37501b64e329bac3ed26ea50f468e543b84f209fca1d543d80ba036c412543ba83e347aa0ac239047a346c75f8d1ea6eb0fb41bb845d00ba036ca0a817f8b22346468a81b726ea05fa004c06900120d72a1cc14900f950de0b4807c8c0f181c20c54359e4e01baa19c5090b86156aa18c0cd019634642c88c90a85f032c9b9542da6d2348aa01c5912803054c68c53f5809208542809366a7130f6c697535b9c9234929abc7210e0946a622a83609e8347047a08f8780220d8c296913484c332441238d2304fa03247c28d1b006e3e1c13481f11d4e3a5c1308d270a5a170c83a8d28a0970b441154f6580c643ba775c3ef06fd3b2e0708d1e9c5b38b49fa8d2298df)) (q (ReplayFast.packedGroup 6 0x84c14a904b026a34741098295001234540e281311a4e11540488d1701f603e42f980e300521eec35a870907363d6404180111a520d8c185852d239208cc2e282eb0c550e6e014853c842704d468e802904260e6ca188d1f051214f6387852d04590e6e691839b0262349c07180091a2a084c3dd86b50e1204d468e81c508aa024468b80f90be600a47ac801106c60a3c29683c1046634bc856865b10750e6e0988d2701c6002468a82130f761ad438481351a3a071422a85f307363e1c7ac439b8122345c07d94311a3e0a249c0852d0e1d084e09a8d1d05a200a49b041358012345409a82d30a7a348a09ac39b1a3e04c469382131a5e14d414380091a2a071422a85f301c61c3c09a8f588a7b0e6c68f82872041084e1cd8d1f051a084c1e0c0911a2e00ac0148083078234a2109c39b1a3e0a3410980091a2a07140988d2708aa17cc071853d1eb10e6e0048d15038a04c469384550be6038ca18839b1922164468c87991a5e15440a987028aa300a40418d290aa2170c9c84799a862002468a81c50262349c22a85f30d7b14d478b80b08aa3024468b81311a4e002468a80e3060e0c2c69182d30f763f24835439ba862002468a81c50262349c22a80911a2e17cc0158029047602c429a8d2f0736020c694829307830fac2e18267031a0f021cdc0091a2a17cc0e281311a4e115407191010e0502c683f935506c502460988d270012345402b85f3010206f46148d1f0d7a50c429680911a5611541ec869d0e124faa048c7df1a4630a40118bbd0d7a154469780b1001205f498e81311a4e02441e98d291fd6157c30187ac81231f7c6918c291a3e1e640119431177a02fc0048d15037a02040be80570be6038c015801d0d2a1ae41cd82d1065e0c1c162818501fa127c048439b8102002468a81bd1852347ca18839a8fbf30a468f80b11a3a002468a82d30fbd30a62a88d2f00460a345de80e1017d14f6168853c977b15441f28d2e8d7b154469783e5001234540be931d0aa234bc68f87990d7a0b440588d1d05a6348c6148d2b004602fca1881bd0be6020402b8bbd0d2a1ae4071918d065e170c18393e29853008c05f802b003a00a48c690fd065e47fc7fb4bbd8f32154469781311a4e008c1e883d3017e34a42e1918c8d7b347c3cc80b11a3a04c469380091a2a008c35e83d1280a02fc06f8c910eca346235ecd1f28621af21cdc1310736349a3efc799286202c468e86bd0012345401183d1017e036c06f8c91194234623ccd43d0aa302c468e80091a2a1e643ef8d1f2862154416989bf8522348a3efc2870f3304c469380b11a3a14d40048d1501c6008c3cc87df01821c3c05f82d307c60f7c6918d2b1a523ebc7d247df801234540588d1d0aa20b4c69187990659154609885511a4d1e660988d2707b602c468e8535001234540de80810be6038c01182d10e1e3d6474884551e2e34ac39acfab1a3d1c3e0988d27001234540718023018202fc1f183df1a5641bc69440b1805202c438794311ace347a387c17d01621c3c01481e70d791c3e0988d270012008c01483d107b60f646978d2b052e08cc05f82c301fa10d4048c431012102c601480b10d270a549b4822a816302c469686932862347c1448f8a8d2702c469685470d2604c46938d2f0aa30f6c2a846bd8262349c2a8c0091a2a02040de839b81c617cc2288f58816305f40988d270012345401185650d7a0a5c10980b107a202fc06f92db01c2036c68c867f1a3e32443558f4702a20b4413040b1801204c40be85650d7a0a5c10985511a2a06f40408d2700ae17cc071802b003a008c01480b11db60e6c3dd91851a56112c1f884e9086a498411546bda63a1d442ac862501f904c60048d1502621af468e82d31a460b4486446bd82621a4e16893628bb34d8c68e45bf9a3e3e7468e453d85a60fe67c88d2282630f8400e83f9026229b46484131874e347ca18802b07f20de42968377001217cc88081311db61a149c18d1d0a9a34b41ca9386897f1644a00937487f300241fc8edb0d0a0e6464883a71a3e50c41cb91011a5a3ca4692445f84761ce4003821c87f3002468a845f1a460fe40db8d1901be3d92098c0091a2a038c225910102610fe60048d1501c60fe222fc0091a2a038c0e183f9825a500c8808c90874f0a1c3b9439b8052412a0f3c2d1045d0026004943d0012079c152c2871a3d079e0f38d1d051e00220f3cf172862079c00480bd01e6345c04085f300560a9469583dd074e32441fc8d2708be14b4298839b06f1117e1fc8d270b22346402c94310d361b7405a8ca31a360a4469187890bee0e6c7da43f9a86214d465182a71a350e9e0f3805901e6345c04085f31e9e3d3434d8f1d074e349c29a87991d22005c00382d106c63cdc225814902890e9e0f380f31a2e02042f98009017a03dc07a802b064e0e042a483951a590c9ea068838854b50c42f9802b003a00a419383db07ae3bb46938d290a5a1174800941320860e046928c911a5a17dc83490470d0e1b7439982a51f2e163a193c21900b250c40f38009017a03cc68b808101ee03d42f9802b0d361b741488d23064e32442c88d190f1217dc6968f45073a346c2a49102864f079c02c80f31a2e02042f98f4f001202f401583271a4e0e2c777432788ba0dfc1bb852d07021a4a0f3c009017a02d40798d170be6) (ReplayFast.packedGroup 6 0x14c69783c1073a036ca1c80790042400486f817e83cf4ddca18856500a634bc1ce83c11a2a164468c80db28720e2469583dd036e349c7638455003e47046928543066634741b1852d03ce3d021e0c39d01b64f821d3c3e1073a31ec95e8776873707140e39426870f03847ce432f860e41aa184c2e328520b4468f943126d2348c1848d2105c23454a078de722650c2617182d128620c1c83586eb0d06503a171c15128150b6616c8d1505c23a5a16cc67f0612348c35580b703863a5c16882e305b204cc225845127ed0c2616e8e9685d308ec13d943100121a0c365806f08be052481d9100852f34540e18f9a846734bc68d82330a5a0a5c648803705d2349c1ed838b0612347ca1882411c9a01ac68e867f0dfe0d84228940926c50c261438f8a85d30a5c648852d0a9a347411b919d1e5e19fc17483a71a3d0ba601b82670e710a5e2c88ec701b631ec1ce807d1a32008468f94371a4a052413f94311a2a0e240db8d2b07ba113c8e0919f1a4e0f842a6837702ff05fc68e42339a3634bc119860d1a3e09fca1882971922164476380db073a01f468c8021286e34940a48eb51a2a349c0db845107b60e0c199938c852f183468f94311a5e09fc12082971a4e0e5c17490c10b8d0ba61cb850f06f2187c31283e107c60fec6938d2b08c60e2c22689968467346c11980bd07c20f7c1f18d271a524284695844d05d2324401b838b10061c2434490291a323af468f9431048201aa174c39d0b5508ce68d823319220e742d582a38a0614a2119c2a30612349c1198d1907160ba2184c39706f2366c20a42e985460cbc697835705d2347c75e828922050ba613f9431204e347403082e884670a8c19780371a5e03240ae80670d0a1bd41198d2707160c22197c241046e16fa184c15d01920724032830905d23e7c68f42e984fe409c4128d1c854734bc05b80c101be038406d8d191a3e32440ae827f04824dcc34286f50466349c14bc38b204e311a119c39706f20df48608d251b36112c85083910822169c275864f0935014e1978d2d0a8a349c296829701b632441198d1f07ca180c02982e91a3a08ec13d8d1928620574133806f2656393434386c5015a1b74151432f852e34b41f286031f990ba605a85470be10a5e6968d210466347c14b82e91922014c68c815d05263d8c184c05f02e61e6a151c2a306360732174cec7073a01f401094371a4a05246d98d150712349c232838308a2265a14bc3e5052e3c5c68e405387ca164406f8c9100a608ec68e8297852e45d2029d43100a50a96a06806a84cf0e4469240538b22324406f860307ca0a4c9ce902300c6014c68a8d27220211440378fa7100634a42f682618a5a4d6a119cd2d051a3e2a06ec0c91a322f14a188d1f054a1dcc693838d0182017c99d8d2f0a5e3eac0648d1901ba159400481411fa64b3432684631d4618942ac88c2844750c468f82a50ee6349c68a845122023454a188d1f054a1dcc693838d0152029405382231a563eac1f180611a3a135c29986b128460d72111d1011a2a50c468f82a50ee6349c1c680a9014a088c10991a900c214cc68e4223871a1c143848edb0d1204cc0ab82d1000a4fea109c0c12862347c99d8d2f0ee602fc69383df02a60cdc69441858d6e1aac1eb85c907424d8c89a82d105ba0ba483381851a2a03047994185852a018437f80830a5a15342a0854b1a4e016c19b83630e76112c96e8d150f0e06dc29e8d2a82a70e34870413583764472098cd2500720e5c696838107c2018c05f877323de030406f8d1f161e01ac68c85f70b6619fc343870b0dba0c243c48d22817313b40e840af804634ac68c8c9102a204a40b984ed10e50246070933a804734646488151015202b4057802300c2024468e8d1f0172348c1118f9105a21b3a05cc0a9015a018468e80b907a241cc26b860b1a59008e011828d1f55024603081311a39008e68c8c911a3e008c0a880a9015a0f440988d1d0122054c168813509d642144a481d10be2001436185570d06349c1c59028826b0b4468c8c91004602b41e884e709ca04d4225864d093e10b48758d17279a07cc35686b9030a0c1c13385c122de0b6469041539922008c0a882611a5a151c74b413587a2054c27340919a3232440988d1d07a2008c09a84e70122054e6d78d2907a6349c2ab93d70459024601190eb1a2e02441839369065d04d668c8c9102a204a41e883f51d4642140b990110aae1554693838b07a6114445f8d2919d611a2098c76519420b441fc4091815a0f442738f610896127c6a3876e80470a5c14c8d1d1942348a004c0230056002468a81311a4e024468b813507a20f6c1ec83d31a5e34ac69484b307723ae46d78d1907ea0ff414b828d0532054c68e8d1f1a460e246508c90826b002468a85f301c6008c09a8d2b070e0e6c1098d2f07820fc405f80df1f56036c68c8d1f192205446604213826a34ac1cd80230e6a04c469382331a3a14d409a8d2b0736084c1c380091a2a17cc0118f17016206dc29ed0711a310e6e1c382331a3a04c469380091a2a17cc15282931a5e14d400989be854b50c41524233851e08ca1c3c1311a4e002465542eb87d24eea119c1351a56084c0988d2700123454011907107c6346405f81b701b632440a884510262349c2f983870d2d084e01180c11f5104d601481351a3a))) (q (q (ReplayFast.packedGroup 6 0x1bfc69093e51f0a346c9b9826105b102c60048147282202c469381e70256347c13d8059192208ec0588d270012051c0a082e7002603049f3866e8257038400940b18012051c0a082e702920b4400980c1016e016464880df01c234640bd8d1f05c20b7c17282db1a3a348c940823b04f606e4296900a812311e42428b44802702c4693806307c23fc40588d2707c2018c00990ef02a5004e04881851a3a09eca1880131a52020c02c8c91025608ec133832682a7348c1f081c3038e06e468a8d2b1a3211749f740139a5e04ac0588d270122061468e827b00b2324411d943102a6348c009935d21820e041cb8d2d052e37d422e81c71a55004e0c280b11a4e02440a98d230256347413d8059192208eca1880090a5a004c1c0836f072e3c9414b8147064e192c9f894331dd1004e0c280b11a4e018c0488d2f02a6348c19c83e10256347413d8059192208eca1880091db23b8422580131a2a116422e912f1a5600bc0e38031042634b41ca8df48427054c69180b11a4e3b6409580912862061468e827b0896004c68a845d1a56196c0e3845906720f8402c8c91047601542a482130f9e3cda109c00902923f4c16d8d2082a702c469383e11ec904ae0588d2700c602440c28d1d04f60164648823b28620f440958297285504ae0588d2700c60024095814108ba34ac1ee83d51a5e34a41498f42825702b40588d2700b2324404881851a3a50c4004814905ce051c22e8d2b07ba34bc029839505d21b0c690816701723462058c00902a602b409580b108960504173814682a7061468e81e7012209ec02c8c91047650c40a941e78a6a079a058c12b00be505c04881851a3a09ec02c8c91047650c405886bd03cf14cc0298d2e82570d5c04881851a3a09ec02c8c91047650c468a812b0a5a079c697805307ca15941c6821307b234ac01184f308a2085c6918ed509ce33d4656421784760b4c9cc86cd1e5e3b6c33f917d000a1ce20f3c059192202440c28d1d04f608ec773412b9a2a02440c28d1d04f60164648823b286201540f38d2f0a6a0f6c35e8809042e3a4439d800702564eca0f3c091030a347413d80591922014c299878d27fe34a20c2c28f00c20244a188059192201547a18d290106079c693818507a60cdc123824100a6346c6908d2f22523cd47c282e104fe14b46918d1503863d3c7a6838b06b9079e0308fac830b01840c28fa91a55061602c8c9107160f4c0418061012250c402c8c9103ce34b40298d2f04fe061433988390a5a00dc8948d1a830b016464880090736071c0e28d231a2a06147e9867f029201ba0f3c09100b2324405f83e51a5e14bc13f878d1a424d7c0e28d148123347c0488d2d0c1a47520bfc05925c5054e1c5866e81bb501c68c409180b2324400480910a5a079c06e8d1d070e44c41538d1b006e0f84693852f071a34bc03583eb07e219fc6948d2b0dfe200c690845528124f7a06ec0910a6214cc6978d27051a3f72048c059192202440308d1d047e1f1c048806300c215946e6855c812301646488091047e091468e8d1b1a423e741448f1105c20f441118d2507c2349c40e814905c60cba048c0911a5e054c06e8d1c82a702446978059192200247ce83d10562349c1c683df07c638b46948d2b066e054c384868902fe3c4468d803704c601b411181491fa505fe02c8c91066e054c384868901060e34144839b02fe19cc03680c902920cbe2f58d1885630a243b942a780b2324400480c904461d7c68c41f383e608b2131c05919220e3401b83d1001241d40358d290cfe0fa437f8d2b06c246a4a0593de81bb3e7c1418059192202f41e880dd1ef6084e1c6866e81bb016464880090446084c06e870702923c748078fd283cf0164648823f048a34748988d1a82ff0164a068c9080b3036c02c8d2f00ba3d8ca1e805982fe34b402c852d0a5e349c06cc0db1fc501660bf8d2d00b2079c68e80d91a3608e488140d980b2349c06c81e71a3a036c02e82a71a3e3e7c143826f07f60ac20f3d13500b205fc2e4805d001215740f3804903d200bc28585590c964d8a0f3c5c902fe01642ae80d91a4e0f6c6968d25070a0ccc1ae8f4d01b6016c2c88d1900ba346c6379363104a347c1fd94310bee090c3e4942904fe3d3a06cc17f1a5a01646938d25070a0f6c199835d0e0a1c8406d85911a3201f47da8149278a0e2469581bb089a13b426a865b1a4634848168465176646f45d8405987c205fc696805d0012016406c8d1f047a090c68e8d1b009207a4017833d26cd036602c817f1a5a03647ce8d1d0732505202cc0591a3a079c68f80d91f39079e02c8d1d03e2079c69580db073201f40a4838883cf05fc69685f72876164468c81e70d26348a0f3c3dd0cb61e242eb870b0dad01660bf8d2d2876164468c81e71a5606ec1318d230466347ca1885f700b21e22131c3dd02fe34b42c88d1904c6347c145941e83cf164468c81e7037206d469186d11a2d079e0bf8d2d287608cc68f94310bee01640f38d15073212fa02cc05900ba002436d86d70d9641f410f919d1a52079468d8339009200ba119c05d01b23e7a0c7c32f031d079e2c88d1900121e246918d2102d23d7a0bfc3c11a2a15942c88f4501b6014c1ce94391a5e0e24695817f1a3e31ec30683a71a4a349c22a807d08ca05d41c18233179e2ed20bfc1e70aca) (ReplayFast.packedGroup 6 0x19e62e383ef1fe119ce8c58d831b6d19be0278f028c1703149e14607837a4dfa2ffc05f1d4517ce14985c32115031e06386d9010d17ae1c293ca8bb3188472545d78236044c6da45c5916a072c49d45c1853617fa2dfc5cf097d16d62e491e88b4f173c4a192108b2307540d64557a4660c3a2aad31304ed15462ce8ece8a97152c64285d31915152e2e685cf1901151e6448c8f0b9632322a1cde51b520544680454187ca181a177c2ef1fa5098e14f82628a7b140c85a930689af1734937916689ab171c269c2930be112fe61585f88157173c0554461974223aa22fd0791c610fe62b992a487830bcc17a829503e50e9e6e78d9902a233921cdc3a30f6a16d21c6c42d213d0e261ab84688513016c144432b801a156a14cc299035e0c2c1954387836e073a1b1c1591fd90d86784915d027a442a1acd04506ed0d06530834d14c50cbe2e68a64815b125c38e871f0dfe1b0c1ad80ad0152073a193c3d909da11341ad93b9092d0c26380868106b602a403442ed848a145c0368d9706a50ba61cb8ffa85cf0f5427684d285cb0e443f08f5d20510b8e07386a085b30f5487b42d3835e012c0d642b1809e01340d842a789ba0f8423242a581da064214bc04b013d0a3e5528c7285134f2c1ed867884cf00fc062819921e2060a03dc04900f5098e2bf85cf1bd63a1a130c341077d08ae39f86df22d6146a111c2231c6e384c11b8d128447337c67682451bf9087e9cf846b234d085e2ef901a84270d3428c41e7809e01240bb410386de46ba080c1010206041448f410192960404544418f831e25140808a7e831f040c0828916826320c4098848d09262fe20c2c3df079a0ef20bfc8ef11a5054e1f480be826320c461b8831090e3002096c4c3189904ae629843718b102ce05988f511b211bc47340dd857e315205cc0b91aea056c65940b982aa053c65340b381663be446840b3890a470a058c6210c520bca057c3590a7502ae2b384fb22a502768dc8d8e80df108c89b4059876e171a029c0e91fcd008e1d093308027160c4db400f879e035404e400d8c4e187c17840098f4e4b9a003c0ed108900161d590668007000c168800d0bb1000e0068d1d0162345402c8c91000a34640a8800300260304004812b1a3e09fc13e80071a5e348c693805303e20e349c3800f0cfe3ec468b400fa22e232486c400d8006004c05982ec800f000c13e8d2304fe34bc13d8d1d26d23a9a001c013000e037c00140078256347c02c8c910476001c68e400380060164009800d1a5234640078d270162345405a8c9100de3474011867f0d563cbc055840b026202bc69740ab9db24304225852d1d261dba006c0b11a2a01641eb83d50019008e01180dc80df008c00980b527f202c468a8059192205440958d1f002603049b986870dba04ac68f80230006003c69380131d2e3a9c2a68d2f1a5a17dc3c48ff91a45001e0958d1f00060164648800727d1008e00182d1004634740588d150026016464880df01c234643b28d1e8047004c02c8c910046346c06f80e11a32347c12083088047004c05a800f1a4e463c696800703d202c402c8c91045a04ac68f85571a5e17dc06f910102e60e5443b840d10dd003e0588d15002601641ed83d901be003669780231a55001e0f48013016a0164648822d0256347c1238d2d231e151c9c48d268007003c0038d1d00064da4009805919223c4c68d82411d95000e0038d1d001e000c0a48d2105ba0bf2001c1850005001606f80128007003c0038d1d000602c468a80130182016464880551e6e001401b8f3b1a360b440bf40038162345400980c1016a016464880810156000c0068d1700ce0c2c33f86ab1fca04b2003c0b100b2324488080b9001e02c468a801302a601bc0034185802602c468a806f836e037c68c40078256347c05c80b11a2a004c06080b700b2324402a873b1e9e3cdc616867f0d96001c225806f043e0e041ac852d06fa349a0a9c0b11a2a004c0608059192202040558d170f521b3a05cc01300b202e4648400f80263b2c0a980591922003c120823b030a346c0f48d1c801f004c0608059192201540588d151a46070c007873b0cfe054c06ec0dd1a4905fe0f48013016a08aa06ec059192200e406e400f82a6348c0588d15002602d4001800f02fe346c0f5818501ba19fc797818f1f0a34720c7c2d30439061600980b500b2324411d822b1a39037600980c100b23244004806701be03720bfc153016234546918059192209040bf8d1d05a61efa0bfd36302a7348c0098ecb02a6020468b800d05a202c468a81c300260164648800901be34640a8812d1ea21acc0ca86ed031d054e16880b11a2a070c00980c100b2324402a873b1e9e1afc35780b11a2a070c00980c100b2324402a800901be038468c8d1f1e8e419468b941d111502e611d8eca8163004c07080591922099c02c8c911a3e054c68e82e90d8602c40bf8d2708ba34ac02c8c910026030406f8d1902ba06ec05c417f9a3e054c68e827b00b2324411d80b10896061433f86ff1e5e05fc0f3821f002e0d7a0c2c0591922347c0a98d1d0476004c060838b0549054e004815327fa3f4a0a9c0b1002602d409d81531a4e1164230918882a702c409d81491a3e004c06080b500b232440a9867f26e64fe20a9c0b10276052468f844b0026030405a80591922)) (q (ReplayFast.packedGroup 6 0x19bc2234d1d8bc20db42ae4d1b9a3630e424988e89a3711e47de4cdf87c20d6253fccdf0af6193c53f48f38c52425462348e591ca30d424088f291cb124c23c88e49a33044c3374bbb827a2eea68bc4d92171155e2ab82f89a2b046c55c4ced844e4c5a4a1c1891285337e5c285891315334618c8a548d9b1b349754cc7885e31da658c34d16352a5e5928a97165e1fdc5958a49062e27ec6588cc59eda33063c1867d247932c612b8b28944f052c5134cad84ae2962655c4d911392ebe34384c5099a2eba653c09b035d328e9b192ae994317347c94c918bca179c05f4bb7976e419a5e4c5771791322e39e875314c9322605a81e0990b32c464281551b1932166588cc49903026c55040d381a60aca004c009232531fe0048ff2977700245dd4acb80122b2a3dac0090f6904c60048130974300245d04af580122bd2422c009108919be004866e8eef00243bb47f580121fd23e3c0090f8d0b1600482c48cf3002433c45d78012175a0a9c00902a531ee0048db498ef00248f8436180120d8210bc009042d31ce0048f4298df00249e04c6b8012498262dc00921252a6e0048a9a98b3002499248538012214a62ac0092619314e0049308989b00249644ab980122ae21fac00907e9311e00492d8985f00249624c2d801247ba615c00924c930a60048f9e981700248774bf9801243425f7c0091e7d2f6e004907a97ab00248484bd3801241c205fc009017d2f3e0048ea2805f00240174bcd80123a625e5c009181524ae495831b13f52f16495831914912ede76c8562975b00244b6885326612eae30b8212973f14249914a97965615ec596499d8b0615a44ce4a7795ee0c4c4fd4a1d89462eb24ead179088d248e1f88fc692332ea45cf8bcc886b002421a90c3005d2436315881580123f52408c2530136204419f83ce90230024986802f06164b2a406c0092132094c21a480785ba4d8a3ffc11d024203c422042ab801202ec15482ab07ee02fa3fdc22725150a0e14189228f830ccc1a747b1843615cc53b479f998e372c66882371ba516d65db8dac8177026c13b4063814a01a2030cf270c0d017e27d926680bb172c2fc4009902a002402e80bb00c6017c87c8cf509821f04030933e80bb00242da87ff00ba1ec22dac06300be43e467a84c1101a0186030923b100d01860318061195a2afc2b285b480bb017c02e8667102211cc24087fb0f3e075408b8172901b199c408409389f6159c28c4009901a24343ff80090812024a486c80d0896024c20480ba8b0b243448c89e88af327542bc8c770b0a2f4a2bcc5790ada2f324eac9a1139a15ac4ea47518c4e188c314855f17561d424fac5a32195256e8958a2308e6287248fc04700f11f963f2891f152d25664ad847d12b1277618889f4939727744cf8df1179616344e549dd978a2f6c9c589dc978b2f546f8857f13412ece0248bb314d900466a7801127192efe03f80831a7912be25783e925d92ef60d281e0977719342348cf50c5204c6943931e816704c405946cf81021b3a5dbc44f08a239e24edc9910b9e172c4ed4bb599ea4d9a5d9c39d03d24fd489a4bb1887a0c9a5d0c77708890d4e21e804306a52c762268da2959718ac21ac43515952bd67dc842f24712b2e219802e8f6b18943da4ac988ca10b42724aad88e612144db4a9196c211cc5a84a89930611cc4c24a7f970a49fc5cc4a6381d605022a5cc49017a152a530c5a3205524468cd8910937f18c45db47a98f52292a4cbc155286a04ba4b7c96f037a06dc0e18db892df25bc0da81bf1b2125be6c58d889297168c9a2494992de31aa3f9c3eb0fe525160c68943886a03f24a0c44f0c0d000613d80cb00024d1a3e2c0cb048e1f1483449238186409a48fcaad099a2a4248bcc2f18c5245626284c31771207640e8ed2913b10b423348679ce63b2471341078202219c083889c91eb3224647856718fd0b1619482c524f123be2288e2091d71144401454b81c210622a3c54b0a8d234e39a8fa110051fd62d087f491a311342278daa919f188c313855a9187026c4b348bf8856047244bd2e90881222e1438c48905704ec0ba882b005210c40778fb925c921de1f2841881af035c7da4845a5b200bc288917090730bfc0ba483181fe429a3fac7f50a4520be0158021024902c632680b0905704ec0ba9349008e0492412c8250b0616345924825a456262a40ecf4919e91fd684987df841a14aa3e7c3970a451f263e486c2816311a405882950bb11f1e96c87c68f7f1efc49147c98d5e181a3dfc7bf12811f1e3268f3127a51efe18f89208f77030c89e418f831e233c083889680d70e0403547b581fa36d23d6cb4d0ba62d3a3d4c31912591e9e09c8cf48f370c141e045c58b8a2de23ccd3d917111e3607a81468f131e24520831512291e2618c8311124d190692d864115e91e1e5528c5a8eef044408c802e8c1706d430542e580720b923b2c59b16391d7e31c8aca8d6300a435847398476446a39ac3d31c31150607085408e4309a49ed471f82c22fba387c0c326d91c1e01993928e070f7c77e46eb87d61eb20a7c14f105d1b6e226882a8db3065c3fa46978c9e1a5a36bc1a305491b4602e93288d9f0f646fc46cd85864b7a365c33923d91af632191f68d63007497046978c5e37ba2bac5810ae91a4e25a8ac88d0f2eb45df84c71775) (q (ReplayFast.packedGroup 6 0x2e8410681df19aa3cb46ea8d431996373c6ed803f119d20967e88824922f183c4994825904a245a499c587081a0ffc009816304ee0a5c22448cf84f64d1a000c013023a15940008d2b0c0a4d8c121d29b0ab50006307811d0bc6058c1948587229e2c6432782ff0a5a0e042b282431c7209a42fa8f8126c601246648000848704742f181630652161c8a78b190c9e0bfc71c83ff0a5a17d41c08e07048638e4134827726c63744000c0011c39178e0b18587049e353a009c01307fe161a0bfc933119d04be08e83290aee4e5c70e823d1c71004e0b180130b0e04bc3fa802b0d6210242ca817f134e04e44cd40138b0e10243b28587081a0fec00985e3017d00060008cf68027102408e856500260dbc5e5473386222c12359cc03090a4732097c12f081a161a097c1630b0e04bc359866902fe1d944d387f5216a0dac3d346b3823a04bc2b2858726c63472097c669025e02422c7d243097504be2c38bfb0cd204bc8a7817e825f161c0b18bfb0fea04e408e864f025e0b1c0f0927901da20e2097c565023a161c0b18bfb0fea00748a7864f05fe04e40a49315045e038c28a844b0bea0e041948bef03c220e40bc91c712de26a46d08e1d1c7204bc11e86b301b24e6c399858e935304749cb857712f226a25fdc587023a2fec334876497f70dbc2b280bf0bc62f2e9b1855c979315a447049c398ca2fea4dcd0b51372189496a8c5a82c719a40b1499b87f613944cd416382c64a644e149ad884245024a2cb0f073d058e334816292032d3424688b291ff30742428c688b0b0b1c4a2416382c615dc60488ff062e24020b1c58502c526a64d4848518b9266e76990b48ecb26b4327899b0ec9270e2c28d8d0aee058a3b2c9c30ec9290e00d872093ef0c4c58045858cd2161400d8595179127a64fb8a43062627a2390d3cf0e42278a5e4d3cf0e4236342c189e8963334f408e89790b061e624abd2711795243e1a68b428b0b16542c241038c92040a2c2c90f0b0a160c4ab490f862e161418d8b1882c7058c487492b803624aa2c3cbc90b0d31464b183191205302618d895693ef0c4418b89f697ff31ec2ad49c7809a013c0d9458d989a06ca2c3c58d0b0e271a522c02f18b64a1a4fccbff181116364e3858d132127ae08789429237413c5878d16921f27ac189831b148a006c48d4163862e0c4418c89f90036243a08ec11d18a2058c5ff4c51823a31446044caf827632bc84d4c5198a204744e38587132130266048990986302f41bf4c098ade2632603c02b004221c25ffc5890aee2e325fec0b5017a105a556cbff0b1229b65568d8e82c7497c0b149c792fe16245954877a1c621da08ec669023926e600e8a6d0aca4bec29186250c3e347a4aac503238921c62b2879b98b6148a08ecbc902c6159408e879b10e242d497d86250c3e3464223487190e2047492489551372269a4aac11d02c62f241ff864d02762ff44e3816317fa26e408e801b1b1a4f3c4aa4bfd8aca40aa4e3c7f500561ac421891d6935331a42bb89c68f3729b40b1411d93722f240b1864f17fa26a485a86250c3e1e6c08e84468f37159497b879a93532ff4438c9b902ff05fc2bb8c071352124c4384c07890a46925fec163174226e45e489a707f62ff24d3cc07134e11e44d44c07890a11cc6188577136d2ff60b18bc907fe29b42b292f702761934291902b0c4a141476983bb17fa1fd460380ed1f8d2ff6326845f249e2ff2603cbfd00e62ecc6058c0697fb04ec84d902502e526a660485771351269e5fe8577134d317660e8577136931468a781629823043c6774c0fa5fa293a601cc0f08f2300a048c09116b211cc5a4411d81d604740278a6c9793193c9834ba18aca4bec29186250a0e2e82536c5650a5501ee03d852a903b141440e49c1880e0fdc05f49bb816e07824dcc59502c5267615f91351935058e0b189b91339245e3b28479122d26e60b185690b062632412c9c308f220924cdc485133630424d6c5690b06270c24289ac933b2e042bb898a933715dc4d547658eca270248bc9b90aee30ea467c91718a12096327856913751d962bb8c5c8aeb15d44ce85751792266a2f0c17502f2011c536432b884e18aa0b1ca7f104a1d946c88163065617842068d75249234ba195cd4f0c961594114850b0ab5058e53f8605104a29fc6c887650c9615946a782290ab6233c195862505f2058c2224d9194fe181453f88250eca193c7e883051b2208a46a74d918c9615942ad88cf0c4a0bd40a080eb0889362e5e68c6a9a2b3454224432b8c960caa6a7c3fb1a9d1d9653f88250eca362c3348012980f0bc40b482f88027004c6c7858317f72fec6034d8f934e11e44d44d8da79e258a009cc6508e612140094d8b8aca0dbc09d8cf5262e089c57a8d2380e20e7a3b2c82514fe0fec41287650452353c53f47658eca348c273856514fe20941b7855d0bc6353a6c4c04b04ed35d619280be8ecb1d94691864f0165351e17882f5064a408a3b2ca7f104a0dbc6a3921f0ec9359e04c89669a8f351c53f88250452353e20680be9a8f20941b78565243e4c5a697d19b1a5d34f64ca8583171134be4b1858314a934b622084290eee1122285c50d0a1534ae3128d298bae110a285c6250a162e82693c4290881349631284570ab1348e3348a7e9123123424488909a43189422c93169a3f) (ReplayFast.packedGroup 6 0x193c250866a93372b0c998443b8942000421d86350ca21e0c0098c091d1110ee21d889f094222640008eff1b7618d43288783133612241fe8a969337266c5a54dd3960a330454c4dbb9132227c21d80010c6a19443be87571b76374c6f3c4fd0b75374e2428b749b773bfc6dd8b4a9513482c52844a18cd22a2444c889f087612848bd8485239d128677f86690c9e0ffc591443b88761284658c635000244946e98aa693ef13fc2e992a2894319a44fb443b88762a2444f89f70002473c3d484a1002632c465ac489178932c60b186690c6a19443c1874f11ad12868e78635000232c221dc9f71512227c31a88990002193c21d84a1260e19440008cb5198237965aa8ddb89122cba65acb510eeb122459545bda09e13642168775161e4822250c6350cd2058c328877d0ef616f43ab8e9d14962d0c59f8b3b0eea456493682b9166a128465a45bd8cd21df43c1877b0eae19f43ba85bd1bb648f46dcca5b16de36e45c64ddb96e62e6c93d8b908eeb49cc8278b052522347221dca890c6a00046ed8b3914962cc43288b1b09fa0ae43be843b0ee9376e4fb8a89000218d43348dcd17122e146e9ccc10ca137367558f771b752a267e8889e93ef2a244838a89113e226400d8eff062612144fb4a899512227c8bd84851b6b3f448e74a899132227c77f864f164618d40008dcd0ca22a240b1877b0b7a12145298db516ed16f63be87571dfe041c2de8b4c9b9b18d49ee865109fa1df439f8dbb090a084c59b4dbb949a478c4c14db989fe10844a34db589fe251c2108b6695131ac43fa866a94fb0c4457c45b98b7229424eec7f5260d16f62de8b5480a301c402845e38bc629f423c8a809363045c4ee491784a61dda44fc89f122e473c2398d1691af26c418c88d714b5245e48b889f1132112422081190c4a241c294820b1535266e5a88ca116a9245e48b889f0002004c31a86510efa13f431a899b1511245e44c889f122d36b627e92630c39245e0008449120e18d408c80131b5a245c6a1c44104a62f324d8c903127a0fe449c499b85720c643ba91cf083e24c2480c2cd228d235e4b183f914ad227e44f88990c6a0004328877d0dbe235c48081d50c9e266c07f8115021e11cc62d8a4f245207ec2944901a49218d432887830e9e193c958924903aa266c08a810f12022aa246bc8990002492446b86350ca21df43ab873f136211cc27e9167069a2ccc2dd88c691af000444c9249169618d4328877d0e7e451c46b8a4c913f227c04849f793ee2812480cc5b0fea148c5a889830b320fe45a6489fa492226644c88b5113212345a78fd109022d7c44cc9011132227a480c48d0902226456a8fd115a522666a1848d1202226455449019202350e44c8d909a330c5c5274901890222647e888c7949e0c5c50048a594fe231a431c8a9090a22ba42fc86308f2217a44cc901114a350a449c893090a2262452c9011146240444782b90c6a00043278d191152229495a8485115e49cc45688bb08423db465a877d11661dd427e81631161346648086350002346433488b70ca21e0c33e923d1175346645784791fa222aa48bc2b91a312406249848d0c6a00043278db9122e293445292b5169219443c1874f23c62d2c0b1866912020fe45a849179b72124c24a84810c6a00046da86510f061d3c6dd8669122e3f4459049179fa2453c48b83f916b936ee7e88b589b6b18d40008db49b7312344c184811fa226126dacdb505723f445274db59b5a3f445ad4dad8ca21df427e92630ee936ae0278dba93e327c451c4da3a3ea28e26cbc3ff260d245e7e889169b2321f418b888e98ef47f463b4d8f853e28026c6c96d1acf361c05d41638b32058a54eca9d04ed350e42d8319111d34f608d811318b534be10d8a569a5708ec6ea4d25847638e25e1c3191785347e8f993c7040a278a544ca4f08e6293246bc207151117062e080ba820f2cc41d18b468203041c08088d69a3b1ccc52b4d19857a28f268bca4f19df0c6449848c5918a2dd23f5c0c30fd5290e5218906903b140440e4a978c9e2a5a2bcc6491a4915d62ba85788c8318cc32042e78c6e0b9a668c5a10a55040e2cc81028ff714343fd4c8781be40d2358c02b0d612efe0408bbe85db015479b4037806e0bb23f5c03f0fd5169e0e0933685cf15fc2d342e383760b9a0adc15b05c531f60668fa28d43056c3504c658aee3fba365c6450d9531762d092f693e30c5c4f845bb8b764cc2604cca124452296604848d09122292604c8a9092a2c7a5d0c495174124be4ff831b125d300e0108d6697f70dcc9854bcb9eda32843c14ba188fa22aa53fc489092a235a51fc3730ac527e65af89e588e62d3a4eec1d51335161e8cc8962800300044fc8a7f229e161a189c9dd13ca0c4c51f49dd862e277258cd22114ad29fe0008a7e960b2ad452d49b996060c4452a49b196b611cc5a549a9803627a24d3c5cd0ebd266e41c90dd035924ce63e8569190d245e45b848116c10ad60c4930484eb09d415a444382864d342158442919f30542c189b0904b10b426c90088bc712148fd440d94ae0c6449c416386de4c5428091d1020505560bd80eb02f104be6d0815519ed004e66889368003161c009812f000226e43348824825f183c2f1858707fe103408e864f05fe245c61980011cfe1024009816304d217d41c0812f1a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0604b8d95150110d6961843491b72a9446d48938a12224a6cac187021e06b21b2c36906c9364e5e6890c9a7b29ac4b34d0b8176341e0f590769503366c12e802e912732445854097822a025a1d8c3b1254d22063278881062e224c246849315012c2e2e388591615248e1d88e8f2026062c4914cf3805a42ca66dc25d18a9331e12889c099830e848414cb1a752336c8ad49af869a26ba3d4c00d00261ea48e989071962345c12b8cc108f245ea660d22308e6473c3348e89241a13f42e68cb5218e2a2265ac4cd27a132c68e98907145e047412b920d244618bc58d834d1b6931e6447849314a510fe1a6843e98d714246354a2f82c6284e48389ef84ae474a443c887062e1802448c5c9176d19064488a128727166c63c438588961902144c385051100de1c9803684cf06d413349bf884a2b124afd1671b2a320a4aec4fd2539102e39f840a90c3173c2fc47798ef215ec4af477992ba1624517440b869a26fa1e0c34d0a3d0ed61da9242826f4924483400da362193c006866b19a204da17cc13d078104de327800d0ef1009e04a9300801b00346608cc6801b0a8c65a864f026e00342948507060a2182006c137004e193c65a8529226a0c14205800c826f331c17c8027054632d46839135026d0be639082a3004e32d4658864f05f24ad4326830513de102e1928bce85f30be434b865119e6449217cc13b054e26742058d74826f14a4283861f0c4e014462d813705f1014604a811500a1341e0ea8d0b0a52316c08a8d069a170afc0c3810f026e3a9407e40278c9e19a40134d07835a06cc0c3809518b533ce3be8757252a20fc58c4cdb8b924ce242fc6010632217a663d223054632c46218f6c85f34bbc17c4861a26a4bbc006418f831e2182621c77d0eae4834911883f08191e763ce8c4319b52f1e3128d3d088d2ee65e38479091e2ee25e3ccc7178d2a8600e811b154133a609d8174998f11f461c4cc18a5234f468549e7843630723ddc31b0632279a26ec4dd017d1d8e3b187ba996b0a8c0b142359c0e387411a8e38954b12145524ba78a8a11ac850405999220162159c28b056529fe96981b2914b229453f848d174d32c62b2908f000132ae9888e069953176c9cf936308d61572565cc5b1595322e5fe8c4898cf3a6c919846698871e74674823519e52ede2848bb696170eac05f4a6d9916451a511cb41172a0e8c5b849a5934a15fc5f94275809a09d24e2c98912a312144c147b58c4e1ed248ac9150b61217e42f849309022542443c887092611e44414887910e120451149b38462334a49fca6d138a26f423789b29233316c85a4315927e0c5458548f591ea2462261c4c317e5306e6218c1b08de319a652c34d1d15016640a8059005d13565b2847316a90fc61f884d499473d6c5bf4c798bb62df6284913a941f2df45074933917224cc49f4c7195a20c7c57c4ac395860f3a630c4d90869308e2178f66982f02d405b85f097832d9456a831f15f923c65e088f118c12fae61185cd18490d9619c836509a923d647a8beb182d315e9688b5497d70d1c1a58bea91eb0d241a58be08adf15bc47a4b7d863624fa499c1cb16f915be499856f0af631e2604cf7318ad16fe31b85be954b123447b4a87950e12e23c3c3b520b1130e1a68c22851f2a9414787870986313a234d04508d12ebe210861c91af192463d85628cf3140c33c47cb8f9632a446b48798a1247f4663802e90e72b3c43c848f10e52eae54b89a0959f125424889c49453176c651939e93cb176c5cf49b198fe158a4abce0d1c5608dc68345438a8614c42998e688a8738842978e28874f150c76483a6922b3b642a290a0823f00ac010811e91fb09bc5144687975e1a1c48a8bc691c303240e848d78f96329221bc6250c42255a096c0db00f904ae0968c3518e21334095412d886e04b4095489981be105a431ce691c5214cc73947e38c9a04ec65545c19882120447e45bd892a11f447044a1a1ce31ec635443b90c6124c2468b4882c710ec56f843b13e210ec6d185c1113210ec0b183fd0fc5058e21d84a111ae22642de81630fc72b3c2448ad28b7b10ec4f285c111ae00043f186510efa1d5c2de89b122d1279633485c093632b441d18ad691af226421d8ad308e62b52250c0010876226446b8adb1b4627c4250862f15c9235e56d8ad115ca18bc6e64899913210ec2e08da30c9e3bfc4d845c18876226451c91f515b212145698eff08f22b5221dc5c108764a5228cc73f0e2e14643bac617087d17062e0843b24191d3e0c593408b8310ec31a889900021d3c5c9877503aa235c4b68a5901fe194415c877d0f061b7c33e82cf03f6170246bc43b11ae22645cb8eff169e1d3c5c986350002279432887830cfa1224594816324ba2e2a4f2c43b1132235c77f8b4f167a2e0c1a6843b0c6a000452c86510efa1cfc4dfcbab1b251dd621d88990eea235e21d8b5f08f22de444c864f1362279244fcd0b277e0834004474f8cd210ec44c874f0eeb3bfc9138b4e8e9f10ec5af8669087611e45bc44a18ca21df43ab8de6887710ec2508cb08877227c250800108763f443ba86350ca21e0c3a788d7196a473a46bd14f11ad1dd644f843b094200046048fd10c6a19446dd877524e6374a3bac6350ca21dec3ba89bf19822e448a78dda8eeb36e48a787749b772d446608b549813) (ReplayFast.packedGroup 6 0x3544019807f01be373c0608d9518fa1cec70e81b71b3203cc6cb83c51c4612cc1858f189b2f02240ca91169b2b02d41ed83d71c42388c8bf84b307ea3b92011c4fd004516862d093068f1704743c54ac58762006a545c647258d25a628d81fb0ed9227e105820d159521ee2ad855f07de461a21dc277012a10ea1d6c211055e381217bc87b116d072e0e588b2850f311c17b40d7913e035c4b68ca701da026c143893d075a4cc465c830d21d10a1e05d82871bfa312244fc61f0a52035c4b68ca701da026c49e83ad0326035c4b68ca701da24f497d86531bfa32a433540d79b2e035c0d1889f01e24d3c27b8503259e043c96684e51bfa044c8158d950ca60e5c56280b2913f25a42818d8108c3095401740d79b2e095c54584f71bfa19ac04d81b11b2e227c6fe85030cce29847038d6701e603ec07c80d70c56191432a817708c1365e7068e091b2e385c70c859f1acd385e70487df1c1a382404d8e169b2f38346cb8e091ace386604d893d1c2f491c4614e099c1a075497d933107be1824704866a9c1b13dc9474e098b4648c2703c93d1acd37f63328d96950f18ec26292688eeb4c1c2d08a868e37147438d87749bf318e42e6925097ef2fdc01887988863118c2328431027d37d622683830db61c1437a849a945b12cc5164df18d220c5c83640fd8c4a189c07e405f8c62017c5e84d8b893e138a18dc31b011133c64e3820e99cf046c5e64a218c862882654c24f07e931be2e48b0c98d7108c266903c976f00048ec4a7b80024412159cff9056529566268906940f083463749d398e229ea49ec20d041600ba479ca4717ad091e72388f3048e08fc70b48f399e208f467340d181a230ca468d0b50a0a140c5eb45318bee14c411e89d28af315e49e38a550406281a0e5c93903962dda43dc93d03962dea1d7c3af0891160652c8207131d0ebe1d781630c9e11042148425022e046c18286cd044e2ae21d7c50911a2192c1d782bf065616041ff821e8b030ebc28488d10cd2487492943af91a24e7c92283af0c9614242c088f30656087a2c0c4410c96109c2128ca90b010ebe28485db273e3a3c1d7887b19523abc635859b176d31ae84a8c6a9953142412a8ca890f74e7c1d785090bb63a3c43d87fb19530a046c54bb78c4210945db48d18a12176c9cf93630062431c235929b0ac5087e2cd821f0c9632a20bfc8d102fe31026adc2110cd237c46f785a120550a0e70e8cf71ca2356c1418e568f9740fc3e54df180364be26f7c665260d37ae27890129bb715b427d853888b7116c22b81ec9ba709bc1084cb18efa1dec3938e9d196115162a291109aef04846bb486f82f202744374dcd8cd2104a671c45d21b9302635586ff08aa0f64671815691a305fc604487d91a221f260bcc1703c5234614f88b68b6b23442da497992f226526ddc9851b1f363c5b04db9817a3e626cdccb917ad365696692309a3f195c2954d1580aa016c67d4d0b87ba0f6c73245f187ca17c2366c6210d99330671083d91c492c3608e8e9e9617003c2084aaba77e2a864f28440951700ac04d83ad19012a1e5e3852285f3189428282f88fbf4c543ef802e85f3193462382f9005d1f1e09e89cb0f8e08b24f2c6251b022f324e5c64d13c9218694483608d3315c443043f18b9e1a621dbc3b707e210d21fbc56513920fdc4e54a81831633047e2487b8c963abc6ac402380463da23b6c88b01750bce975876d02820bca434cac3082108261048869040e21ea514c57d242928562b390d30b9e49ba4f2c2c32641257e65c83be8adf15bc4af43438a120dcc1d783428d9b189431486cc933f0d2c5394969875e4cc245fcd271a29229676c83ce90ff2aac8b98a8a90e72fd41a68c2490d7109c5434209841221aa3f0cc910ab5175e09d8fb915ea089c2ec45b18c5e2c32250c2bf094116069cf8ed913c915e628a8d1e8aeb192c853836f0236175c2af8227153510ee12a8434880f184486743f782760eae1b78fb9246e10b47b085788503025455042419d0238c2058c7c706ce02c2063c629026101e622088bf089100c60b1824104ae28bc120809b04d201e42fa81950c9e145419483ff080e1fdc2c086090c1e02ec7da936305fe0eac6648d631caa389c72180310502031a1d5cf810175090603c81630c9e14541ff82410aca1f842ba4241945e058c03c84030c9e0ffc203872110fe183c30283ab060601f467f8e430c9e0c0c28a82111c12090443992968757366c201840707ee0ffc1d58b0b08760de431285b10fd311043f4487f8c1201e23f0c509145116c61d89255243d10ee2e38859189a365404b88148757176c9cf8a8110b20eac6264079945e145421d807909ee25b44458d0a80f328bc03c9249142901e6157843b0c9e145403c830307fa2a5c2d8887f133e2294244928d1c851de64b483170ef101e621d83fd133e145432785b1145e0abc17f82111c8638240ea8de3080a0ff40a48195012e13c403c8e6f19fe1f847ae942e942b145421d83fd152e125423e8fd1256628526dac8550b0d0fc61f885c691030ebc017443b82c628bc6da8881110e07ec21d8fd10892180492588e4910f02ec1288c48910322046da8fd1110d22064408db5945e49240b18db504ae368a6daca2f2492248a6d1d1df15771214552cabb14a5248e4b0848515510ec61d886251245)) (q (ReplayFast.packedGroup 6 0xe040a5800707be0054043845f882e0f0c89c826908bd022e0328015011638c4670408b800e0f7c70f871f002a38c4030ce27070235440a5870f0d021a340438df70a2e01841e1808b023f30a470a4061882e1ea42fa8592800f047c6a88015000e1b340308087000e01d438f839f07c2047c6a88ce51c3e06540d48dcf05ca239c71246cd81d6477208fc0611c4e021c00380750e3e339470f8e23066a0e040a580c3078a44e46cf82690a2a145c4704061810e001c03a8ce51c3e388c19a871f0702052c1cb8e2107a601846a8870f078a050c33f844b089a1bc47128d8b07490186711871f072e38841e98e1f010e001c03a8ce500720154041838100c206540d481a71b9e36f4064902905ca06d433f8e250e760f8c13c80be80c3012c00a8f8f000f388c38f83810296021c6cc811f072e0e747108ce508a201840a188031aa21c1414b8edb0786181c4698dbd093e001a08fce231c3e1c7c1c08e27023e012c023804f1aa233946fb8ce10a2e367208fcd990e3e0054366844b089e11447128e2107c60e64475811f204a05e208fc11f01663b3c1bf48eb99ca388c70f8015029606543f58d510352069c0bc80b31dae49d432c46cd9b32388c70f871f0702052c36683991c42200c38087050d1a3b6c3038dbd11d606540d181a71b9e354401f80c51a2123ae0a5871f07020e6471088030e0a3b6c3038dbd1c3e23ac1e183c51ba23542475c71f0702234c24f82a48d9b36647118e1f0e3e0e0400a814b19ca00e403088d50cfe1aac30386cc91ab33940a5806d0e1e332467088d51aa1018670f80390e3e0e040a581950fd635440d481a71b9e36f4030902891cf11742734895852e354238fc01516461c7c04386651d851c7e32780871c4a1c7c332889511c7247c67248958896389470f814b010e00e41c888951b9e21a40d4932e912b13b487d90288e3f193c70f88951b9e199438f48959dbe46046728d990722113c590471f9c3e052c04384ed1bea388476c8e23066a0f547588ce500720e4406480690d0e19fc24f86f1074a0f0c7fd46cda38e36f21f6c44b089e0ddc1f68e248bb3181c6cc4015810e005470f85d91c460cd43668ffb25263894710843902960e0c2268327164226fc6e746cd9c3e17647118335002a10e40a5808707021b3408b82971aa200fc1e2834f0de61bf437f86890e1e33941cc871f1c4223ac6cc46cda18e3f44366486f91de36623f9ce210edf0e646724739889a3882366c14b09c6237471245d9802a0f7c86392ed0881085e2fa85b31c42021c05f821704f238a42a183db1df5153e9dc849884870e2c0a1415f8c0e36f20a1d3b70e1d005600a81170872052c0438d271c3e3f4422090c70c421894314814307020fcc2a78399072e4a046728243007217640af8ee31fb2373c7128c0509da40a434286f5145e12722ecc14b1b3217640bc8ed10dae38946de844f0c0e1ad439186cc8a9f349c70f80151fa2431c0a183f30702110408b843902963884199854f1b32176422884e31c4a302438e86cd945e12622a7c14b02be373c19384e11c49050e8008e2107062c8422687f2802b153c6e7814b1c3e110486386210c4a18a421280f10d9a050c6cc8739002a3394023839d07321e6c71386591c42157c22888e31792239a00ac381078610e401c90290cfe1a043558677069e00543b7844f0fe7138c7124739829645b466f8e210f864daa2a7cfd1230236640a590c71da21b5c7128dbd089e181c35681df112a1ae40ca83110301052e04381490296373c0f1814b09ee373a136c26904da356c6fb41599f1a373a0a5c149010e057467281591b32052c7a58d7a82b3153c0ac8d7a80fb021c03e454f82ba339404380748a8b067439c8d7a881f066424f8299854a36f2043c0c101aa036c6a88ce500663824043829900d1021e06d8ce5010e0a661c88e1e810f1a043468d951c52036c67280d51aa200cc06f8dcf0182021c0dd81b9036a06dc7128e1d1b7a366414c80f30f7a365c71183c51c3d021e34286c51c12037c6e780d51aa203040438d7b033a0732043c6810d1a19fc37f8d951c52036c67280d51aa200cc06f8dcf01c238540608545081e388470f86db1c4a1ce40438fc104d2153a39cc195033217ce9d68dbc8aa7333c6de454f8be637da207cd951c52036c06f80e1016e0ce439c8ed9218236cc77093450a9e332496789a110de154c22c840f175619bc00647398672365471484010fe51516340868d01b6339406a8d5101c2385471187391c4215141cb8cc91c3e0f148318d9d011609a428a88e19b5637da2a2ce230e72151471047398cfe1bfc6ca8e2901b6339402a80d51aa201fc06f8dcf01c238541e9880326de31f4226852d1c3a389430290108a8b388c34286c50d021a347048d951c52036c67280df1b9e03546a880e11c2a1ce42a284eb11c11ce639c86031c3e381c59545459b2a38a406d80df0a8a154e6e7886f133211742768e248a8b44442a28b210aa619644cc84791341382606d8ce501be05746e74e07853e418a6cace1f01c2385413f80db19ca015406a8d51006601fc06f8dcf01820e44814867f1b2a38941ee81bb0e75365606080db01aa354406f8dcf1c3e3394019839120521a14362815d1b2a36f40cc81b503993656340868d0cfe387c0708e1504fe036c672805501aa) (ReplayFast.packedGroup 6 0x238a044c129007e388400a80891b7a03a40908ce5008e04947e884410c4218a4a0d41219b9e387c00a800709d6052c032807502f21a14362860b1f963542074c00701d213d471240e9811236f400384eb0296021c22789410d6a3b6c3918685092e10e40548f7919c902a600a814b0e1e47746a8408980ae0224712844f038a02a400a86d7218e04840b58ce5093e00fc710808707c202fc0928279000e13ac0258d5100fe030c51d83dd052638a2054c0891c4a113c094803f1c42387c00a800709d6052c0438dcf015233940bc80750d0a1bd424b843902410226094803f1c42005404390530882048404481790153011c9ac408989e6001a03ac039205100fe70f8015000e13ac0a58383007e10e422080f100ea366422893710e3a1bfc3558c091006181c71285531c4501d6003803f088203c48638fd10872387c1c1801509d6052c04391812466373c6de814102c2339401c80c900d21a0434286770d8a1f0430583c3112900fe00a803f1aa201d43668d9880eb01d40038e1f0706114404483fd164102260948357000e13c4232403f80ea387c1c18357002a001c275814b07fa00fc6cc84511642119426c84f3054a373c0448dbc807f01d4042803f079d01d670f8383002a052c04382971aa201d471183c5015236646e48ce50fd61c3c121867f08961bc48c08735081e373a054c0751c460f4c0438015052e354470f83c50706052c228901d11a61c1424f8edb0c0e0a6203ac087002a0a5c6a88357000e13ac0a5803f1b32114403a8cc109e6373c2f980898f92182a01fce1f07060054003814b1b923394387867f0dfe1b6c71284f30f7a373c2a2803e80eb005470f8383000e13ac0a58451203a1c1476d86f50c0e126c6de87a901da38c2030ce2707c2152200ace1f002a35440d48dcf034e36f40da8007032a13ac0a5806119ca00e406481cf0d861a0c1c8806880c300546a881a71b7a012c0ca8007010e01841f0839900ee05846cc8cf901d213ac1e68e2309e23894251844f07aa169a030ce1f002a35440d38dbd0096001c0438e21070601841e683fd1c4601dc27881611c4a12ec232844d1439018670f80151aa206a46e781a71b7a06d40258195000e4464275814b1c2a03340e786c31e9a1b6c0304015802a387a029ce2904fe385200ac015018603140ac8ce4802b065404380151b3201d4029803f9b7a00fc00384eb02960e4405987eb0e1e0f0c711868507be1b143058dcf09e63cac8c0864d19d64c14235846280eb00546cc8195000e021c0d18dcf00ea3394172806189e23892029c07519c9005601f8195000e13ac0a58015089611442278e211c4a014c0d18dcf070e1b04346808907860f148bf8e2280a736f4003803f032a13ac0a5805301121a2c34886b70d8a06041c38dcf03aa38d2029c03f032a0f14711941309e63b646728dcf0702211a00ac03f032a052c03087050d2200540448e2107860f14711846b093e02a46de81bd00a502a61f08195000e021c8bf81a31c4a373c33482e50ede1052030c195000e13ac0a58edb0d8a181c1c38dbd0346373a00ac33307060d7c1ad88030a5a0f6c71193ff1c51001e0a580870e3e0e0470f800700c2065400a83c3079a354401f80b319ca0e6403a8e211b32114405480890d1e1a2c3578c090c0e38946d78dbc81531c7c0a5838100c2065400a83c3000e0f346a88e1f007e02cc67283991c42021c03a8d9908a202a4062919f1b9e1c140d18edb02bd02ce38780c3206100560308195000e0f7c38f83810296021c20b819f1aa200541ce860d19ca38541368784802b001c1ef8087082e067c6a880610e3e00540598dcf03463e341ef8087082e19943078dbd0702052c672839f19921c3c235893f0cfe112c093845d0d561762059ce1f0e3e001c03083df010e105c0cf82891c420ccc71381950702052c1cf866500ea366422881b7016611946d78dbd0c0e1ab435a86b90e124dec870849f1c52170c94440b3810e005403a8d99036e388422880471c3e0ccc02d819f1aa2031401f807f00c2001c38f8381029602cc49f810f042e07947fe80e91b7a0bac18d41e583ca07f448c82151bed0a260e48195073233941728e2522fe06ba10bc5e310fd067e2fa8061000e387c38f90bb0352069c1348dcf0c12183c6de81b51c4e181470a80811c52033413f87c505121fca030c007010e01841e6829680c3001c70f871f0702021c6a8806119ca0e741cc80751c4e38846cc84511e9605ac6e782171bee145c1fb83ff19a219943d4819f12a50fde6fb85170666354401f83df010e105c1e183510de61bfc870835f1c5214b42f6421780c2339404380151e961c7c1cc8e2100ea3664228839d1c4e011c10b83f7130a2ab421b8c4b0afe15cc61f914f183510de2a886590c3e148c5ae856d16b50fde9a28cf50a460fdc4e48e7d086e31da18dc1b71c42052c7128c0909da1afc0e8421780c2339438f839d07323884043801500ea36642288e27000e0f7c1c0821707fe20bc5eb40619aa2001c1ef808700c20c6c304841686371c7c1c0814b0e1e1a0434680c31c3e00fc1e1831b2271022e2fa860d0c063854714827f1e71018638f8d51000e0f7c70f808b0b26018438f83810296001c1ef8015010e117c1ff88d11d01164e38f8065000e3324670859307fe23446e945938e3e))) (q (q (ReplayFast.packedGroup 6 0x2b604380b3004202b493540b39c3e12bc1f480071af6017c6de80e7007635440a58087013e06547f6869f0d6e030c6e780b3077a1ac49a0849f030602940de81bf0d42366470e8ce5201a3f3a061c0071af6017c6de80e702963fb435180c28167021c056c25102a5017e01d8d510742021c1e6805f1c4a02b40ca8dd119ca00fc0648fe11b9d02b60598007216e021c01d8d5100be38941e683df074235ec63980ad1ba230cc672803f1c3e1ea4065843d129a38543338665224d02b6043803b1aa2017c71283cd07be0e840d28dcf015a0eec0758ce5019200fa075c251019d02b627680071af6052c19883391c3e388421e8383089a02b2059c0870076354402f8e25079a0f7c0038d7b02961eac23583b9034a387c71083311b9e10f41c1832680bf0f342598a2d030a00ac010819304ae028201dc0071af6021401d805f1b9e03140ce80b31c4a03ac6de8e1f087a4fb46cc8a2709d636ba075c05f1b9e001c6bd819d01861a8c07740c38d8603aa02fc0071af603e467280c300be03b46de405f81f233940a580fb1c420e2c38786850dea1a0433b867f0dfe0e840908e25000e35ec2598ed11c3e112c21e8333233e392424c835307b615a402f40fb874203e40908e2519ca001c07d8dbd096613cc7718177190d03ee06180071af603b60cd80ec81f3001c6bd814b026a0ce470f843d07323acc084811f0896366407c8dbd1b6e1b2430340f99dd2214c07c825b032503e619c83e71dc2430476c8029003a03ec07c846710f21bba09ace1f1c42057c03b8d9908a2001c6bd80e502960e0c09281351c4a05648cf8ec51c4e0f6c3018e2880ef001c6bd814b010e059403b801d0282387c85393c882bf38840038d7b02960e041ce8e1f1c4e10f40ac8d9902ca057c712844d0db61c043828f210dea36dc24c8dbd023a4bd20afc165190d056671080071af6052c04380e508a2049471281351c9231fc2a141358e023c840d08fec824b053c76e86da823f059403e40b3874204840038d7b0076052c04380c5037606742769015039e0f0c3618e1f1e9a1b6c7108399016504260038d7b010e02cc70f843d07860ce41f38ee121823b640a5842d0212389444e811f083213ac27b8d091b9d048667280c3007d047e71280071af6387c21e90a7080619942ca88c111e2426c0188ba9181a0e442768ce502ca373a084c49f000e35ec0a5845d096636646de81bd0ce502ce1f3834480cf001c6bd8087079a371c23590b700ce0e5c1cc8e1f1c4e40ac672843d0196385413a8df719ae145c4d54067879a0f9c6e693b4807f388c0038d7b19ca00d40a5808707be00fc0338413070201a433f86850dfe1aac38586f5029e36641ef808708260e0420b80071af6387c468843d0db63884587846b05d242dc71385b30bea052c043902304f2177c71483dd0baa14b49ae844b0eca1262033c0071af600d40a5808707860f346a88e1f072202cc0ca819d03c2373a01fc0071af6339401a814b007e0f0c1e68d511c3e0e440d080b2807f13ac1ef84c1000e35ec67280350296021c08480670cfe1a1437f86ab0dea053c6cc8e1f072210f436d8497093a38842258b0f08d60ce4821935d1c4e142408e90dd192200fa084cce509d6001c6bd80350296387c2248391087a01a433f86850dfe1bd436d8497093a38842258b0f0672400482184091c4e40ac2c488ce81e3001c6bd80e5033a00ec0a5932d0d5a3b6c7908df1021103be0038d7b032e039c0a58fed1c3d03ae04383df023e001c6bd80e7036a1aec0c1849f010e31cc0778e29029603340e784eb1c3e001c6bd80e707be052c0758fed09da1a7c71286ff09c23b8c2258e2107b6467a077c14b051a03a470a40eb800e35ec0758ce5019203b60ad8e1e81d7001c6cc8d7b01ce052c70f8fed0d3e1aac9ca86071c42112ca0940e9819a0732054c0071af6039c0a580899c3e018636d92851fd900fe98284b906fe410c310855a802b30cc3d44007807e388470f801507c2001c0308fd108821884314842928360d648218ce5070200e446a406180c236640758e1f002a372467283910151001e01f8e2107c201846cc8e1f002a001c275814b0d0a1bd404480e906ee112c7e88dc919ca0e4424d80ed1c4e047451740ed9c3e00540308d99000e00fc71083771fa23724672839106f203ac29f8e310cd214a454b40e9807e388400a833b088220ba044c6810cee00fc7108e1f002a001c043838107320ff4204839719ca0a5c713866700723544044833106720da471183c517da0d42044c03f1c420e5c71380070cce0ff41cc80611b3203ac70f8015011218a431186270cde37dc67085270f52145c4e64089807e38841cc8ce5010e005400383fd052e354406180550d0a1b1433f83e100c23664275814b09ee373c3058dbd246641542ff827901d238940448135096a388a074c45d19c640dc3258d46811301846cc80070bfe005482a9233007e38841cb839907fa12dc12d894480c300fc7108e1f002a001c275814b010e022401580ef01e203b46de806101d2339401c812111aa19fc34286ab0d8a181c4a083ed1c4a0ff427982971b9e182c6a8412187c20e5c2a440e9800e0224078802b025200fc71083e107323acc77084f108cd018607880ef005600fc7108e1f07020e3c03040899c3e021c04483810722) (ReplayFast.packedGroup 6 0x465c224904f1aa22174919819b1b79006670f80150732021c0208fb51bee017c0038d7b01ca015c21e803b1c460cd4021800b1b9e020c0a583c500a60d5403280190ce219d436e86ad0d4a053c0868e25040e0112032c03b1c460cd41e280071af610f4021805306aa03940058dcf029608040ff810d0d3e1a9c35586dd029e022c7628e2480a7001c6bd80e500ae10f401d8e23066a010c0058dcf0106052c37d86f30df21b74355866d0d4a053c0868e2503fa01160458ec4808300fc0038d7b1c3e10f401d8e23066a010c00a83990016373c713838f20be35441e2834f0de61aac0a790251c4900fe0038d7b1c3e10f401d8e23066a010c00a839907c2002c6e7814b010e065401f816503aa36647fd80e50786042c1e786a91e7a1bf4713838f069d00fe00a839900f900560058dcf0076388c0038d7b029638841e9803f008200540ca804502ca387c03b8449087a467c1ce88cd0e02389c9a28f2111b23fb408e80e31f9d01167108ce50716001c6bd8015008200ec7118e210016373c0a581431006354438486892366032c8208e14802b010401f8e210016373c01d8e23000e35ec0a5801509d613cc712804500a60594672838b10061c1470f86f521d9014e01d8e23000e35ec0a5814525ea429c8278dbd0946063a022c00b1b9e021c0ed800b1b9e00542798e25008200fc710803b1c46052c043816502763394121838b1aa22c841fe8c3301450056020800b1b9e00fc01d8e231c420cdc0038d7b0296021c0ee8ce5006a090c1c58d5110060c2438286771c3e1bd43db843d0786005424c4041889638842268e25229a002c27a8dce807f38846cc84511b32388401f8e25000e35ec0928e1e807f388401d8e231b32014c02286ad1e42200c1c0803f000e35ec072814b010e3ed46fb804100ca065481c4065801640946e7406386164bba022cd99000e35ec0a5804480a7001c6bd814b0e0a3b6c022d15f0c0e4ec41688dbd2102387201fcd991c4200ec71180071af6052c672803510de455440187050e123b6c344806325e1002e70f803b1c460cd40038d7b087a002c0298dbd00ca020c1ea81bb007e015467280750112011424f92331e32112404f838f1c4e07246eb81b2813f002c276803b0296021c59088bd064e2e8c95f8e210cce2ea40b186690cf22a5a032c03b1c46020c70f800b07aa06ec01f805519ca001c6bd843d066a052c1c08399064e3882022c03b1c46020c70f800b07aa06ec01f805519ca001c6bd843d09da052c032871d013e0e040228496813f019438e80071af600ec711800b1c3e014c6de808307aa06ec01f805519ca10f427683350296021c03a808905c6125c39883830e1a38841d2806187c20f0c0304089898200ec225844d21ba38841f0900106fa0cec87384b701b9019601d8e230106387c00583d5037600fc02a8ce5066a021c37f86f10e5e1b6c1d282e31c420f0c02283e100c333e47fd405381ce065c25183631b061b62022c3990e7100fe01f827900161ce404383e1017d00fe053803f19ca01146728e1f0392001c6bd814b02f610f41c88449117901160038d7b1c3e010c005814b070201a434286f509da43b201fc03b1c46387c19a800b000e35ec0a5803f07020e645d88e20807f00fc6cc80531c2a09e470f800b098200ec0038d7b00c2039c6de80450ee63c64710905707062c82030c03f1b32014c70a82791c3e002c0038d7b02961dcc7108061000e35ec0ca819d0d8e3542029c08704fa09fc70e8fd91c5100fe70f80071af6002c996805319ca03c46a8905f000e35ec072803b1c460f540a58381073200fc71040539db61a1435786c3014e001c6bd8e1f0086002c0dd814b010e01940348f2922aa0e0471383e100a6106427581d080a718343018052808b021c13c80bf07ca38a4142830b1c39002e712803b1c46002c1eb80451c5101d60038d7b087a072401d8e23029636640ba80e5232e027c6a8400b801638a47128045810e31fa005ce1f0112387414281b90076388c04180071af6052c21e805519ca0114005805b1c42027c6a8807508920e6440c409f878a3432022c03b1c46020c0448e1d03720a1402a8ce5000e35ec02280751aa203141e28cb70d2901d61c0905e808b00ec7118083011238740dc828500aa33940038d7b087a011406280cd1aa238546eb8e2700ea1bcc37f85eb1c420e6475f8df70a5611245d240758076388c19a80071af610f40218353069e145c1e182751bed011601d8e23010606e4142805519ca0cd40038d7b087a010c0a58f4f20fa1bdc35f834f07860f146a880451ba2065407491191c29015602a839101923c5403a40899c4a021c1f18c0a80cf039c6de405fa0be354201fc15708aa1ad4384901c8077387c01f819500ce0ce41f3805f1b7a028471281c1000e35ec073803b1aa2052c7f6869f0d6e060c24f83cd077100fe01d8d51007e0114043808880cf00ec6a8803f008a021c0338089879a027a033c0a11c4a38840038d7b00be36f4073814b032a022201fc0a11c4a017c6de803b1aa20e84672803f019638541e6806704ea38841c580a3032a02a2051c44d000e35ec0a587a91c3e10f42a786da814300ec6a883cd07d2001c6bd805f1b7a039c01d8d510296021c70f80ad014602840678195004233947f6815b07721a7c052849f2009)) (q (ReplayFast.packedGroup 6 0x57e18c8964814b029414141538ace15ac59540cf819e057c09b815f1556033c0af9249002648340a9800124462f2c3348e8882bf054c334800113f22a4466284d482b70c5c4ad415382a602420abc42b085224f444b414b964a123c0a54153819e290c0a7c449022e474c1298d2c819f4adc0a78001019e2aac220862902a612044634153911e0c5c4468883110a228c0378f6c819f054c2e0814f02c603b45ad89b90902033a0a9c153116a12045af415382ae13f400081531eda1df43ab93a482b3480c037415789fa4adc000815711ca05641d78d1b0d2e3db45db877b1b5a0b24300415990be055e27e92b7000219a495586511d5a1dec6d682c914b5054e45d848116c9053e86392b682974454592414394b200048a3413fa5f633ca09cc11d0ca104d63a48dda824f223c103886c824b095c8ef41218922122c5a440fb813a2154436402581f60092021c01d0085047e2d98a7a821b10941a1410b85863eea084c3e9076901762b8805c82070b4401840fd8a1a33b2051c631014503ee6f583b0800b179400240f98a1a26c207bc9150b5d03ce217846881e3143c1b240ef89f60d3478f40ed823a3db2075c4ff228903a614f899481cf21f443640e598f621ea071c57f040e147c8a482ce81bb0b5c373873c81a31104224842904ba1dda062ca9f1526031453c40cf857e01bc476400b8b46002a064cf0f24ad03169d38a588187167c2d040b38c4218a421582f2815b08e464a40a99a9a355c11b8c9e814f0afc2ab40a59ca20e2c67b40a38c6e18f462740a19a4a33da043c64d010d027e2a18866811719a403a8ac5120d02260fb89cf1462080c55b404184120102043c2f119360c1203ec60925f501de129802e80eb093c4e0406d849e30b2011c5cd0045019e26f9108804b035c0b182bf004a212a032ca5900022c6a030c0d7154d017e10d8006807f00fc4ec40579a0208ec7224053a6663402022ca63028203dc22240198af22a9c022905b0032414418b804d18ea1844954851a809b0a7c4b140458af22a9c828905b13c601145548615087a479450840458422416c55390510af2161c09b82af060a37fc43e89e3090218544188d8e8083222444d820310e900663bc905a802f00644e5852b002e301c49e864d03d640ac1328ef11ead005e022801519fe0064081852b000e0b4428a83811efe358c8158e5f00661c1c47e8d9d0cfe1a047218e6d1e5e19dc13d8221043a005c1a883c311a22c3c2f68040808b011409d8019002a33244e5804d18ba0bbc1458d4e809b011400c80151992013400f802d262a0a1c791828b01c2408a026c019020614ac026820d05f2148a026c019002a0abc66440458032193497b82f48033453c89a40158a56005400c404380522eea020cec910c500fe2e785cd13a100561cc801480771e2c54c4037936a279c57440158052012406d8f2d02722ed2005d3450c8a002c00a9033027a00da00ac0150a560066024879a802b0e7c005d3450c8a0d9c0058015113a049c21680f3003204fc29580f3127a07b467889068033002c00a8645113a049c07983670cce4d1416d916f0a061f7c52140158032005201bc13905f90066815800b06ce4d14333803b057e006409e82df061e064401b8d1e80774d1417e902b00160d9c9a286671a3e148c3138ed323ce04e401bc93d003500667698522802b474c295800b002a148c3128ed30a0e0d8478c82b0802b002c9a282fd0a463b4c78c92a080170dac33384e508ae19149a2800b05f614ac22d845d06ce005480186d126ce03f42c2818923a5005622b864506de4d1400582fb106e14ac22d845d06ce0dac4fa86650cce112c24f814907021f3c8158627002a083c565826901c627ac8128173238e0b1493c9341097a25bc1e184010e0600644bc80371a8a34cc64c80c9132d00de3b180371a0500666148018806f33341338cbe8033325c12387af22721efc0cc8cbd197608f46614015809e01340b9902511320ac46d783ce801714ac333902b00160834521400b8cca14ac815836b13ea199c00580150ffe43d406b86b11dca105a00ac52b0016191422b85230c4e117433391d7113e250c2c291d2801714ac22d820e800f387c01f8381000e35ec00c8ce5006a00540058dcf02960e5c01b86810e1e01b446a8d512082332201bc0071af610f40a5801919ca00ec7118335002a00fc01a8381072e389c01b8df70016373c04386771e420d3c1e183c51aa230cc0ca81a500ce3fb201fc01919ca387c1c8803f1c3e00540058dcf0076388c0038d7b0296021c853843d117a01041e183c51aa23fec1e1866703aa2ea406887a8808300fc0a58007214e35ec70f843d117a00640bb81390076388c0208e2507aa0cd467280350016373c1a786f30dfa1bc434483a505b21c3c24f8dbd1a1e3542020c03f1c3e00646728015000e35ec0a5845d08ae05dc222843d072222f201fc00b1b9e010401f8e2509e64532020ce1f00320e44672403f807e001c6bd801919ca00d40058dcf029601048d9870f0196354470a90411e7a2352020cb210076388c1ea8041002a00fc1bb802b1c3e0cd40058dcf029619fc37883a505b2127c2668dbd03221a1c0ea88ca808300540438060807f0f8400a4019802a0e641f0800b1b9e00ec0038d7b0296387c21e803f003236640b281dd202e) (q (ReplayFast.packedGroup 6 0x3da10bc2bf064a08a464d420f8cd2047410780cf027218c43198f6d17721acc68d8c450b36176c3fd8d2c841f3f4408e81390c623db43278a6f11b623fc09d859b0755015624688a28007000c02a4209800631f2101c00305d90806001869c83ff000c39d41fd80063d3a07bc0030d35032632582bf05e20c7408e8501055e03242cc8e430ab631bc07440c9857e455c6bc85010c9603dc29291af0ab6348406440f7a52e192c15782bf05e20c748ab8d790a0203dc75080e91c7a0e0c71d40e9973603a450840f788b203dc06741f7a52e46ec2a68bb30f8505361a68207029a186430d851d0e8a10fa0f7cb89121e2d520f6d0e506de1e9c63d41e586820d244cf41dd8b46148c30f865883b7060462a41d18c9246ba0e6caed00be26f20e2ce6f0a6639920d5c665035607145a841ab8cca10b432381ab06de16748048ecf09be0b842ae8293200d06ae3328b51085a002c0de81ab15f6130484c91ce838b10b40058fb91e1213040d5cb4b16aa0b9c5a640dda0c2086c06e4199a17a472a0a8c56d184d04ae2b9846c81db27dc93b874a81070a3c7198b8e80071f6c74a812b101e020c001877d0eae205c85181ab1015000e001815101da205a0a8c7db1d2a000c0cc8162825719a4402812b0f66071400181510f4212140678eff0ff90716001819d0faa06ae3ed81998622095c3f841518926000e00187b302570c643ed40039026199c0014081820a2d22001c0031d2a1f6a03fc64323d5018e1ef8703079a03542d28412800707740f78003266249540ed81ef00061994998808100fe018c69f8ca70362095c12786eb1dd2300c6a08d3b102204ac19692791e5634e43e68d310cb6115441d412b810201fc4a78d37248205b4966406384a621640ed81ef0006061c6168665266201fc1ef885318e6036c5d681990176095c02786eb061a3ba446192410d261b2c65c894f028e190c329865510123a5c64b83a71b6221b2001c1db010601fc00181e500c60bec6af406383de3adc0f2808300fe076c6b7825304ae2efc0318d65061a000c0f7866503ee04ac322815118a6045440b81b30cb635c41f784311abd05466118371243d04ae0f7812b03da0714402400383b607bc0fe81ff08d601fc0a8800304ae09841df83bd03a20cfc1f592cd102e253c36581ab061a257c32188091d2e073446e88df020a1f920ffc257251107f60ed815103fa4b340d941fd83b601fc0418bbf0616359412b81ef0cca07da0a8c1ef03b6020c03f81e5177e0c2c12b8d650cca05440fbc07f0106461c2728d711ade196c0f6415183b62efc33281ef0dae0c2c0c3824f04a6095c18680b702a2315408d8db90aa9054603f80830042054463d833d101217a46b4822d1aa50546041807f177e1b5c6a48c230282138c69a8d6f11ba05447a58c9c83cb07bc0fb83e904ae0efc36581ef0cca20140f287f883ef095c1de41ef83b607740c590b104ae2efc0d78253049e07fc35881ef259a07dc0c58bbf049e07fc858818b177e06bc129824f0d6207bc535926b03f907be6268115076607ba0ffc18b035e0ea462681f717a607f60c581af21624b0c25c90f50c5209dc5fc830e83ef3f444354059831220540168059076d076e332809b03b607b40fb8805010601fc0fe41ed8102020c42b8849104607b48448fd10e22376441641f783b6203c04d880504ae071604181c5103e448441041db83b61c0c97f41dd8fe20c443ed41db8cca07740fb818903fe062c04d81da83ff023c04a88150b8e095463f843483ef026c041807f03ee20140fec1fd0e220f243fc41fd90021c94040808309521fba0fbc25703ed0716040808300fe0f240e2871125e621020fbc6650102020c0fb884f10a2215c41e90a30b9a1d7487f872d106612ac0cf41f781360204041807f0ff207947e881f7109220b41e4908d095507de0fb8841038a210a0fbc081010612a43958713211107b6040808300fe212441d83c9211a3dd20f2c817101e020c03f83c9038a1c44392883483bb199438141db8ff2203c40581c50fdd074622390b708520efa0e6cd551ae614d46b541c5810601fc84e83c8836b06d40dd8dc4835328bc0b181a903860674502819d0122123c4fd41c3888206fe21584270852095412b8281005d06a65338091834206a404841bd862229320d4c1a9145e11e42409249115d06a60d08091034228bc92488ab09262d620d0cfd10342069e5bf848516a906860b1819d034204944ff41a18342058c1a68827034e12145bb839316f5069e2bd84851eda1df42058a52834300c459b8fd1090a2cc20cfcfd1169106760ce819f03423bfc18b8c788347160c2bd899083430c5c8a58a52833f09a4491419d84d2241a0cdc9d318e22c420ccc0e110d1065e74e87530cbe2994646419183d609da0c7c1eb005d06165ca8b9d144631b20c1c2cf06260414451418184a6006a07cc64906de007c07e80f911ae166c87140ada4b60e1462740478892011c03c40a9815202b4649823f1a9502b612280ac82eb02d47c1415f82be24120b5c2130c2e10fa0a6c207069a0b3c37086e30e861c6a094c2b90c7e1b9c3a4894705ae14e420e81290711004610d82b90c7e13ec1038ef50e7a1d1c37387490daa1b9416a82d70a6e376c124824b2452070c14285d10542053400841659d0243d20b0c21b1ad9) (ReplayFast.packedGroup 6 0x2f1410e81f3047e054c594423f83ca199c11f42438eb210847b5423f843a10420a9cb2b165e4a5c06b8b2502a6008a10ec66503cb07940f9d29704ae1fda0f2c1f303ca2f120f9cb2d03e6058c013877d0e7e00045388bd9126a451a0f2cb2d03e6058c013877d0eae2ca427e87f703ca16ec13541e5847e2cb40f98163004e1df43ab8b29107e29a439f800122ce1e0c33e81e5247a087211fc1f3165a2ca427e862f1f7e25fa10ec3af165507ce59487f7043a2cb40f980cf1fa229ba10ecb2d03e60874592807d165608e60008cc4843b24ac53b41f394922c94596922502c62f1459680270ef63a745948669165625fc006820b041a2cbc3fb862f219a319415f831d164e3154785815683a317343ac8a64837b0abc6ff41ab8b5e148a0d3c311159904f618881a681f3122407c4109890a477a053ca7d1495020e8e9807d80fa029c04186690c12213489a83e309ca2fbc045842d11e612f4332818d060a1fd403d8cc910da2b3c4bf40a7827a01f2041c07d014e0424041413d8cd24532084c609109a44d2053c6651d7206f4812408380fa19a404184e30c1242a40538109097a063409e86270c3e227c295413d831a182429292fb1279029e33484e6810701f430486650106005409e80a705fe11742f040a78c120744332801520be087409e827702c60bfc7da8b8f231a027a041c0830c12199498a813d05fe33846648179041a0aa497d80a6827b182409e40838c12199404182ff027b0afc64d8523064a04ec6a7881c81074afc0b1899280fb1824041807d0a46189428281ab127a04f478441ab8c1214aa03ec609262a01f4426822e814f0cb4766407d849e18240b1884d0cca0bfc5c7807d0c0a027c6a7903e81071824291861f0a0a020c0d585010c4a093c0f980a70cca485a053c163014e281c00641ab8c4e020c0d5830e8107020c33283fb0c4a19a43f440838c4e140430f8625248618243348fb72502199425b8083064a353c3f4408382c63a5c04142379a56332a116c71708422abc21f80ff0e4e199c5c7848d111e2c642068d1d0b2205f48438cac837b37f435889dc8357061c3fa8dee824b094c28082bf02ae36040984011845a2d44008812116a6009c3c1867d023a477c5aa85f9155208b45a885cd047104868e78aa9130604945a68121045a2d440d5914f037a2bec5a5857f16aa008c11c41ab824a2d34090859d002249f44548aa91306199c5a4822d16a22cc45aa847b168a06ac0de8b4715f6285c11c412180222c7c11b82fb1152199c090423796aa477c554822d149a2d444c18b1f046e2d2c1038a29047108de0928a2116990496554822d16a208dc2e58124846f477c554822d16a2095c5a784ff0b6e1d5c3b485f90ae6260a07bc0f7064502be7eb8026802308dc5a68ad30022086c4c14011846e2d340088b1f045a2d445aa86990ed61d343748ad30c7e0fc426085cf0ae202bc29b853b168a18641ab922d05ad08de11b8aa924362d2c3338b4916aa08fc092c125169d08fe569863b00222c7c1168b510afa13f490085cd150e3da426084c7168e0e8482b8b44802308b45a88011020e2d4c5aa823f0b9217342e78b4f169a140c03fd36300fd08fe0838b530022002c5a28b550cce2d244c18ad30ebe1e443a6823f229e2d3211fc22d16a20fe45308b4e8023004411bcb53020f058c11b8a4c80232b4c5aa863b169608b45a8898300222d343338b490b3a29340de820715f62aa48e7823f06de1d448798257168e2d3c0368107224108fe5aa822d16a22d245a284c703f208e209ac5c9083503762768de880232d2c1c08ad3045a2d4452689830572159c31f821b0022081c0a88f5301ba1cf422981348473095c5a7422d955219a45aa8b49047e13042628b47045a07ec11c8b4b041a29341888afb101a1f62116c66916922d5411f84c7168a13145a384c10cca2d4c121822d001a2d2a116c22d16aa1eb45a7866516a62d345e88a850ef9090e66387a908761e1c5f7423f8cca2d4c5aa822d169a260c2bb91e9024a1eb211cc2390cca2d4a11cc22d15062d32116ca4d045a2d3c11bd1df04ae3dba116c5b316aa29342ca8b4b09fa19941168bb716a508b61038982844334bc51c421d9d7e14aa0fbc6690031032632781f70191055e110914f019e08b40ab82571435055e11682210a02192c15f862b229e055c4ac914f045a0884280864b057e18ac0ab821d0b2a08dc29481fb004e1e0c33e86d3023a4894067847d1b76092410c88910bf908de595847d144908b618b821c84430874110914f0622477c57e847115ed088639085010a52082c10e80270efa1b7c0fd89e50a02192c3158629056e4544223421da29e293c23e8a48804b241c0128720827313346dd4027804e16c409c40279fa2009a107c64f0031069e8ef8485160103e62478b48804f04e4318811d1eda2e4408e8f6d1bca04747b6836f04421234013842f261e22ea013c11d1eda0884246821d034e083c45d836f027218b409d92372066009c017822704aa03e2013c071004e0ff43d4420f834e0884246820f111e0dbc2789236841f08b40fd811d1eda083c5cd811d044212341b781a7043a083c7b6864f0c2a2a6491180ff117629fc91b8217011e1372116d14f023a3db45c44221823a3db45aa41a7823a3db40d3421d823a3db489240f78dda))))) (q (q (q (ReplayFast.packedGroup 6 0x2d92031c74f0a4501765b08b5f0082054c90d8b5d09fe01742e587690eae16da02fc8c700be2d6c06b8d1680bf26145278b6500820c4418b831915fa2804498866516c215fc011825716bd011e3338041949e33bc5b18047008249244554047808e054c1228b62808f2d8c02088ab1a2e492468b8b6300be2d6c0238a4f00222d9418b8f6d14021df43ab840b1666379c031405f96ca261468c8a010097293c5b1831115fa092412b8b6102c631940ab8b5c8083052432792b5009601045ad404b80be293c1888afd02ae2d7452780270efa1d5c18b8a0104ae012c5af405f80f2017c5ad40798292193c95a80418c9e010202fc11702c6193c151898502920c0c56a914f00be2d72020c041149d018e0318b5e809720fc5b2404196c6012c0b1800116be009c3be873f0082451a031c25725f9012e68b831703862802023c11d0af602443348b60808b011c5b180450afe19945b04045840e0c4457e873f0089011e103831115fa1cfc2c18045a28e0c5c5af8257140101061038984801f003c333804a801f0114007924905fa012c022800f00f20ca47e892490886112408d90c709c619944fa84011e5a039c020812f178211ec651400f8096110421486210892011c08c80af0cb2474c06889172606018c00740af8096112402386651fa2110421486250c4205bc0578fdf23a6034448b881b10f502be32b804a808f012c22484410c4218949be804f008e077c0228fd108861994057859d05fa3b3a057d13505fa222c07d404b9fa2012c05983fd015e02cc025831481670ff4924804b218e01147e884e3027a02cc088413da18e3f4427188bf008a4924221804b229e2f1c294830103d21f3c09e828f171e36947328451039904f64518493154904461948110816702cc147411186062fdc72940b3812205fa025c04b07fa01e686388bf005a01e412e896680f3026c038c25d0035012e1fe90c71fa2138c022804b051e01c4181893303be3782038cd2d04a6283a025c04502c60974696804501223f44221830303be110403c8625008e027402591790891012e0e388a0808b431c022804b120d0116038804513ea0c14059404587fa100403881e31fa201c402583fd07fe100422484e30082046c79682110af2011464240b3a29e01c47e884410166225a025c44900e20ffc07380791116012a073c09b117e222c0c840c799fa05746f040af954a11e43c4404184220abc46e804101ce380a039cd751ded01c603884490222110408c86210c52364c12c8c2c80e3112408c9249029e2b1c007403b8c9e00ec18240598c4a031a01dc0590c9e01c40b78169089200ec1cc8073015e095c00c8f7d054502be15f866904ae056c67a825d026101ce224807308ca0c44008847315f901ce22484f1027900ee1cc803a808735d44ce403b819e4c3c91b842f0982010c0b7844900e605a4038802f0076290c03b8da280770a9c05f822500761e5a02cc1f500b23ecc2b0816f14263dfc0d940598ac207d4133826500e205bc0b4807307fa0a8c32780190892296c3d4859104ae02bc02c818908c102be0be82a3004e1df4393807f04aa029c8ef8a99015e08b42108af52582129a133c2bb04cb0994447816f0cd2112491a4265892619a452941f58ac2033c0fa839d004e04ec52c839908ca130452f86250ef63a749a18f890b9244ec52b41f5873a033c00a864d0ac24c3c09d807100e6426c7dc93bd06ce1304623862b0a2607d464d803b863a35d401d405f9cfe017a131c8a507c228ca09cc13901d10986317863515c9045e0a98117048b12240084117945e091408b81531fa22e82122ca2f2492054c8538ba08473004c11c8fd102a649242de423982a612245a541218916054a03fc07f02a60484456826109222d9a090c2390cce2d9c03f81531512091477f84830241091611c866716ce01fc0a9847716ad04d6241815280ff08e4544807f04ca04d45b5859d0cce15d493e8b670242121c4564135847201fc3328b6f026a2da45b98fd10242091459a834d015509165448239026a2da44c38b730cca2dbc1318a030afe008c1228b6c84cb08e43328b6f026a2da45b98a8915ae18ec8b2826704d62dac2e78567004609945b6426ba2ca2a24133823900fe04d45b48b730cca2dbc2ce89870afe008c5b68509110e43941288f8484cf08e43328b6f026a2da4133857f130d099e11c807f0cca2dbc09a8b69166a2dcc8b28fd102420d340558b6b0b3a2b5c31d84d716da2df42e48265897e0c7c12b8afe826b08e4005807f847201fc4fa8b57024209842378b6680ff09841328b6914a208e403f866516dd01fe5ab8b7316ce131c31c823916e6261c103857f05ce07e45b58b6d026a01fa132cb6916e608e413282fb0cca2d5c5b38551130e2dbc26382e716d509964568b5708f62d9a130c6670471092e24881528473092c5b882391fa22d5c334847916cd092e5b882390cd224a4008424984ae01f211cc24916da2dcc5b78b71047209268b2824584ae16e211fc0ff037e111a10ec25b017d08064aa8503084a275442241f38ae603b20e3c2d1145d01fe284807e8097012c58b4199838e0f640cc86da83cb2fac60f41998e1208020a9c1e50332486c0a94199964a25fc524821d16562cbc94b87f704ae07cc0cc8b2883e70794332825716560cbc5944153964e) (ReplayFast.packedGroup 6 0xec51781a9022e193c04c8107069a11cc413813d091a0c4402082610ca21df428c80ff1a3a223c41281d500ca1642083c03b020d026601d8099020d04f60d486690345026601d8a2f03520d3441384730cd2045c3278a99160a3474317857b0ca212343be88a3081614640ea8a4101fe06b441280659e3220e201dc03101e6145408e80270efa1cfc38b8099002204f4032816902d611cc1e0848d059a095c451803b148105a6032811b02b300c4053406580620264013801100ca1dfc59e8b3f03a20562032c0270efa1cfc08e82130c2201920acc099002200c428a848d09aa00ec45d413d8132193c00880310a2a11cc2468041007638d2032c0270efa04741a6840b00c90266334811d004e1df439f809903f600c400883c1023a009c3be873f228e03cc6d18257167904be7f48fdb04ed026633480f300621ea4013877f1b460c1c15f8257027a02645298a59025e12140ac90d700fd0566013877d0eae2a048f0412f8efa1d5c539933508de01fc5408a74813318bc00889c501323efc27e812e827b004404c8b42825f03cc59e825715f10266013877d023a102c9174031806205a41228152806303cc0ac818701e600c40ac812f004e1df408e813d03f608ac07f9195216e111c4b3842b0132063a09ec0f3027a09dc04c8d42830f09c4981413d82b205a40a9812f0062009c3be811d030e06841888b151fa204f4589834b264d068609783190062009c3be875709fa03cc39f85bb02d2054c7ca8187034224947e8892683430c4409741878062009c3be816902a611c40c38159025e1cfc08e81a101fe240418890b7162506860d08031004e1df40ac812f0eae0474079822b062204f46f3891083430c640974187825e0c440978031004e1df408e818701fe08ac10381a11fa225ec0e1818701fe00c4097811d004e1df427e822b00fe1dec3198423036d070e0978031004e1df408e818701fe08ac103815912f9061e0978187040e06840ac844712fa13f409782071fa225ec20e812f0062009c3bd8633036f0b2430e418781e600c408e80270efa04bc0ac81a1036e1cfc0c341b7813606dc8ca8966836f026c07f822b03f62a740168966834300c4013877d02d2054c2448159025e1d5c0798b131bce46aa0acc11b0a2a03cc097815900620474013877d03f60684740822b01fe32048e941a184aa458404c821482b30684079888702b1068630780f3017627ba0ced1472419061e8a3891c82d3193c1ff83fd0cd5056e0c58d3c827b081c4be412f827a04bc0acc11b23a504f609780f30a2a04f4334888704a2341c5d6413d81e604bc52982570212070c079412f8062296408e812f14b62f2c52f41339fa2033a097c12f0062009c3be875714b203cc27e85bb0266022c8e9413394a6009c03f91d3057e488c99a84c5239e498c489412f8062009c3be875714b203cc27e811d0b761e0c097866914b504be33e923d2445046e12b80f2823312dc03f4111803e097a079c0f30a2a03e632781f681e7248c07c813701e6231c2408d9081e7241c390927301e601fa07ccfd1118e11e44b040f3a24a03e408880f31ed904462bd81038cd22a9a07cc9070e4206a44b0801b023a009c15f91f9098a01bc18e8913118e0c3c20e864d030e425448640f38e423f440ac88c6819b145406640e785a2315c1a682d1033503361688a2f0352058c08186350c9e19a400c80e70622296c06681fb221a292c1a681c323bd033616881a902c619a43278311057a18d42c186510ef61b9c17f832914be4ae416a82190199039e16881a90cd22c2431a858305a2193c51781a902c619a4328877d0032040c57c8a3d0816081c8ef823f0c29033611a8cab04a23802021cc1d043626d201dc03b02a6010c058cfd101f1019e4e38ffe8077019c32780190276010c7e8803b02e602c46088da3022a04ec32682bf01e601da058c2410f5100ee3278067023a3f4401d813b05a2112c0a48ce9105605e40ca8115016238042eb85a91b4e378c72181b70266033435786c3039e13b44148e6e8087193c00c8fd10276019c153864d01ce044415f804301e602fc04788c9022a314c62481908223019c326813b0fc63f4407382a722ee30bc04a811109e23c22088c24d00b1039e3d48e8119e638c40b98bb300921b443cb8077212d010e05a82170085019e03380e7027604440ec87e300fe193401391d324463f4415f91cf230613046338a1f004e241c8e98257061e35d41ba8c428223039c03389bb023204ec7e881108233039c01380670232046c12b8c428237019c8e941199fa2019c0ce81190f76121449741199212121448540e7945e019e033811703aa06840b1905101a3095c4dc406780ce121477f801080cf3bfc0ea8b4901ce0344033836b0912054a033c0e703aa3bfc5a4813b00ce01fc21081190982119208cc2bf004e244c5bf40e781ce034410b8c4c822303e40a98fb906de2b22073c1d503a6010c55240d183aa2a92059d10900fd02be1a381528123307c5f081e512b90026014800880f346d403f40638aca21ea02fcb5104a62a8202ec6650821011e72e8e5b09463702022c0410cca293c0238b5b00ba2d7c5b08985008a15fc3b4923d16c9017602e88c6808f231c023805d84ae303a023cd1716be2d8402f8b330082011c5ac8c0f00ba168c031807f142e)) (q (ReplayFast.packedGroup 6 0x2692099c001170d04c600088b8815b000405641258002065a08fc0010309031600080c4823b00045c7411780022aca08ac00110e504460008b52821b000451141098002130a081c00111e903e6000828e81ef00042a340f38002481a068c00120b5033e0009216819b000460040c9800230da061c001173102fe0008be08163000453c409980022f92046c0011681021e0008bf280fb000452e407580022e52039c00115c501be00089e080c300045ce40598002323a02ac00117e9012e0008c24807700044de40318002264a013c24f017d00661859096801b4b0c03f4005884e01fa000c00500e600c4006820b0002140c6c08a9a800b001400c91de800b01f403a80270ef63a743c1867d006201cc030800d041600042818d810032001401d8d1d153248ec260843525820164037403b8032015400c8075004e1df436f8061006201cc00681fb000209cc03e85f50416140c6c0803b0c9e29fc07f810f059e11cc54c82b7148a012a03ec019160a19a455d4075800a44d432782ff000e00ec03a821b0032069c110407580e600c4002800d226a193c17f800704de0064194803b272e028471c823d1caa030c1ce85ae806300c400c89b880e71c8400cc001003201cc12d8bce80e7193c00080cd0002095c03a401d898a2d2200cc00104ae01cc08b82bf0c9e001401880190cd244d400e808702950076039800500c2000400e8511226a143c32780190cd208442d6803b006202c455c88f0803b01840008073022e193c00c82bf000a026400e9135019217242ef85dd00fa087418e808d010e1f5c08a858c819301cc08b82bf000a018404c91350002193c00c86690422009c3be87270b5a00ec01885c70742430405891bf061e021c03f925502fe05f471984ad187502c600f90d905a619ec1568cd28133000403981170c9e006433482bf00620974098814a80fb00c45868b8880e70014000864f0a064c1c0d5406fa4221a64260836102a50186509800080bf282414f8b8c800b001403080f900c2001401882390002017c1c9820e80bf01840028211000a00c4030806f00be08e400087a900e6087c2cd93631ab2188489689e880e7018404c406f80c2001401882390c9e0ffc00c405f80be0afc03e405f800a0184107805f000a0004334864b0a1218ac9cf83a1083a009c3be8727006201bc195807300fd0266002820e80c30184000407d806200144dc407382fe1292037c0311385017e000805f00c3001401880d080bf0004284800522de192c315841d0c9e017c0fb80311455017e000850900fe009c002803119622e22002c0010a12193c2ca805f02ae192c4aa914f000a003403092870c5645bc49e90a9174e07ac7be80990ec2012408880c9060a48dc09d8dfb1f8605ca030c05f02ae00048a785090c520afc0308c4706e64c3c0a984951145018615f8d810e41001602f8157000201bc8a7850900c201f400f8d810a52012402781fb000a18a415b82bf195e009c3be86df03061902002c64b0a1218ac0398004813314242f38229157d01ce202864b08b20fd4648825b173d0016202800500e64ebc11483f480fb000402f815700de2554284807d0582311c4408bfa80fb21e412c83f480df017c0ab914f0162054a030c10d0401017e8a78116804b00a400e802b0f8d0006012864f000201bc02f8a4300fa2a943ba810880bf0094000806f0106290a012c0010575005e06b9222800300040378163002e00940928a98804b058c0008669004e1df43ab8b9717360dec5c840178002449200ac7cb02a50006030801523a6058c037801500023db40928c42802b01bc3348061002a054c00b8b050912017a00bc001198a058c0008f6d0f0619f452c83110d322e2c0928b06802b01840378163004a003432780cf041a082c07980150a42471449e8e8d085e218200ac01725ee005418281d518222912030c10300023db43c1867d0076026491e8a0a804b00ec030802501332a3c3f3402580c201bc06b8025007600047b6877b1d3a026450c9294813302640b182d100fe134426789ed023e1f444f182a1053a0c4407b409980023db43bd8e9d0c5e43344f6406180de19a40304025804a01be08e8031171201bc0b180270f0619f40188001170648f45c2406f8cd201ba03ac03120a101be0b1813d013204cc03a8027057e1dec74e814300de01fc425818b063a42942c7414380622e22037c77f0062131403787292306050c7e88be3074630f20a1cc1307462f7a09ec031135104ce0188b74823b00c40094099806226e201dc587007604cc4a8809882370e3403f4099931219a44c880990b0e2f7412b80270f0619f408e8995247a263a079c20d0416035c15a8c611235033629e866a8133058c2c3803b84ae2f72018c0f3007627bc08d811d004e1df439f803100761ea40fd819c807704f404c811b004e00ec066842700fe03cc0df877d0eae1dec212841d028613f42c04143a27e296416480450c66187209ec0cd007603cc0df811b004e1df439f811d028608ac07f8448823700ec06680f302c606fc51740cd888200ea04cc1590062026408d8163004e1dfc06681d11685041e694862a819b00c408d8b3c813300c459f803b1fa200c43348b3708f20112032c427225900ee01d80f302c6095c032803100762b44066898080cb00ec0b180f304ae) (ReplayFast.packedGroup 6 0x5fe0ee80008017002c000416f951600020b4ca210001052e4a5800082871544000413da4fa000209cd345000104ce35e800082632b04000412fa4260002092d0d50001047e7678000823b0bec00041178caa000208ac6470001044e32280008223190c000410b8b2e0002084c59d0001041e2d18000820b1964000410380c60aba080c17d1de605aa07bccdb03b503ce780816a81e3195c00040ef8096294a068c0010cca03a40de40cf819e23a40a588f6819f064c1258c38815f040405740cd82d60c3c3148182819308c400340818102294a035c03900d5030e51a8410817f000411891890c4a483a058c00106222c044c48645268a002c2ce8b7516ee081c7aa8d6d063a086410d8f5715b102be0ef82f71aed02b690d800081470044022846f131102661178029028d02466d4844f1ce1023600391b7089e2c72045cb5d15d630d461c87b1136d021e5f8821b15cd000e0018ddc80ff0b9c570407d8cb6390203bccb319f6014c03ac45116b901ce0398199033a3412039cd0302a639d2037c03f13b6275a031c665000101862f480f11dd501761578e050272384202cc00113ea017202ac16f025d012e3338000808f42a40068a470305000600080ce80831304262811a8077107c077403184c61042013c5c526a6335446285cd0afe29b2006c00d030500060008116801b49ac03f4009898a047a000c0d100123f44000816b008e00240208fd1000205ac0be8669006204cc12b807509fa32a401d875d0eaa1cb43c98ea9013201546fc8086801300040b5825700ea093c0048031026613f4000816b02fa010433480af07360fd4046400988420042000c0410cd200c4099800d000246841878257056e0b1c03a84fd034600ec3ac871900963f4401380090359012e056875b008f108c022402783aa3f4c15b84f5143e03cc056875a801303fc088842100c100060208027000213d465340018082009c02c80310266095c03a84fd0cd213040068009083a094c01d8bcd0eba000439689ad01190026020802700b200c4099825700ea13f433484c1063a0034023802b00120b1403e810b007604c43ac87550e321e4c031861308421984025406380020414030c43f0119016627982d2808f01043348031004e095c9d184c1063a003409980770882011c93c8abd065a188c313818b052a28fc0e18074808f01d427e84a1023a03dc01d86630eb2016408a87410125009e0138441008d00260898008808f01040d18047022200c4099834d0119011e0208031001a19a4099825700ea13f401d87590eba1d0438c8715220e032498c83c7017d00ee2db913f00dd009e314825700ea1894310831d001a01043348031026649e4654802700c210bc822842900e600ec2e4806f0286158c1a680b0807704cc03a84fd0b6e1d643aa87410f26011c08a81091bf20264066803b1eed011e023886505ba018a039c0750266047407b80a3024a1f4c39e81150add01860068257008232a4013803104a6093c030809500ee13dc7524061835e06c40ea8ce7179e040c1828046804f0cfc0c4400d80c200340c2807f0c4218a412b8d9a801b010400681af004e075c0394027861e093c3148bd502fe01fa006c041012a023c006817f004d0036006807f02d201da039c04102fe302a030c1a90083041c018813304ae01d4020816b00c219ac045818123420c3c12786290c46189c0c1807f07422c3c2608c6d210604743aa80730f721e4c31d90ae8083095c083809100c200c409980750186022c020813d0746023209ec07d234213f4841807304860042061c0c30bea19aa064c2cd00f90246335817d0356023403080310266095c03a84fd01220e8c2548ab1210e067c0644107835619aa018c1b70492095c03a80d70062071a057c0c30b9a0182018c08d0186018401887dd008a453c083813d1fa202bc08841c7836e092412b807501ae070e08e80f7011a13fc0308cb501d6070a0dbc24902d606dc335817f09ea06bc0478026803b0e8c075801d18d9070e00881bf9fa201120dbc16b030a003403f8625067e24f4294418582d606120d5c257049e4cc49218daf17a6329a0d4c16b034713dc653413d878e1dc491e406f810e173402a403b8afe04f403787dd007501a61c0806883430e041ae41538716054a0cec39102a506661c18152832f0e540a9419388fe054a0c7c58b02a506362be81528317127c2744189893e0efa0c3c49f032501fe25c807e830b12ec03f4183897a01fa0bfc4db00fd05ce0c6807e82d7062c03f4169886601fa0b1c42d00fd056602d819882af0aac6c6414b88ee054a08fc5f90836101c3b4410da18e01fa075c4ff0c6e03ac1d184210eb24a7c90c8f1a820f15942b9884d0239010633480408167130426280b281f33f7c00a40c588423292058c807008d022e12b86690116033c0208b2281170a446a740838f86054a020cfd10082045c04584e324864cc2032c18900fd010608b8fd1008202b403a8083026613f4030807d00e6011415c806500fe043463540659fa20192020c609022e020c03a813309fa01047e882bf00ca01fc95680f909c6108c0588061011a043408f8639196a40f408e85c90596192c3fd8d8519ce041a058c07f00ea031405880918e560e8c85540419fa20102041c775010500060008090828700040f2413d8002))) (q (q (ReplayFast.packedGroup 6 0x18c013803710aa001c67980190086013c029806b9702086c56d4053828604e4014805300d60b9c0fd8d1d15ba18ec0fc808784ae2e2a027cae104362e3200cc0150296009401b88551d02009c02580631fa243d40278019015e01ce04d928f0365006600a814b003222c40a5804b16ea052c7e8848716950066012803710aa3f4400a814b1d0243d40a18139003200a2027c025006e21547e8801502963a0487a81430272018c025802900e6013c00cc01900a63f4c03580b905ce22ca039c07318be305424388fa80e72d4445b84870102294c0a68be8803300dc00a8143027200a4027805300d60b9c012803710aa3f4400a814b1d0243d40a1804b0226103468e8a3700323d5a029c04b010e00a2027c14b00963f445a58b75029615940358487274223e2021cf0d0276079c6234037802a050c4c680631322009c00a814b004a04e42b28029131600dc0fd8a14806f173c7e88bdd18a2095c05d80370e7e2a1404989af134500de2e78c20804f00540a58025004d00560128063009600dc00a8043004f08446da401580963f44031805301060f8420c923101aa005413b821503f6271c027817b015e001c03982371426009a029c04b00c6010e0b480c3010500de09c804b00c64d92012c04b00c6152c05a80b100a6010c003821b0296050c031804b1fa200a45c28ae10022296c0a88025006e1cf48a180af22c62c143928100816b02c403180b380962dea058c05300860a6c09c804b0052436c3b38e9d242201ac043c0b114a501ae26084c502c60e5c097405380860a6c09c856500c6012c01489910b9e17ec3b38e9d17ba31444c480b32421010e0a1898d0296050c5c0806302862e340a18a570286081c68e8063055e04e42b2802904ae48545c54029932a014c0358143005244d40038b9100963f445bf821b15ca00dc45d848716a900de70592bf1ee100a6035806300a6050c75d8db9132a00a4082804b0c42045474280070086027c10d818315de2bc42378036808731a45ae8af308de1104021402980d6050c5c88063173601ac031804b0aca014c14d8995016a021c5298a9508de00a454640b5809601ac083806318c631042378c190053003c0144087840e4aa4830405380a6047c084806b809603847e88b7f026a2d52029cb9100a6041408a899526c6001c10d8ae480a701ac1ce8087132a44d402982930091021e1cb806b80c6014c05e80b500961062029d135132a001c10d8053020a0454572405380a60e7482f8f4504ee4492034c04b01c1014e02980630be1014e4ca8cc90092018c025839701850126003804900ad00a64ca8c8b08222ff40a185f1226a001c0148397073a015c5c8804980a614d48d640338822050c645914d000600cc68583370a6a01a42268b5c8053322c208814317fa26540bf806b226a001c2f88105027233249c78621022a036c06c8049042a021c0148033013e09541d18c8280d7084404480d080d303840a18063229a2ff472085f11ce244d4003853100b639bc065839d19f9016e29885351cde06841ce870919fa3974344823b00d500ce001805b01c2018c064810b229a2ff4735812118e61c0c685827f0182036c06f8d61018e33f408c803300d219fc0ff8209036a006472941219ce21bac73541199bc21fb46ef410b9c7e1fb472040c9800603840a18063089a2d7401c8e3f17fa0f7c2f888991c8a37542768c350b9e30e201cc0e10286000c2268b5d0286018c5fe85f1226a001c04f854304f614d41ce8d0100ae39840658991132a05642df400381c2050c0318e3d229a2ff473285f11cd2342c13f80031cc61c0c6398d5d0182036c06f8d1519f6377401981bb02ba01a434181fc8007018c0a18bfd0be239a48a68e65021613b46ee928f0006399c09e85310191000e031914d1cca050c0858bfd0be239a413f8d0b073a00e468a8cfb1cb2032c00184cb09922f9a085c063166e0e845fe85f11cd209fc01c81051cce187c2fb85c7129100e61ea839d1a2a33ec72c80cb078a357406a8003037607046ee8bbd1b85000e01c81ff000619fc947814900d10386031841100c6038482f80db158503860318031010501860309110805b08bc118802d1861030e1f090c1018501c678290c480532ff48a68c730231007e95c8a5e802b018c00a80710b56007c0148c5b03d614a2039c86d0242057a00ac071005a0052038c0710052007c63d8111005a01cc6238131026618ac113801f005a311c0148c7b00c6042c90280f101c104ce038813100e6089c00f802d01e20a1a098c073044e007c0168c47005204c49d7816f028104c60398227005a02dc014801f18f604cc031810b816e06149c240fb84ae0842070c10b00c63b0422c915680e7038406a819100e2037c0858187005a02dc039837708b2153407080f102f2084407d407381c203540c880e100e2042c7fc8073026225e43cc89f3040a4d8c108879d02a6066466c41318052007c63d806303124d8c0984189816e02d412e85ee830f04448974071822201c4897418584ba3fd2038c063022201c40258029003e31ec0f88bff10f609542e18b0a80e30444014801f18f602dc016807106ee496407e936280e3037c01481850096058c0c380e101aa0644038418581aa06ba045c329194616d404541839fa2349c1bf4181890e0042000d24d0001) (ReplayFast.packedGroup 6 0x12c0028011090e2584002801106222c044c48b7b004e42fc0178b75029a15fc59b80230063095c5bc402f800a42fc00880d708ea01140058410804f00140258011090e2dfa007c08907590016002800f000a053c013400f826e009a002cfd1008a00fc01b800f00963f440678449006e00fc007812d0066432c0258fd1088200140178d8b042215e40198063099a01740cb8cdc805f018c025803f001e349c01b812d0066432c01a8fd10c4a10ac07c803124b2156407e93ab0a823624017403f80aa00fc0318fd116c1015602a8063007e012c23d8b7a80ab00fc1688063009d00fe02d81bf009600fc23d8988807f00fc0258fd1229900fe02b857f037e00fc02d80550066012c23d8a53040e48545bc810d099a384407d8aa4807f016c0df804b007d016e01b88bb00ae00dc4368127037e012c31c88af098e07e44518d9100b3095c45a405780aa3f445ad80371162012c23d8b7480ab012c02c405380c6014c0d38a3880a72b842e689f104ae2b7a027cae1006e22da024c0490b9e018c52d4049862e174c2e780631726283412b8ab48087121c040403f88f62dfa001c055000500ee8018002807305c40014037823a000a01ac117000500ce07880028037000c078801a80531734111401b80963c1c0318d8700524d8c0018e0d02da006c088806302ce00cc0d280950f6a026c025855b0abe0fbc44c403380063834088816702da476c031802926c600b443d85010a16000c706802926c6018c0b8804b00660e7c2ae817518b100ce001811100363834025802926c6018c0b3816d23b600b443d84f90c4a06c48408171039200cc7dc836d113201b45528035008a131c237899518ae091a01ac4ef0e6e26e45828bdd0e7e15fc4b4403380063834031816702da476c0258868805b044428487e08057035c0b28d668037012c00d8137251d006e554801b0056121c6c8402b8096258200dc0630096037c0158c8917fa1c84449801a8057000c0b8802b073e0db452a402b805204440258063246205d41f283e1017e1572014c00300960474947402785fa000a010c011004224b2012ca132419008649b834d1206284c49d91070e7e1da40318e890afe48f200cc2b90c7615b40a884fb043600ec39e8045022604a200ac045001b11bc008400782d60032001c04b006e44d40018043000e041c108839d004236d2003c015004a009c1ab844d0052001c8a68063004200dc00181c500323902014c025002a009c2268451020a045401b823101323c146d24027820a04549b180270006001c0148e67047a161a014c021006e000c06c8cc90b0d009e08281150c3e018c0108037002a009c0144025820a045430f8063004200dc001801500522d746dd8e43004a009e71e935d005a036403085c7199200fc7224025804200dc299852f000e4d2c72240218006040a00cc05f1319000e00183e50006010c1f9801900c6000c6dc80150096009c0038021007200cc722402187c2000a00cc00307c2000c00c83e31ce10066021800307e6018c00a804b004e00cc003400380c6222c00c8115020a010c0158397004200940a18063004e001c0258015005200d40248e691c7a000c67d865b047610047288d7517b9012600a8019004e001c0218143022a041401583970042018c0128035089a011201ace651ce233f472e8e410666342c065805a80570064021811500a50096025801509cd0086021814300c6134a00cc027002a001c0218063009e006486e90c900420f446dc81452032051c0a480f5061e00944bc8cf71b7e38e46be827b019600d410181c107c6394a012c8551992041c7404021802a00640a28021219200640278063006e009c00a84d300ae00ac0aa837f1b0e0124012897904a22f6c0524049800e0284024939680af00540a34021a192005400c90dd0f1a0c3a00cd0c9009e018c0138007006e00540108ebb009601c402b8c170032027496b823709da22ba02bc015006e00840218063009601c42f480611d7617240278027000e00a40bb80ff04ae022c02b8cc910aa028495d810703f64ae43cc8bc104561e3c3af405782f205dc0a4904d12f233dc6d08e391b7e3944729827b01961b3a010c04b00ae005401b806906fe0084015818326ba013c031802900ea139c72780771b621e04998912680ef00a40918d7f087a004203ac01500ae00dc034837f0306013c02180270146332442a810719e501a61f08057809e010c0318027000e00dc00a806900ea095c041807d00ae01da03ec07f016e020c0138037008601d4027801507d2012c6c580cd000e00540f08db1003201f411b407f8096020c0138037008601d412b800700d2013c031801500ee139c02b407d8092072a02bc02900fe015c11d807c8107018c445407f802a00a401f80910089013e031804f1b7208ca03ac063000e0054014806917824e5c4bc809f011a086c08384c100fe1e62034c0151b424cf403a8e5080a70e74082404f80860e740278027002a0414025938f0c421104051404f809e041430f81eb26cd013e1ce8043802a01a201bc04b023e042400a80e0804b00a401f8024804f00549b181150096041489a810901c1005600a8027028644d2013c0270272012c03193650105009e09c80150a9a44d2012c9791cad006604e817910d9005609c8015073a00540a58143004a)) (q (ReplayFast.packedGroup 6 0x15cc2df4007801a00dc18e800713e2003401b804b003a0064000820d0632007c4904023801a00dc56e4007863a0074025801900020c5c0038a09041a0c6449c801fa5f603da003c0050022003401b80011cfe00740258019001e000c2b98049043638dc2f48ebb04ae386c8c8800708de36ea00ec04b0032003c0018001001a00dc194831123364f3c5ee8aa5159a007400f80d7015a39fc9cb85730092086c02a401f801a003c0008003003200dc194804b03f62a9400e8311159a2f743cc801f02c24e5a00fc005001a2f74001800f0002006401b832900962a9400e87990afe0c44566832123be0c5c013801b003e066c073814d00521e946f6401f8036003400080192336025c7c0401d800a0c4401b8acd17ba477c09293cf23361ec4399801b015a2c0c2bf801f003a329a00fcb0315f20d3473b401981de000c007800d006e006448391d318a228e431d801f0056103401f80ad002615fc25f401f8032474c4838001063a008c106801f25f630aa011c01918a2000c009857f001e00040fd92150049007e00c800d006e28e4007800300024bec002890702fa474c8e7893d02e6095c2628ef3241a1cb43ca926c803313ac0008019042240ac521401989d6000c000800f001a00dc00c8bdd0652007c0158d1d0036008c6538c8b17fa3e140d6803b048d00ae3d88a388047006c056800d006e006400f812506522f740018001137215fc00ec0dd1cf612c40334019801e000c0068037006a00640be816b1de613143968795007e197431d8a3880330004006813f002f07ac1588015806e432462a40038006296a005c17d01e5000e0028b510166002c553800309d6000428a8e89160a005459f805701be093c616899a802b2c14744800f001a26445538003006e14540179363022613ac0008cf31d0200645c6801b138e03dc7c88bfe8017009c027400780160842001c027009e000c7448b85000a003401b8001015a39fc1068991001e2c1412b8b3f171a17a45c98049043638dc438800701d62d42003c065008d000e00a8e88800300045538e890006001c00ac0d71709001e002800300023a245538b0504ae003c5c291b10a4a012c5c98b3f171a18942828049003a001a001c00500023a245538b0504ae00344c88b51001e00dc001820715c22e4c31d82b909fa1db459f8019029a38bc5c680ff0e7a006c5d780788007296c000c0050046003c00680370022000c28a857f002a0abc390890700560c5c0008017009625842378135008a01041738a0926c600e200bc0050a2a15e418b801113fa0d347074015802a1db400280110006003c0118017005a0d342bf84d714b2081c707403da5060f02016c57f1496013459e4017802e095c0534017800a005401180030afe00440068037069a005c12b82770652021473b80298afe007c10383ca802f0654134800d006e009c159801726c609446c38e010f3e255c05481b9007a1e8a00bc2571b72003c04789df01a600b41468d1d00923a0a00ad1d30046000c2bf800f001a012c12b8017241a32843c98015005201361039214805317a4906800f001a00dc51c8a5324da269c02284c1098a058c8048876802b173401b8df31c262f0c51c8a5309da49b2001c0030a56004a001c04d002a008c007800d006e014459c81570176221c9b180031b722e0c8c3802880a3423c8d880d7167a2cec0f98ad0809b41443908907211e000200ac023002a01342b9804b16ee46c45ba404d8046003c006803700962dd456c908f23622de40768b76802b0f0c2758051082200340078023009a13ac01b801526c600e45c0806b0092015671b8bfd0be10056002801480a300140068023009a004401b818f0ae62e049b18039005d0136002801108de002c0224023801e31442c38bdd0046262c84780d70096263c4c08989142e05ac0234023800a003c008804d131a159c0558023069a2602026c005001a31442c38037009601340c6936300a207b4051404d800a00445ee8587001e008c4c0834d09ae010e12b898e8047161c628800f0046221c4c7403f8b9a32b201cc00d03da0dbc691402b8af2278c0268e048017002c09a4017801a00dc00d8781191200e44d9400f94be00140088b9b0096005c01582b9001a265401b803f1722044400d804300aa15fc0078b7f12d62a6402d8dcb00b225b404b825726c6043c0724059800a15fc0f780591685016e002804b132a015454c896b16fe005c2bf800f007e2e4400d802b0572015c0f78b431bda016607180ff00f2095c2768aa3172d015e0068cf3006e25b404d809720ee03dc159819080ab005c5c44043932a005c021403f802e00ac4ca8573001e00fc021c207171100fe4ca803f0e960fe45cb8257153100fe39f90611711003e074800e802f012c0028b7f002e002c008846f16c9005e8178017082100ae006803715c9003601f8027005622dc45188bb10da095c45a85cd009622bc0068045109a002c89a88b30bd2063c03d8e37025608ec689400d800a003201fc0271b2100ae0138d91000a010c01f809b0096009c03981650056221c653815b1145010e00280270086223c4368011117622c4453857f08161da44518d91247a0162021c027116d00fe013888f0632216c013c005004e012c0218010806b00140084027800a009c025818114a500be2378044804f) (q (ReplayFast.packedGroup 4 0x242c380ad19e600442e6804280130034003803712e100160028007003a012c0078001001a00dc004806f18a2004c679801112ea25dc4b9863700150046002863b0022002c4c44013801a00040038c51003a004c98a820d25f60052009c0070b0d0026003801d04ae161a003c01d0002001c1088257000a004c00680370002002473f800719e600740258019001e000c2f48017081a004456e8b770c76002a00bc005006e15cc31b8e370436004456c800b23e9004e0048001000e084400e8003001e01242e680868013001400e8001001a001c1088cf30096000c0fd800f0036004400485cd04ae2de45c1920d0afe005c02b816b02fa00b401e8ef280130014025800103f6004400d801d001a001c1088cf300122dd48bd801700ae05ac0be8b37018a00c2004c005003200040fd800f00060024008863b001a001c679801d0016004c2bf83190042007c26084c7098a011408d92152419007e00280090002001c006800f00060074679863b0022002c009857f0835002e00b816b02fa131491f8ef28013003401b800f000e014c00e800119e6012c00c800303f62b6c56c857f23ea005c004816a800f02b4002801d009600640078003000e007c18b87b1002228245bb825717160c6449c800b01ae2cec50b8046803f008c003800f0006) (ReplayFast.packedGroup 0 0x18c019800718a20014003801d0096003c0018001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32163 : (runProg 6 (evenMask 217) (s32163,get4 s32163 0) p32163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h69 h79 h84 h85 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s32163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4439 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z873,(R (R Z5238 u32 32) u96 96),Z873,Z873⟩,⟨(R u104 Z2069 104),Z5759,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u128 Z2909 128),Z7515,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4774,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5375 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2252 44),Z5864,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3352,(R Z7802 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z452,(R (R Z4905 u84 84) u90 90),Z452,Z452⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5514 u32 32) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩,⟨⟨Z620,(R (R (R Z5116 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨Z1818,(R (R Z5638 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2680,(R Z7136 u28 28),Z2680,Z2680⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4539,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z5277,Z942,Z942⟩,⟨(R u57 Z2089 57),(R Z5785 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4807,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1201,(R (R Z5396 u90 90) u127 127),Z1201,Z1201⟩,⟨Z2306,Z6731,Z2306,Z2306⟩,Z3413⟩,⟨⟨(R Z489 u90 90),(R (R Z4953 u32 32) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1572,(R (R Z5589 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2590,(R Z6891 u28 28),Z2590,Z2590⟩,Z3729⟩,⟨⟨(R u30 Z669 30),(R Z5136 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨Z2704,(R Z7248 u28 28),Z2704,Z2704⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5331 u90 90),Z982,Z982⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R Z5806 u127 127),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7694 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,Z4842,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5412 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z6772,Z2401,Z2401⟩,Z3470⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6931,Z2643,Z2643⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R Z5172 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u69 69),Z5687,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u85 Z2758 85),(R (R Z7354 u28 28) u98 98),(R u85 Z2758 85),(R u85 Z2758 85)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4743,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5352 u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z2235,Z5841,Z2235,Z2235⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7747 u28 28) u98 98),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4870,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1375,(R (R Z5440 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2449 u79 79),Z6805,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3568⟩,⟨⟨Z574,(R (R Z5072 u84 84) u127 127),Z574,Z574⟩,⟨Z1790,(R (R Z5622 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2664,(R Z6998 u28 28),Z2664,Z2664⟩,Z3823⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5192 u84 84) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5715,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2857,(R Z7450 u28 28),Z2857,Z2857⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4451 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z5242 u32 32) u96 96),Z882,Z882⟩,⟨(R u104 Z2073 104),Z5769,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u128 (R u104 Z2921 104) 128),(R Z7529 u28 28),(R u128 (R u104 Z2921 104) 128),(R u128 (R u104 Z2921 104) 128)⟩⟩,⟨⟨Z269,Z4778,Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5379 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2256 44),(R Z5868 u127 127),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3359,Z7831,Z3359,Z3359⟩⟩,⟨⟨Z461,Z4927,Z461,Z461⟩,⟨(R u85 Z1484 85),(R (R Z5518 u32 32) u96 96),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u121 Z2544 121),(R Z6856 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩,⟨⟨Z632,(R (R (R Z5120 u32 32) u84 84) u96 96),Z632,Z632⟩,⟨(R u44 Z1826 44),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2684,Z7173,Z2684,Z2684⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z5289,Z961,Z961⟩,⟨(R u121 Z2117 121),Z5791,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4828 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,(R Z5400 u90 90),Z1212,Z1212⟩,⟨(R (R Z2319 u46 46) u61 61),Z6741,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3420⟩,⟨⟨Z493,Z4975,Z493,Z493⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5594 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6895,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3737⟩,⟨⟨Z689,(R Z5150 u84 84),Z689,Z689⟩,⟨Z1899,Z5670,Z1899,Z1899⟩,⟨(R Z2714 u84 84),(R Z7256 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4647 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z5813 u127 127),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7705 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4847,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1293 30),(R (R Z5416 u90 90) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2408,Z6782,Z2408,Z2408⟩,Z3500⟩,⟨⟨Z546,Z5017,Z546,Z546⟩,⟨Z1724,(R (R Z5610 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2647,Z6940,Z2647,Z2647⟩,Z3784⟩,⟨⟨Z758,(R Z5178 u84 84),Z758,Z758⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5693,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2825,Z7404,Z2825,Z2825⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4751 u84 84),Z163,Z163⟩,⟨Z1076,(R Z5358 u90 90),Z1076,Z1076⟩,⟨(R Z2239 u108 108),(R Z5846 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7753 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4875 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5472 u127 127),Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u127 127),Z6811,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3575⟩,⟨⟨Z580,(R (R Z5082 u84 84) u90 90),Z580,Z580⟩,⟨Z1794,(R (R Z5626 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2668,Z7016,Z2668,Z2668⟩,Z3827⟩,⟨⟨(R u65 Z840 65),(R Z5202 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),Z5735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2872 u127 127),Z7459,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4462 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2077 104),Z5774,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2939 57),Z7564,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,(R Z4787 u90 90),Z288,Z288⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5383 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u44 Z2260 44),Z6713,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3376⟩,⟨⟨Z470,(R (R (R Z4939 u32 32) u90 90) u96 96),Z470,Z470⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5541 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2551 121),Z6867,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3671⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5124 u32 32) u84 84) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u44 Z1833 44),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2690,Z7193,Z2690,Z2690⟩,Z3883⟩⟩,⟨⟨⟨Z35,Z4594,Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5302 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),Z5797,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7616,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4832 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),(R Z5404 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,Z6750,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z517,(R (R Z4982 u32 32) u96 96),Z517,Z517⟩,⟨Z1659,(R (R Z5598 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2620,Z6901,Z2620,Z2620⟩,Z3752⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5154 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1905,Z5674,Z1905,Z1905⟩,⟨(R Z2718 u84 84),(R Z7269 u98 98),(R Z2718 u84 84),(R Z2718 u84 84)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4663,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u85 Z1053 85),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u44 Z2198 44),Z5817,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7734 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5432 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2417,Z6791,Z2417,Z2417⟩,Z3506⟩,⟨⟨Z551,Z5022,Z551,Z551⟩,⟨Z1735,(R (R Z5614 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2652,(R Z6961 u28 28),Z2652,Z2652⟩,Z3799⟩,⟨⟨(R Z783 u32 32),(R Z5183 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1977,Z5699,Z1977,Z1977⟩,⟨Z2831,Z7416,Z2831,Z2831⟩,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,(R Z4758 u84 84),Z182,Z182⟩,⟨(R u85 Z1105 85),(R (R Z5362 u90 90) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u44 Z2244 44),(R Z5851 u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3319,(R Z7767 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5493 u127 127),Z1389,Z1389⟩,⟨(R u128 (R u104 Z2488 104) 128),Z6830,(R u128 (R u104 Z2488 104) 128),(R u128 (R u104 Z2488 104) 128)⟩,Z3620⟩,⟨⟨Z589,(R (R (R Z5089 u32 32) u84 84) u96 96),Z589,Z589⟩,⟨Z1802,(R (R Z5630 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2672,Z7026,Z2672,Z2672⟩,Z3831⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5209 u32 32) u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u71 Z2023 71),(R Z5746 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2876 u127 127),Z7472,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5255,Z917,Z917⟩,⟨(R u104 Z2081 104),(R Z5778 u127 127),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2946 57),Z7581,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R Z4792 u90 90),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5391 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2266 44),Z6722,(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3386⟩,⟨⟨Z481,(R Z4946 u90 90),Z481,Z481⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5568,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6886,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3710⟩,⟨⟨Z654,(R Z5131 u84 84),Z654,Z654⟩,⟨(R u104 Z1851 104),(R (R Z5650 u32 32) u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2695,(R Z7217 u28 28),Z2695,Z2695⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4618 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R (R (R Z5314 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨Z2136,(R Z5801 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z7688 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4836 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5408 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6761,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z523,(R (R Z4986 u32 32) u96 96),Z523,Z523⟩,⟨(R u65 Z1698 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6923,Z2637,Z2637⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R Z5159 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u69 69),(R Z5679 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z7298,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1062 85),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z2230,(R Z5836 u127 127),Z2230,Z2230⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7741 u28 28) u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4866,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R (R Z5436 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2428,(R Z6798 u98 98),Z2428,Z2428⟩,Z3546⟩,⟨⟨(R u44 Z559 44),(R Z5061 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1773,(R (R Z5618 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2660,Z6990,Z2660,Z2660⟩,Z3805⟩,⟨⟨Z802,(R Z5187 u84 84),Z802,Z802⟩,⟨(R u7 Z1995 7),(R Z5704 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,Z7442,Z2851,Z2851⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4766 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R Z5371 u90 90),Z1129,Z1129⟩,⟨(R u44 Z2248 44),(R Z5856 u127 127),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3326,Z7779,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4889,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5510 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2507,(R (R Z6840 u28 28) u98 98),Z2507,Z2507⟩,Z3637⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5102 u32 32) u84 84) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1814,(R (R Z5634 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2676,Z7075,Z2676,Z2676⟩,Z3854⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5230,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u104 Z2061 104),Z5754,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7494,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4442 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R (R Z5239 u32 32) u96 96),Z875,Z875⟩,⟨(R u104 Z2070 104),(R Z5760 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2910 104),Z7519,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5376 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2253 44),(R Z5865 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3353,(R Z7817 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z453,(R (R (R Z4908 u32 32) u84 84) u96 96),Z453,Z453⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2538 121),(R Z6848 u98 98),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3645⟩,⟨⟨Z621,(R (R (R Z5117 u32 32) u84 84) u96 96),Z621,Z621⟩,⟨(R u44 Z1820 44),(R (R Z5639 u32 32) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2681,(R Z7145 u98 98),Z2681,Z2681⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4551 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z5278,Z943,Z943⟩,⟨(R u57 Z2095 57),Z5786,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4813 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1203 u32 32),(R Z5397 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2310,Z6733,Z2310,Z2310⟩,Z3415⟩,⟨⟨(R Z490 u90 90),(R (R Z4966 u32 32) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1574 u32 32),(R (R Z5591 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6892,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3732⟩,⟨⟨Z679,(R Z5144 u84 84),Z679,Z679⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨Z2706,(R Z7250 u28 28),Z2706,Z2706⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5334 u90 90),Z983,Z983⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5809,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3046 121),(R Z7695 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4844,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5413 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,Z6777,Z2402,Z2402⟩,Z3471⟩,⟨⟨Z543,Z4999,Z543,Z543⟩,⟨(R Z1706 u98 98),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2644,(R Z6936 u28 28),Z2644,Z2644⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R Z5173 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,Z5689,Z1924,Z1924⟩,⟨(R u85 Z2761 85),(R Z7355 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4744,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5353 u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2236 u108 108),(R Z5842 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7748 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4871,Z387,Z387⟩,⟨Z1376,(R (R Z5441 u32 32) u96 96),Z1376,Z1376⟩,⟨(R (R Z2450 u79 79) u127 127),Z6807,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3569⟩,⟨⟨Z575,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z575,Z575⟩,⟨Z1791,(R (R Z5623 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2665,(R Z6999 u28 28),Z2665,Z2665⟩,Z3824⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5719,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2858,(R Z7451 u28 28),Z2858,Z2858⟩,(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4455 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R (R Z5243 u32 32) u96 96),Z897,Z897⟩,⟨(R u104 Z2074 104),Z5771,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u128 Z2922 128),(R Z7530 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z270,Z4782,Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5380 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2257 44),Z5869,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3372,Z7832,Z3372,Z3372⟩⟩,⟨⟨Z462,Z4930,Z462,Z462⟩,⟨(R u85 Z1487 85),(R (R Z5519 u32 32) u96 96),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2547 121),(R Z6860 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z635,(R (R (R Z5121 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨(R u44 Z1827 44),(R (R Z5643 u32 32) u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2685,Z7179,Z2685,Z2685⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4586 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5292,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),Z5793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7603,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4829 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1224,(R Z5401 u90 90),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6745,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z503,(R (R Z4979 u32 32) u96 96),Z503,Z503⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5595 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6898,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3738⟩,⟨⟨(R Z699 u94 94),(R Z5151 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1900,(R Z5671 u127 127),Z1900,Z1900⟩,⟨(R Z2715 u84 84),Z7258,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z994 u28 28),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z7715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4848 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1294 30),(R (R Z5417 u90 90) u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2411,(R Z6783 u28 28),Z2411,Z2411⟩,Z3501⟩,⟨⟨Z547,Z5018,Z547,Z547⟩,⟨Z1726,(R (R Z5611 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2648,Z6946,Z2648,Z2648⟩,Z3786⟩,⟨⟨Z771,(R Z5180 u84 84),Z771,Z771⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5695,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2826,Z7409,Z2826,Z2826⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4752 u84 84) u90 90),Z164,Z164⟩,⟨(R u30 Z1087 30),(R Z5359 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2240 u108 108),Z5847,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z7756 u28 28),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z5474,Z1385,Z1385⟩,⟨Z2454,Z6816,Z2454,Z2454⟩,Z3609⟩,⟨⟨Z583,(R (R Z5085 u84 84) u90 90),Z583,Z583⟩,⟨Z1796,(R (R Z5627 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2669,Z7019,Z2669,Z2669⟩,Z3828⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5203 u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2873 u127 127),(R Z7461 u98 98),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4463 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5248,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2078 104),Z5775,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2940 57),Z7566,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R Z4789 u90 90),Z289,Z289⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5388 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u44 Z2261 44),Z6717,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3382⟩,⟨⟨Z473,(R Z4942 u90 90),Z473,Z473⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5547,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2556,Z6883,Z2556,Z2556⟩,Z3675⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1834,(R (R Z5647 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2692,Z7195,Z2692,Z2692⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5303,Z969,Z969⟩,⟨(R u121 Z2126 121),Z5798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z7630,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4833 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5405 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,(R Z6754 u28 28),Z2336,Z2336⟩,Z3428⟩,⟨⟨Z518,(R (R Z4983 u32 32) u96 96),Z518,Z518⟩,⟨(R u1 Z1663 1),(R (R Z5599 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6908,Z2623,Z2623⟩,Z3754⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5155 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1908,Z5675,Z1908,Z1908⟩,⟨Z2719,Z7275,Z2719,Z2719⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z4666,Z88,Z88⟩,⟨(R u85 Z1054 85),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2204,Z5820,Z2204,Z2204⟩,⟨(R u128 Z3102 128),(R Z7738 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5433 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2423,Z6793,Z2423,Z2423⟩,Z3512⟩,⟨⟨(R u44 Z553 44),Z5045,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1736,(R (R Z5615 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2656,Z6965,Z2656,Z2656⟩,Z3800⟩,⟨⟨Z795,(R Z5184 u84 84),Z795,Z795⟩,⟨(R u7 Z1990 7),Z5700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z7421,Z2836,Z2836⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,(R Z4761 u84 84),Z185,Z185⟩,⟨(R u85 Z1108 85),(R Z5363 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u44 Z2245 44),(R Z5852 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3322,(R Z7768 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),Z4886,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5502 u127 127),Z1390,Z1390⟩,⟨(R u104 Z2489 104),Z6832,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3632⟩,⟨⟨(R Z594 u108 108),(R Z5092 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1805,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1805,Z1805⟩,⟨Z2673,Z7035,Z2673,Z2673⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R Z5222 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2057 104),Z5750,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2877 u127 127),Z7488,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4478,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5268,Z926,Z926⟩,⟨(R u104 Z2082 104),Z5781,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R Z4793 u90 90),Z293,Z293⟩,⟨Z1182,(R Z5393 u90 90),Z1182,Z1182⟩,⟨(R u44 Z2267 44),Z6724,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3388⟩,⟨⟨Z484,(R Z4947 u90 90),Z484,Z484⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5569,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6887,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3713⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨Z1854,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1854,Z1854⟩,⟨Z2698,Z7220,Z2698,Z2698⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4619 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5318 u90 90),Z976,Z976⟩,⟨(R u44 Z2138 44),Z5802,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z3031 57),(R (R Z7689 u28 28) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5409 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6766,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3445⟩,⟨⟨Z529,(R (R Z4987 u32 32) u96 96),Z529,Z529⟩,⟨(R u65 Z1700 65),(R (R Z5603 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2638,Z6925,Z2638,Z2638⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5160 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u69 69),Z5680,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z7300,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4738 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1064 85),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2232,(R Z5837 u127 127),Z2232,Z2232⟩,⟨Z3231,(R (R Z7742 u28 28) u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4867 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1370,(R (R Z5437 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2429,Z6799,Z2429,Z2429⟩,Z3547⟩,⟨⟨(R u44 Z561 44),(R Z5064 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1787,(R (R Z5619 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2661,(R Z6992 u28 28),Z2661,Z2661⟩,Z3806⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5189 u84 84) u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u7 Z1996 7),Z5705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,(R (R Z7445 u28 28) u98 98),Z2852,Z2852⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4768 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2249 44),Z5860,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3328,Z7794,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4891,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1430,(R (R Z5511 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3639⟩,⟨⟨(R Z598 u108 108),(R Z5106 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1815,(R (R Z5635 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2677,(R Z7097 u28 28),Z2677,Z2677⟩,Z3858⟩,⟨⟨Z864,(R (R Z5235 u32 32) u96 96),Z864,Z864⟩,⟨(R u104 Z2062 104),Z5755,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7499,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4443 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5240 u32 32) u96 96),Z877,Z877⟩,⟨(R u104 Z2071 104),Z5761,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u128 (R u104 Z2912 104) 128),Z7520,(R u128 (R u104 Z2912 104) 128),(R u128 (R u104 Z2912 104) 128)⟩⟩,⟨⟨Z247,Z4776,Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5377 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2254 44),Z5866,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3355,Z7821,Z3355,Z3355⟩⟩,⟨⟨Z456,(R Z4911 u84 84),Z456,Z456⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5516 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),Z6849,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨Z625,(R (R (R Z5118 u32 32) u84 84) u96 96),Z625,Z625⟩,⟨Z1821,(R (R Z5640 u32 32) u96 96),Z1821,Z1821⟩,⟨Z2682,Z7160,Z2682,Z2682⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4554,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z5282,Z954,Z954⟩,⟨(R u121 Z2112 121),(R Z5788 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4826 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R Z5398 u90 90),Z1205,Z1205⟩,⟨(R (R Z2316 u46 46) u61 61),Z6735,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R Z491 u90 90),Z4969,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1590,(R (R Z5592 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6893 u98 98),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3733⟩,⟨⟨Z680,(R Z5146 u84 84),Z680,Z680⟩,⟨Z1893,Z5666,Z1893,Z1893⟩,⟨Z2709,(R Z7254 u28 28),Z2709,Z2709⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z5335 u90 90),Z986,Z986⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5810 u127 127),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u121 Z3047 121),(R Z7696 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4845,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z5414 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2404,Z6779,Z2404,Z2404⟩,Z3472⟩,⟨⟨(R Z544 u79 79),Z5013,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1714,(R (R Z5608 u32 32) u96 96),Z1714,Z1714⟩,⟨Z2645,Z6937,Z2645,Z2645⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5176 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z5691,Z1931,Z1931⟩,⟨(R u85 Z2764 85),(R Z7359 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z141,Z4747,Z141,Z141⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5354 u90 90),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z2237 u108 108),Z5844,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7751 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1377,Z1377⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6808 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3570⟩,⟨⟨Z577,(R (R Z5078 u84 84) u90 90),Z577,Z577⟩,⟨Z1792,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1792,Z1792⟩,⟨Z2666,Z7003,Z2666,Z2666⟩,Z3825⟩,⟨⟨Z811,(R Z5198 u90 90),Z811,Z811⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5723,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2863,(R Z7452 u28 28),Z2863,Z2863⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4458 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R (R Z5244 u32 32) u96 96),Z909,Z909⟩,⟨(R u104 Z2075 104),Z5772,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2923 104),Z7537,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z284,(R Z4783 u127 127),Z284,Z284⟩,⟨(R u71 Z1165 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2258 44),(R Z5871 u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3373,Z7841,Z3373,Z3373⟩⟩,⟨⟨Z464,Z4931,Z464,Z464⟩,⟨(R u85 Z1490 85),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u121 Z2548 121),(R Z6861 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z644,(R (R (R Z5122 u32 32) u84 84) u96 96),Z644,Z644⟩,⟨Z1828,(R (R Z5644 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2686,Z7188,Z2686,Z2686⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4587 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5296,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),Z5794,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,(R Z7605 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4830 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5402 u90 90) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2321 u61 61),Z6746,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3424⟩,⟨⟨Z514,(R (R Z4980 u32 32) u96 96),Z514,Z514⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5596 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2613,Z6899,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5152 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1902,Z5672,Z1902,Z1902⟩,⟨(R Z2716 u84 84),Z7262,(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1050 85),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u44 Z2194 44),(R Z5815 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3060 121),Z7716,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R (R Z5418 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2413,Z6784,Z2413,Z2413⟩,Z3503⟩,⟨⟨Z548,Z5019,Z548,Z548⟩,⟨Z1729,(R (R Z5612 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2649,Z6957,Z2649,Z2649⟩,Z3787⟩,⟨⟨(R Z779 u32 32),(R Z5181 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u104 Z1954 104),Z5696,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2827,Z7412,Z2827,Z2827⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4755 u32 32) u84 84) u96 96),Z165,Z165⟩,⟨Z1088,(R Z5360 u90 90),Z1088,Z1088⟩,⟨Z2241,Z5848,Z2241,Z2241⟩,⟨Z3317,(R Z7757 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z5479,Z1386,Z1386⟩,⟨(R u44 Z2461 44),Z6817,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3611⟩,⟨⟨Z584,(R (R Z5086 u84 84) u90 90),Z584,Z584⟩,⟨Z1797,(R (R Z5628 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2670,Z7020,Z2670,Z2670⟩,Z3829⟩,⟨⟨(R u65 Z845 65),(R Z5204 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z5744,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2874,(R Z7466 u98 98),Z2874,Z2874⟩,(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5249,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2079 104),Z5776,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2941 57),(R Z7578 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,(R Z4790 u90 90),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5389 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2262 44),Z6718,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3384⟩,⟨⟨Z477,(R Z4943 u90 90),Z477,Z477⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5555,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,Z3677⟩,⟨⟨Z652,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z652,Z652⟩,⟨(R u44 Z1838 44),(R (R Z5648 u32 32) u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2693,Z7199,Z2693,Z2693⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4607,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z5304,Z971,Z971⟩,⟨(R u121 Z2128 121),Z5799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7631,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4834 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5406 u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2339,(R Z6756 u98 98),Z2339,Z2339⟩,Z3430⟩,⟨⟨Z519,(R (R Z4984 u32 32) u96 96),Z519,Z519⟩,⟨(R u1 Z1666 1),(R (R Z5600 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6911,Z2632,Z2632⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R (R Z5156 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1911,Z5677,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z7276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1056 85),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2207,Z5821,Z2207,Z2207⟩,⟨(R u128 Z3104 128),(R Z7739 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4864,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1363 u28 28),(R (R Z5434 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2426,Z6795,Z2426,Z2426⟩,Z3515⟩,⟨⟨(R u44 Z555 44),Z5048,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1737,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1737,Z1737⟩,⟨Z2657,Z6968,Z2657,Z2657⟩,Z3801⟩,⟨⟨Z797,(R Z5185 u84 84),Z797,Z797⟩,⟨(R u7 Z1992 7),(R Z5701 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,(R Z7434 u28 28),Z2848,Z2848⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4762 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,(R Z5364 u90 90),Z1114,Z1114⟩,⟨(R u44 Z2246 44),Z5854,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3323,(R Z7769 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),Z4887,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5508 u127 127),Z1391,Z1391⟩,⟨(R u128 Z2490 128),Z6837,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3633⟩,⟨⟨(R Z595 u108 108),(R Z5095 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1808,(R (R Z5632 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2674,(R Z7043 u28 28),Z2674,Z2674⟩,Z3835⟩,⟨⟨(R u65 Z853 65),Z5225,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2058 104),(R Z5752 u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2878,Z7490,Z2878,Z2878⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5270,Z938,Z938⟩,⟨Z2083,(R Z5782 u127 127),Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7588 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4796 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1189,(R Z5394 u90 90),Z1189,Z1189⟩,⟨(R u44 Z2268 44),Z6725,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3390⟩,⟨⟨(R Z487 u90 90),(R Z4948 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1553,Z5584,Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z6888,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3725⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨(R u104 Z1863 104),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2700,Z7224,Z2700,Z2700⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4623,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R (R (R Z5327 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨(R u44 Z2151 44),Z5803,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3032 57),(R Z7690 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4839,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5410 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6768,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3446⟩,⟨⟨Z535,(R (R Z4988 u32 32) u96 96),Z535,Z535⟩,⟨(R u65 Z1701 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6926,Z2640,Z2640⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5163 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u69 69),Z5682,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7322 u28 28),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1067 85),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z2233,Z5838,Z2233,Z2233⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7745 u28 28) u98 98),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R (R Z5438 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2432,Z6803,Z2432,Z2432⟩,Z3550⟩,⟨⟨(R u44 Z564 44),(R Z5067 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1788,(R (R Z5620 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2662,(R Z6994 u28 28),Z2662,Z2662⟩,Z3808⟩,⟨⟨(R Z806 u79 79),(R Z5190 u84 84),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u7 Z1997 7),(R Z5707 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,(R Z7446 u28 28),Z2854,Z2854⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4771 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5373 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2250 44),(R Z5861 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3335,(R Z7797 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z436,(R Z4893 u127 127),Z436,Z436⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5512 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),(R Z6845 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨Z599,(R Z5111 u84 84),Z599,Z599⟩,⟨Z1816,(R (R Z5636 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2678,(R Z7128 u28 28),Z2678,Z2678⟩,Z3859⟩,⟨⟨Z866,(R (R Z5236 u32 32) u96 96),Z866,Z866⟩,⟨(R u104 Z2067 104),Z5756,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2903 u40 40) u64 64),Z7500,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4450 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5241 u32 32) u96 96),Z879,Z879⟩,⟨(R u104 Z2072 104),Z5768,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2914 104),(R Z7522 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z268,Z4777,Z268,Z268⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5378 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u44 Z2255 44),(R Z5867 u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3357,Z7830,Z3357,Z3357⟩⟩,⟨⟨Z459,(R (R Z4924 u32 32) u96 96),Z459,Z459⟩,⟨Z1447,(R (R Z5517 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z6854,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨Z631,(R (R (R Z5119 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1822,(R (R Z5641 u32 32) u96 96),Z1822,Z1822⟩,⟨Z2683,Z7172,Z2683,Z2683⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4562,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5288,Z958,Z958⟩,⟨(R u121 Z2115 121),Z5790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z7595 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4827 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u32 32),(R Z5399 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3418⟩,⟨⟨(R Z492 u90 90),Z4970,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6894,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3735⟩,⟨⟨Z683,(R Z5148 u84 84),Z683,Z683⟩,⟨Z1897,Z5669,Z1897,Z1897⟩,⟨Z2713,(R Z7255 u28 28),Z2713,Z2713⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4646 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5336 u90 90),Z989,Z989⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5812,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u121 Z3048 121),Z7703,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4846,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5415 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,Z6780,Z2407,Z2407⟩,Z3498⟩,⟨⟨(R Z545 u79 79),Z5015,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1723,(R (R Z5609 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2646,Z6939,Z2646,Z2646⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R (R Z5177 u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5692 u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7398,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z162,Z4748,Z162,Z162⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5356 u90 90),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z2238 u108 108),Z5845,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7752 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5463 u127 127),Z1379,Z1379⟩,⟨(R (R Z2452 u79 79) u127 127),Z6809,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3572⟩,⟨⟨Z578,(R (R Z5080 u84 84) u90 90),Z578,Z578⟩,⟨Z1793,(R (R Z5625 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2667,(R Z7009 u98 98),Z2667,Z2667⟩,Z3826⟩,⟨⟨(R u1 Z814 1),(R Z5201 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R Z5724 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z7454,Z2864,Z2864⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4459 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5245 u32 32) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2076 104),(R Z5773 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u128 (R u104 Z2924 104) 128),(R Z7544 u98 98),(R u128 (R u104 Z2924 104) 128),(R u128 (R u104 Z2924 104) 128)⟩⟩,⟨⟨Z287,(R (R (R Z4786 u32 32) u90 90) u96 96),Z287,Z287⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5382 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u44 Z2259 44),(R Z5872 u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3375,Z7852,Z3375,Z3375⟩⟩,⟨⟨Z467,Z4932,Z467,Z467⟩,⟨(R (R Z1496 u94 94) u125 125),Z5529,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z6866,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u44 Z1832 44),(R (R Z5645 u32 32) u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2689,(R Z7192 u28 28),Z2689,Z2689⟩,Z3882⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4590,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z967 u84 84),Z5300,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z7615,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4831 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5403 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2332,Z6747,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z515,(R (R Z4981 u32 32) u96 96),Z515,Z515⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2619,Z6900,Z2619,Z2619⟩,Z3750⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5153 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1903,Z5673,Z1903,Z1903⟩,⟨(R Z2717 u84 84),(R Z7265 u98 98),(R Z2717 u84 84),(R Z2717 u84 84)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4659,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1051 85),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u44 Z2196 44),(R Z5816 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3071,(R (R Z7733 u28 28) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5431 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2415,Z6786,Z2415,Z2415⟩,Z3505⟩,⟨⟨(R u44 Z550 44),(R Z5020 u127 127),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1734,(R (R Z5613 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2651,Z6960,Z2651,Z2651⟩,Z3789⟩,⟨⟨Z780,(R (R Z5182 u84 84) u127 127),Z780,Z780⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5698,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4756 u84 84),Z166,Z166⟩,⟨(R u85 Z1103 85),(R Z5361 u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u44 Z2243 44),Z5850,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3318,(R Z7766 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4882 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5480 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6829 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3613⟩,⟨⟨Z586,(R (R (R Z5087 u84 84) u90 90) u127 127),Z586,Z586⟩,⟨Z1799,(R (R Z5629 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2671,Z7024,Z2671,Z2671⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R Z5207 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2875 u127 127),Z7468,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5254,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z2080 104),Z5777,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2945 57),Z7579,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R Z4791 u90 90),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5390 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2264 44),Z6720,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3385⟩,⟨⟨Z479,(R Z4944 u90 90),Z479,Z479⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5566,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,Z3708⟩,⟨⟨Z653,(R Z5129 u84 84),Z653,Z653⟩,⟨(R u104 Z1850 104),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2694,Z7212,Z2694,Z2694⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5307,Z973,Z973⟩,⟨Z2131,Z5800,Z2131,Z2131⟩,⟨(R u57 Z3029 57),Z7632,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4835 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z5407 u90 90) u127 127),Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z6757,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3441⟩,⟨⟨Z522,(R (R Z4985 u32 32) u96 96),Z522,Z522⟩,⟨(R u1 Z1672 1),(R (R Z5601 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z6922 u28 28),Z2635,Z2635⟩,Z3759⟩,⟨⟨(R u7 Z710 7),(R Z5158 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,Z5678,Z1914,Z1914⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7290,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1058 85),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2226,(R Z5827 u127 127),Z2226,Z2226⟩,⟨(R u128 Z3115 128),(R Z7740 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4865,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R (R Z5435 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2427,(R Z6796 u28 28),Z2427,Z2427⟩,Z3545⟩,⟨⟨Z557,(R (R (R Z5060 u32 32) u84 84) u96 96),Z557,Z557⟩,⟨Z1765,(R (R Z5617 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2658,Z6969,Z2658,Z2658⟩,Z3803⟩,⟨⟨Z799,(R (R Z5186 u84 84) u127 127),Z799,Z799⟩,⟨(R u7 Z1993 7),Z5703,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,Z7437,Z2850,Z2850⟩,Z4238⟩⟩,⟨⟨⟨Z189,(R Z4765 u84 84),Z189,Z189⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5366 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2247 44),Z5855,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3325,(R Z7774 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4888 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R Z5509 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u128 (R u104 Z2500 104) 128),(R Z6839 u28 28),(R u128 (R u104 Z2500 104) 128),(R u128 (R u104 Z2500 104) 128)⟩,Z3635⟩,⟨⟨(R Z596 u108 108),(R Z5097 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1813,(R (R Z5633 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2675,(R Z7072 u28 28),Z2675,Z2675⟩,Z3837⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5229,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u104 Z2059 104),Z5753,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2885,(R Z7491 u28 28),Z2885,Z2885⟩,(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4523,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5275,Z940,Z940⟩,⟨(R u57 Z2086 57),Z5784,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4800 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1195,(R Z5395 u90 90),Z1195,Z1195⟩,⟨Z2295,Z6729,Z2295,Z2295⟩,Z3412⟩,⟨⟨Z488,(R Z4949 u90 90),Z488,Z488⟩,⟨Z1566,(R (R Z5588 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2586 u54 54) u58 58),Z6890,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3727⟩,⟨⟨(R u30 Z666 30),(R Z5135 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5661,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2703,Z7245,Z2703,Z2703⟩,(R (R Z3998 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4630,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z5330 u90 90),Z980,Z980⟩,⟨(R (R Z2161 u46 46) u58 58),Z5805,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R Z7691 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4840,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z5411 u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2347 u125 125),Z6770,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R Z540 u79 79),(R (R Z4989 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6929,Z2642,Z2642⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5167 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u69 69),(R Z5686 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2757,(R Z7353 u28 28),Z2757,Z2757⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4742,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2234,Z5840,Z2234,Z2234⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7746 u28 28) u98 98),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4869,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1373,(R (R Z5439 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2438,Z6804,Z2438,Z2438⟩,Z3564⟩,⟨⟨Z573,(R Z5070 u84 84),Z573,Z573⟩,⟨Z1789,(R (R Z5621 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2663,(R Z6995 u28 28),Z2663,Z2663⟩,Z3818⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5191 u84 84) u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5711,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2855,(R Z7447 u28 28),Z2855,Z2855⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4772,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5374 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2251 44),(R Z5862 u127 127),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R Z7801 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5513 u32 32) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6846 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨Z609,(R (R (R Z5115 u32 32) u84 84) u96 96),Z609,Z609⟩,⟨Z1817,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1817,Z1817⟩,⟨Z2679,(R Z7134 u28 28),Z2679,Z2679⟩,Z3860⟩,⟨⟨Z868,(R (R Z5237 u32 32) u96 96),Z868,Z868⟩,⟨(R u104 Z2068 104),Z5758,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z7512 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R (R Z4434 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32163 ok32163)
