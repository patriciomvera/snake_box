import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s16037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8191246156226359771144) (lf 90117) (lf 90117)) (lf 26941055082509) (lf 999920078253801626) (lf 1080989262411497483)) (node (node (lf 95118293049477) (lf 891794097059708948) (lf 95118293049477) (lf 95118293049477)) (lf 12349513906) (lf 130857656139978) (lf 1053968767111708700)) (node (node (lf 30238650343447) (lf 7453250305681208459296) (lf 30238650343447) (lf 30238650343447)) (lf 1153027619828400288) (lf 3211535) (lf 1026926274868412480)) (node (node (lf 14966579351) (lf 999907975907491910) (lf 14966579351) (lf 14966579351)) (lf 121510062301381) (lf 3309935) (lf 9127657480))) (node (node (node (lf 1335431) (lf 6272613637970259607564) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 1585320401457250336) (lf 94564442800152)) (node (node (lf 1433745) (lf 720658410730946582) (lf 1433745) (lf 1433745)) (lf 9076653869361651925158) (lf 1080995317913600174) (lf 128657491591212)) (node (node (lf 102815008792731) (lf 12348882980) (lf 102815008792731) (lf 102815008792731)) (lf 15369543875) (lf 3244321) (lf 125352379449416)) (node (lf 864779649745649808) (lf 7449731143) (lf 9059893259) (lf 6272523563778688778248))) (node (node (node (lf 13221568645) (lf 891813890684928012) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126800) (lf 195719848296484) (lf 1080976068271767576)) (node (node (lf 5436088337) (lf 1071957876451164182) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 2023603) (lf 128657491656756)) (node (node (lf 15944730714125) (lf 101166881767472) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874311) (lf 3506485) (lf 13691191372)) (node (lf 12282290339) (lf 62127843434569) (lf 102266124468235) (lf 675614717875765256))) (node (node (node (lf 9740205138888510980100) (lf 7305604288900155785236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607889) (lf 1071983720075411622) (lf 774704905868115996)) (node (node (lf 10134659219) (lf 6494001596149522546714) (lf 10134659219) (lf 10134659219)) (lf 1581121) (lf 3252619) (lf 14631256184)) (node (node (lf 2214846487) (lf 114361558171728) (lf 2214846487) (lf 2214846487)) (lf 129206509461699) (lf 3293511) (lf 1035953266674679908)) (node (lf 102816082665643) (lf 1810629) (lf 131953878499339) (lf 7305676339897124077576)))) (node (node (node (node (lf 155659) (lf 936823496263729160) (lf 155659) (lf 155659)) (lf 11812577450) (lf 14832853149) (lf 15435874315)) (node (node (lf 774704907479523460) (lf 5903651740395191353366) (lf 774704907479523460) (lf 774704907479523460)) (lf 1499191) (lf 1957999) (lf 10469965852)) (node (node (lf 12282159251) (lf 936849888300892192) (lf 12282159251) (lf 12282159251)) (lf 5033746499) (lf 3162391) (lf 1053967670015983680)) (node (lf 35736342732825) (lf 990906280989769868) (lf 3252619) (lf 114358605185036))) (node (node (node (lf 1597603) (lf 7674566187574735667212) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 15369789635) (lf 98964099989528)) (node (node (lf 1695879) (lf 7305658333195195957270) (lf 1695879) (lf 1695879)) (lf 106115288719541) (lf 62129856716849) (lf 11543511084)) (node (node (lf 120409073885339) (lf 7305793449980110340134) (lf 120409073885339) (lf 120409073885339)) (lf 15369543813) (lf 3162411) (lf 15435874376)) (node (lf 2886000675) (lf 14966989007) (lf 105562176487448) (lf 828743704423596040))) (node (node (node (lf 882786900221427845) (lf 7453376395475658784780) (lf 882786900221427845) (lf 882786900221427845)) (lf 12953460911) (lf 1876164) (lf 131948912312344)) (node (node (lf 11879456909) (lf 7674737329858134196246) (lf 11879456909) (lf 11879456909)) (lf 1432179870104141854) (lf 16577781943) (lf 126455917625396)) (node (node (lf 1279038238836817932) (lf 882802290967740464) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535120437257) (lf 3162431) (lf 15705260152)) (node (lf 12416589991) (lf 53331750395921) (lf 128654403534859) (lf 693629116385280008))) (node (node (node (lf 221195) (lf 828750302298767380) (lf 221195) (lf 221195)) (lf 12148170899) (lf 66527500755045) (lf 8412580074508629049372)) (node (node (lf 12013756563) (lf 8781442897289941483546) (lf 12013756563) (lf 12013756563)) (lf 175926222913568) (lf 3482023) (lf 128658162794596)) (node (node (lf 4228112411) (lf 7674737351848366751806) (lf 4228112411) (lf 4228112411)) (lf 1053955576194228418) (lf 3391821) (lf 131956697071716)) (node (lf 102816082649251) (lf 1827015) (lf 12885426187) (lf 7674638242969750470664)))) (node (node (node (node (lf 548883) (lf 666609717644263436) (lf 548883) (lf 548883)) (lf 11812577420) (lf 1826911) (lf 16107044875)) (node (node (lf 918828892453707908) (lf 7453178242589612261398) (lf 918828892453707908) (lf 918828892453707908)) (lf 170428463505430) (lf 132507192090831) (lf 100067101294636)) (node (node (lf 13745439023113) (lf 7674728328156437577760) (lf 13745439023113) (lf 13745439023113)) (lf 13624729795) (lf 3293463) (lf 112158239719496)) (node (lf 53330676293657) (lf 5436465227) (lf 3449251) (lf 10738270240))) (node (node (node (lf 2483101701) (lf 828755799320117260) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 15504007331) (lf 128655745875992)) (node (node (lf 927837191354318982) (lf 828759098526138390) (lf 927837191354318982) (lf 927837191354318982)) (lf 105565532897460) (lf 141303419363537) (lf 131952938975276)) (node (node (lf 837756402579759250) (lf 7305703380186586021930) (lf 837756402579759250) (lf 837756402579759250)) (lf 12027736546106338197510) (lf 3440941) (lf 983112)) (node (lf 12013887651) (lf 16040714443) (lf 125353386082328) (lf 7674512142180183867400))) (node (node (node (lf 319495) (lf 909804097522712588) (lf 319495) (lf 319495)) (lf 11879686289) (lf 57731273252903) (lf 15301640216)) (node (node (lf 14026940553) (lf 720660605190799386) (lf 14026940553) (lf 14026940553)) (lf 106115691405471) (lf 3080313) (lf 12483739702)) (node (node (lf 86322065875085) (lf 909831590682116158) (lf 86322065875085) (lf 86322065875085)) (lf 12175202411205714526218) (lf 3440961) (lf 15301640288)) (node (lf 101166882275464) (lf 132505178595533) (lf 119858847449099) (lf 7305631303900850290696))) (node (node (node (lf 42334217805837) (lf 720657311219318804) (lf 42334217805837) (lf 42334217805837)) (lf 12550824099) (lf 66527500755017) (lf 10469572636)) (node (node (lf 99516339626131) (lf 101165405372442) (lf 99516339626131) (lf 99516339626131)) (lf 141300197744801) (lf 3211529) (lf 15436562534)) (node (node (lf 10805829787) (lf 7674737355146901635140) (lf 10805829787) (lf 10805829787)) (lf 44535388921869) (lf 3408225) (lf 1080990362460094566)) (node (lf 837765199746654370) (lf 1630359) (lf 589835) (lf 101164197412872)))) (node (node (node (node (lf 1204357) (lf 6272586616372495335436) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 122610177917086) (lf 128653329661976)) (node (node (lf 647179) (lf 7010483406417541988374) (lf 647179) (lf 647179)) (lf 135802505339063) (lf 131407411994831) (lf 1053947877464211500)) (node (node (lf 1269787) (lf 909815092638990368) (lf 1269787) (lf 1269787)) (lf 1613893) (lf 3195163) (lf 8053850184)) (node (lf 106113677893777) (lf 5302214727) (lf 3187075) (lf 1507432))) (node (node (node (lf 2483200005) (lf 7674611223571009454092) (lf 2483200005) (lf 2483200005)) (lf 35737416622125) (lf 1876069) (lf 6443040792)) (node (node (lf 2214731785) (lf 882806692101259286) (lf 2214731785) (lf 2214731785)) (lf 104466155454634) (lf 132507124760752) (lf 105565196386356)) (node (node (lf 981886983952621714) (lf 7674737340853250474026) (lf 981886983952621714) (lf 981886983952621714)) (lf 1035941177349128326) (lf 3309873) (lf 1053968770332934220)) (node (lf 10773348923200854310916) (lf 8781650092566125297862) (lf 9060679704) (lf 828744803935240200))) (node (node (node (lf 1368199) (lf 7305586274501646270484) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 135805726941383) (lf 983064)) (node (node (lf 1204243) (lf 7231844337501482516506) (lf 1204243) (lf 1204243)) (lf 864796144299327646) (lf 17248952513) (lf 1523784)) (node (node (lf 990879889489084556) (lf 107764488405060) (lf 990879889489084556) (lf 990879889489084556)) (lf 120410282221763) (lf 3162439) (lf 131949449314400)) (node (lf 101166882275464) (lf 1080978823360118928) (lf 112162668904459) (lf 7231871349203642138632))) (node (node (node (lf 112709673787525) (lf 101165002719252) (lf 112709673787525) (lf 112709673787525)) (lf 20669964308) (lf 66528037642313) (lf 128653330219036)) (node (node (lf 10537312389) (lf 891797395594592282) (lf 10537312389) (lf 10537312389)) (lf 141300197630113) (lf 3178765) (lf 1523832)) (node (node (lf 10671579287) (lf 936856481612562500) (lf 10671579287) (lf 10671579287)) (lf 1495239061920055308) (lf 3391845) (lf 16107110512)) (node (lf 1417261) (lf 122610379350171) (lf 126452897726560) (lf 882780300735184904))))) (node (node (node (node (node (lf 155653) (lf 891787499989942280) (lf 155653) (lf 155653)) (lf 1351106279510458380) (lf 120960977551514) (lf 15301640203)) (node (node (lf 112710479093893) (lf 909808495569223700) (lf 112710479093893) (lf 112710479093893)) (lf 101167217918100) (lf 130857656139946) (lf 126454307012636)) (node (node (lf 84022336846697872777953286) (lf 882806692772347936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1597507) (lf 3244303) (lf 128655746138176)) (node (node (lf 14966841503) (lf 1071965570348154950) (lf 14966841503) (lf 14966841503)) (lf 114912724033677) (lf 3342703) (lf 81373255860236))) (node (node (node (lf 1597575) (lf 828750301761896460) (lf 1597575) (lf 1597575)) (lf 11879702699) (lf 193520556703776) (lf 128654403534872)) (node (node (lf 1695889) (lf 8781370837496880168982) (lf 1695889) (lf 1695889)) (lf 9076653869361651925142) (lf 1080995317645164718) (lf 14631141420)) (node (node (lf 120407194837147) (lf 936857579513495588) (lf 120407194837147) (lf 120407194837147)) (lf 15369609413) (lf 3309861) (lf 15301640264)) (node (lf 105563922088080) (lf 7449862223) (lf 9060483083) (lf 7305541231908302716936))) (node (node (node (lf 10000375941) (lf 909828289194442764) (lf 10000375941) (lf 10000375941)) (lf 11879702701) (lf 1603338648727093284) (lf 1785880)) (node (node (lf 5436219409) (lf 7305793441184017317910) (lf 5436219409) (lf 5436219409)) (lf 35738356211759) (lf 1859763) (lf 14631206964)) (node (node (lf 18143888187405) (lf 7305766433879904206896) (lf 18143888187405) (lf 18143888187405)) (lf 44535120453641) (lf 3522869) (lf 1785952)) (node (lf 15503515811) (lf 53331750395977) (lf 918828887084204043) (lf 5903651732698609958920))) (node (node (node (lf 9731907717) (lf 7674539170375017906196) (lf 9731907717) (lf 9731907717)) (lf 12282405043) (lf 1108012517094375590) (lf 810733702887145500)) (node (node (lf 10403094675) (lf 8781397861293667696666) (lf 10403094675) (lf 10403094675)) (lf 35738356162593) (lf 3260675) (lf 1786042)) (node (node (lf 4228128799) (lf 122058139566174) (lf 4228128799) (lf 4228128799)) (lf 129207314800843) (lf 3162443) (lf 126459138850916)) (node (lf 129204361732267) (lf 1810581) (lf 1523719) (lf 7453250292487068925960)))) (node (node (node (node (lf 286731) (lf 999873891047030792) (lf 286731) (lf 286731)) (lf 96768634470540) (lf 1810637) (lf 131957099724811)) (node (node (lf 918820095555379332) (lf 6125012669280108625942) (lf 918820095555379332) (lf 918820095555379332)) (lf 34638307581975) (lf 13503521126143398363182) (lf 981883686356418604)) (node (node (lf 12282224791) (lf 101165808025632) (lf 12282224791) (lf 12282224791)) (lf 13356277955) (lf 3211543) (lf 125357211287616)) (node (lf 53328528777241) (lf 990904631520952460) (lf 3375481) (lf 108861583835156))) (node (node (node (lf 873787397950718084) (lf 76972793561100) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452199) (lf 15369789603) (lf 12080021528)) (node (node (lf 1433759) (lf 747680008495218710) (lf 1433759) (lf 1433759)) (lf 12416639157) (lf 1657386792662138960) (lf 125355869110316)) (node (node (lf 102815008776339) (lf 882796793409601574) (lf 102815008776339) (lf 102815008776339)) (lf 1026932878448541828) (lf 3195179) (lf 1917000)) (node (lf 11476983971) (lf 16040730831) (lf 112159246352408) (lf 7231790284410349322248))) (node (node (node (lf 1105927) (lf 7674737324360576057356) (lf 1105927) (lf 1105927)) (lf 16174686383) (lf 1892455) (lf 8053850136)) (node (node (lf 14026940557) (lf 891795196571336726) (lf 14026940557) (lf 14026940557)) (lf 1432179319744348190) (lf 2023607) (lf 15704948788)) (node (node (lf 1279039888305586188) (lf 7674737344151785357360) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 57729259970569) (lf 3309887) (lf 1917146)) (node (lf 11879637129) (lf 62128917192777) (lf 11543085063) (lf 6125039683181291503624))) (node (node (node (lf 352267) (lf 7231844334202947633172) (lf 352267) (lf 352267)) (lf 12550856883) (lf 57731273498697) (lf 1053947876390469660)) (node (node (lf 801725406134829203) (lf 882806692369694746) (lf 801725406134829203) (lf 801725406134829203)) (lf 106115691389089) (lf 3514795) (lf 1080989267377651812)) (node (node (lf 4228112407) (lf 891817186803892286) (lf 4228112407) (lf 4228112407)) (lf 1053962173263995074) (lf 3178833) (lf 15301804132)) (node (lf 129204361715875) (lf 2023647) (lf 15704580168) (lf 882806691161735176)))) (node (node (node (node (lf 548899) (lf 6272568601973985820684) (lf 548899) (lf 548899)) (lf 3288719403) (lf 192420910841886) (lf 983051)) (node (node (lf 139275) (lf 8781343815899115896854) (lf 139275) (lf 139275)) (lf 101717107957911) (lf 132507192090799) (lf 128655344107564)) (node (node (lf 18143619768329) (lf 882793494874718240) (lf 18143619768329) (lf 18143619768329)) (lf 15235342531) (lf 3424537) (lf 13690830920)) (node (lf 87045020344130017658339344) (lf 5436465223) (lf 3473785) (lf 13557497930))) (node (node (node (lf 4630585349) (lf 7010528436916257636364) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 15772442819) (lf 105561169854488)) (node (node (lf 1140957193) (lf 7231916392896497319958) (lf 1140957193) (lf 1140957193)) (lf 105015911276715) (lf 132507191877809) (lf 11543707692)) (node (node (lf 981871590655615122) (lf 792726999885283370) (lf 981871590655615122) (lf 981871590655615122)) (lf 13893165251) (lf 3178801) (lf 119860458618956)) (node (lf 15235113123) (lf 14966972615) (lf 125351036649483) (lf 666607518621007880))) (node (node (node (lf 581639) (lf 6124994653782087483412) (lf 581639) (lf 581639)) (lf 16174686381) (lf 61029808136231) (lf 15435874328)) (node (node (lf 11879587985) (lf 6125039693076896153626) (lf 11879587985) (lf 11879587985)) (lf 105015911309487) (lf 25233924200) (lf 125356540198966)) (node (node (lf 88521223348365) (lf 104465953521726) (lf 88521223348365) (lf 88521223348365)) (lf 113813212455107) (lf 3522881) (lf 128658296324192)) (node (lf 12349472934) (lf 132505178579089) (lf 1026919677798285323) (lf 7674566185375712411656))) (node (node (node (lf 80999653353768227677749252) (lf 747678908983590932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12550824083) (lf 66528037642341) (lf 918820093944234012)) (node (node (lf 10537312403) (lf 7305793443383040573466) (lf 10537312403) (lf 10537312403)) (lf 106115288670369) (lf 3227913) (lf 131957100331120)) (node (node (lf 10805829783) (lf 8191246189211708604484) (lf 10805829783) (lf 10805829783)) (lf 42336231399437) (lf 3440993) (lf 15436021862)) (node (lf 1053937981860438178) (lf 2023575) (lf 1026932871938015243) (lf 7305766411889671651336)))) (node (node (node (node (lf 1335429) (lf 7231817308207136849932) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 53332689952801) (lf 85769960259608)) (node (node (lf 81605370723245044590002182) (lf 7231844335302459260950) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 101717107859607) (lf 131407411994799) (lf 105564659515436)) (node (node (lf 10404098780955983101962) (lf 936836690403262496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 55530505183301) (lf 3244315) (lf 786504)) (node (lf 864779649745649808) (lf 6375989323) (lf 3219847) (lf 114361960628286))) (node (node (node (lf 4630683653) (lf 765688909446594572) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 57731139018789) (lf 131948912115736)) (node (node (lf 3288473609) (lf 891813891356016662) (lf 3288473609) (lf 3288473609)) (lf 104466155454618) (lf 1153054011731607728) (lf 12080185396)) (node (node (lf 1286173) (lf 891806191687614506) (lf 1286173) (lf 1286173)) (lf 44535120453701) (lf 3391797) (lf 126457528238156)) (node (lf 10846928735012479320070) (lf 1712209) (lf 1105944) (lf 7231799291609604079624))) (node (node (node (lf 1630343) (lf 7674521155976508391444) (lf 1630343) (lf 1630343)) (lf 12953460881) (lf 135805189808295) (lf 7084324429206577840156)) (node (node (lf 1543675923) (lf 7305631313796454940698) (lf 1543675923) (lf 1543675923)) (lf 864796144299262110) (lf 17248944320) (lf 119860459159628)) (node (node (lf 990878240020267148) (lf 936857586492899398) (lf 990878240020267148) (lf 990878240020267148)) (lf 129206375243971) (lf 3211591) (lf 16107044960)) (node (lf 12349472904) (lf 1080978823360118928) (lf 14631256075) (lf 7305658325498614562824))) (node (node (node (lf 95118293082253) (lf 7305793440084505690132) (lf 95118293082253) (lf 95118293082253)) (lf 169328347742228) (lf 131407411962027) (lf 85769960816668)) (node (node (lf 12147990677) (lf 7674755346455666966554) (lf 12147990677) (lf 12147990677)) (lf 869299194036617376) (lf 3195149) (lf 12885491776)) (node (node (lf 12819095707) (lf 1071964470836527172) (lf 12819095707) (lf 12819095707)) (lf 114912724082885) (lf 3457381) (lf 82472499068936)) (node (lf 26941055131685) (lf 122610245001371) (lf 1106016) (lf 8781532959386884407304))))) (node (node (node (node (node (lf 286725) (lf 8781541966586139164680) (lf 286725) (lf 286725)) (lf 1351104630041640972) (lf 1810651) (lf 1080990363466727526)) (node (node (lf 112711552835717) (lf 936830093333495828) (lf 112711552835717) (lf 112711552835717)) (lf 12148162708) (lf 130857655943338) (lf 1080992563899269148)) (node (node (lf 10256524826167014998022) (lf 891813892027105312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4765294659) (lf 3260687) (lf 105561170116672)) (node (lf 8191210140627843104918) (lf 121510062301325) (lf 3457393) (lf 87970325725196))) (node (node (node (lf 1335443) (lf 7231844329804901122060) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 15504023779) (lf 94566053412888)) (node (node (lf 1302663) (lf 792716001010810902) (lf 1302663) (lf 1302663)) (lf 9076626847213796245654) (lf 1076488969238724782) (lf 128654403960876)) (node (node (lf 102814874558611) (lf 108858631045156) (lf 102814874558611) (lf 102814874558611)) (lf 13758931077) (lf 3162407) (lf 1080990361923141704)) (node (lf 105563922071696) (lf 14027448523) (lf 126452897726475) (lf 5903624711100845686792))) (node (node (node (lf 13221601413) (lf 101164465848332) (lf 13221601413) (lf 13221601413)) (lf 106114751783085) (lf 15369781444) (lf 125351037239320)) (node (node (lf 9731940489) (lf 7674728322658879438870) (lf 9731940489) (lf 9731940489)) (lf 35738356211743) (lf 16510632114) (lf 12080382004)) (node (node (lf 1279039888305635348) (lf 7305793455477668479024) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 57729259986953) (lf 3359031) (lf 15302606948)) (node (lf 15503646887) (lf 62127843418185) (lf 119858310512651) (lf 828747002958528520))) (node (node (node (lf 79174032212100) (lf 720657306655916052) (lf 79174032212100) (lf 79174032212100)) (lf 12550840499) (lf 1108016365720617126) (lf 98966515908636)) (node (node (lf 12013707411) (lf 7453250302382673575962) (lf 12013707411) (lf 12013707411)) (lf 175926223028272) (lf 3318163) (lf 15704997984)) (node (node (lf 6375612447) (lf 130854232637544) (lf 6375612447) (lf 6375612447)) (lf 129207314768067) (lf 3195211) (lf 15705342052)) (node (lf 102815948431523) (lf 1613973) (lf 1523723) (lf 7231916385199915925512)))) (node (node (node (node (lf 548875) (lf 1071931485487693832) (lf 548875) (lf 548875)) (lf 96768634470540) (lf 1810589) (lf 1916939)) (node (node (lf 918828891648401540) (lf 7010456384819777716246) (lf 918828891648401540) (lf 918828891648401540)) (lf 1396149973036613654) (lf 1648379043718479918) (lf 810742498980167724)) (node (node (lf 819742003734659206) (lf 855771897110446112) (lf 819742003734659206) (lf 819742003734659206)) (lf 13624713411) (lf 3227927) (lf 126456722931776)) (node (lf 53330676293661) (lf 990906280989720716) (lf 3408249) (lf 12349341728))) (node (node (node (lf 872488965) (lf 7305658327697637818380) (lf 872488965) (lf 872488965)) (lf 12819226795) (lf 15772475619) (lf 1523736)) (node (node (lf 1695903) (lf 8781397859094644441110) (lf 1695903) (lf 1695903)) (lf 12953526455) (lf 1657386792662138928) (lf 1053968768185450540)) (node (node (lf 120409073901723) (lf 7674737338654227218470) (lf 120409073901723) (lf 120409073901723)) (lf 12027628456416746422278) (lf 3244331) (lf 131949449314376)) (node (lf 12013854883) (lf 13893198023) (lf 14630838296) (lf 7305577260705321746440))) (node (node (node (lf 73735) (lf 891789699013197836) (lf 73735) (lf 73735)) (lf 132504104607919) (lf 61029942616135) (lf 786456)) (node (node (lf 10805715081) (lf 936831192845123606) (lf 10805715081) (lf 10805715081)) (lf 106115691405495) (lf 25233924200) (lf 131953475846196)) (node (node (lf 88521223397525) (lf 891809490222497840) (lf 88521223397525) (lf 88521223397525)) (lf 57729796874249) (lf 3326271) (lf 16107913328)) (node (lf 12416508041) (lf 53331750363153) (lf 11543085067) (lf 828750301493461000))) (node (node (node (lf 614411) (lf 7305631310497920057364) (lf 614411) (lf 614411)) (lf 12282388643) (lf 66528037642343) (lf 864776898415689756)) (node (node (lf 1220629) (lf 891813891624452122) (lf 1220629) (lf 1220629)) (lf 141300197744825) (lf 3547567) (lf 15302344804)) (node (node (lf 6375596055) (lf 909831585313407038) (lf 6375596055) (lf 6375596055)) (lf 1053962173398212802) (lf 3277151) (lf 1080992568865325158)) (node (lf 129205167055019) (lf 1826967) (lf 589831) (lf 891813890416492552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7305586270103599759372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3288719399) (lf 14967070927) (lf 774704900767711256)) (node (node (lf 253963) (lf 6125039690877872898070) (lf 253963) (lf 253963)) (lf 105015777091751) (lf 132507192058063) (lf 12483657772)) (node (node (lf 18143619751945) (lf 7674737335355692335136) (lf 18143619751945) (lf 18143619751945)) (lf 15235375299) (lf 3490073) (lf 14630715464)) (node (lf 87046200935750735069642768) (lf 6376005711) (lf 3506553) (lf 13960151120))) (node (node (node (lf 1409392645) (lf 7305676342096147333132) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 15772442787) (lf 12885426200)) (node (node (lf 2214731789) (lf 7305703369191469744150) (lf 2214731789) (lf 2214731789)) (lf 105015911211163) (lf 141303419117745) (lf 100067638165556)) (node (node (lf 981886983952629915) (lf 101166479114282) (lf 981886983952629915) (lf 981886983952629915)) (lf 15503777987) (lf 3211569) (lf 14631403596)) (node (lf 1017911383730471075) (lf 16040714439) (lf 126452897726488) (lf 5682272789415183171592))) (node (node (node (lf 1122439) (lf 828744804740546580) (lf 1122439) (lf 1122439)) (lf 106114751766673) (lf 131407143526599) (lf 15704457240)) (node (node (lf 14027071633) (lf 828750302701420570) (lf 14027071633) (lf 14027071633)) (lf 105015911309471) (lf 2105565) (lf 15704965174)) (node (node (lf 121506840682645) (lf 891820490707484740) (lf 121506840682645) (lf 121506840682645)) (lf 120410416455883) (lf 3547567) (lf 15435874400)) (node (lf 11812520072) (lf 131955422773452) (lf 12080021515) (lf 720650714149552136))) (node (node (node (lf 81000833945388945089052676) (lf 792714905257377812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 6863008549520194945170) (lf 62129454227529) (lf 14631010332)) (node (node (lf 12147925139) (lf 7453376403172240179226) (lf 12147925139) (lf 12147925139)) (lf 141300197695665) (lf 3260681) (lf 1917114)) (node (node (lf 12819112095) (lf 891820485338775620) (lf 12819112095) (lf 12819112095)) (lf 1495239061920104460) (lf 3490145) (lf 16108044400)) (node (lf 1053944579064430763) (lf 16577716423) (lf 125358956118027) (lf 7305793433487435923464)))) (node (node (node (node (lf 1597573) (lf 7305604284502109274124) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 193520556818512) (lf 10469212184)) (node (node (lf 1187975) (lf 7305631311597431685142) (lf 1187975) (lf 1187975)) (lf 100617327796375) (lf 1080995317913796814) (lf 11543314476)) (node (node (lf 1270031589404983306) (lf 93465468026916) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 97926681079912863791333380) (lf 3391773) (lf 1035953265466703944)) (node (lf 88521290514576) (lf 7449731147) (lf 3416479) (lf 122059750096976))) (node (node (node (lf 9463472261) (lf 7305703363693911605260) (lf 9463472261) (lf 9463472261)) (lf 62126769446957) (lf 195720049893444) (lf 589848)) (node (node (lf 5435957257) (lf 936849887629803542) (lf 5435957257) (lf 5435957257)) (lf 104466155389082) (lf 140753663295664) (lf 918833288083767348)) (node (node (lf 18143888236565) (lf 7674755355251759988778) (lf 18143888236565) (lf 18143888236565)) (lf 57729259987013) (lf 3424565) (lf 15705145420)) (node (lf 10847144907794593103878) (lf 53331750412365) (lf 1026906483658555403) (lf 7305586267904576503816))) (node (node (node (lf 9739988966106397196292) (lf 675621314945531924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174817457) (lf 1108016365720846534) (lf 774704904257503260)) (node (node (lf 1812111379) (lf 7674566195271317061658) (lf 1812111379) (lf 1812111379)) (lf 864796144030826654) (lf 3187075) (lf 13691732044)) (node (node (lf 990879889489035404) (lf 108864000032838) (lf 990879889489035404) (lf 990879889489035404)) (lf 129207314784459) (lf 3227975) (lf 983136)) (node (lf 1400875) (lf 131955422773392) (lf 125356808634379) (lf 7674593206973476683784))) (node (node (node (lf 112710479126669) (lf 882786897804951572) (lf 112710479126669) (lf 112710479126669)) (lf 169328347742228) (lf 131407411765419) (lf 10469769244)) (node (node (lf 12147925125) (lf 101165807468576) (lf 12147925125) (lf 12147925125)) (lf 1153027620231119024) (lf 3244301) (lf 128657491755072)) (node (node (lf 14966579355) (lf 909835983359918150) (lf 14966579355) (lf 14966579355)) (lf 114912724082829) (lf 3539301) (lf 108860778528776)) (node (lf 26941055131661) (lf 122060556427466) (lf 1035953267681312868) (lf 7453376393276635529224))))) (node (node (node (node (node (lf 548869) (lf 909801898499457032) (lf 548869) (lf 548869)) (lf 97318390292621) (lf 14832853197) (lf 126452897874022)) (node (node (lf 112711552966797) (lf 1071938082557460500) (lf 112711552966797) (lf 112711552966797)) (lf 12349513876) (lf 129207784521898) (lf 15704752156)) (node (node (lf 10256632915856606773254) (lf 909828290536620064) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5033730115) (lf 3293455) (lf 12885688384)) (node (lf 1318945) (lf 990906280989769924) (lf 3482023) (lf 12349177868))) (node (node (node (lf 1597587) (lf 7305631306099873546252) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 15772459235) (lf 11543085080)) (node (node (lf 1433735) (lf 6494001593950499291158) (lf 1433735) (lf 1433735)) (lf 9076653868811560468630) (lf 1974385) (lf 94566053838892)) (node (node (lf 120407060603027) (lf 114356189265956) (lf 120407060603027) (lf 120407060603027)) (lf 125907840311429) (lf 3309863) (lf 126451891093576)) (node (lf 2617548835) (lf 14027448519) (lf 85770966892568) (lf 6124985639985762959368))) (node (node (node (lf 13221666949) (lf 7305793435686459179020) (lf 13221666949) (lf 13221666949)) (lf 132503030849709) (lf 1876194) (lf 15704260632)) (node (node (lf 10805715085) (lf 882787997316579350) (lf 10805715085) (lf 10805715085)) (lf 11732417495893667069982) (lf 2023655) (lf 125356405981236)) (node (node (lf 1279039888305635340) (lf 7674728336952530599984) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 57729796874309) (lf 3522871) (lf 15436824678)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 128654403534855) (lf 7453178234893030866952))) (node (node (node (lf 106507) (lf 6125039689778361270292) (lf 106507) (lf 106507)) (lf 12148170915) (lf 62129454243941) (lf 12483526684)) (node (node (lf 10403111059) (lf 7305703371390492999706) (lf 10403111059) (lf 10403111059)) (lf 175926223028256) (lf 3449251) (lf 1523808)) (node (node (lf 2080595991) (lf 7453376422963449479230) (lf 2080595991) (lf 2080595991)) (lf 981897982156300482) (lf 3293515) (lf 1080989262948466788)) (node (lf 129205167038635) (lf 14765555860) (lf 1035933476472012864) (lf 7305703361494888349704)))) (node (node (node (node (lf 286739) (lf 7305577262904345001996) (lf 286739) (lf 286739)) (lf 11611226252) (lf 14832738461) (lf 131950456012912)) (node (node (lf 918828892453732493) (lf 7305604289999667413014) (lf 918828892453732493) (lf 918828892453732493)) (lf 170428463505446) (lf 132507192090855) (lf 98967589650476)) (node (node (lf 18143619768341) (lf 7305793446681575456800) (lf 18143619768341) (lf 18143619768341)) (lf 15235326147) (lf 3277079) (lf 15705047104)) (node (lf 53328528744465) (lf 1695823) (lf 3424633) (lf 108862389141536))) (node (node (node (lf 1409359877) (lf 6494019602851450667020) (lf 1409359877) (lf 1409359877)) (lf 16040452267) (lf 15504007363) (lf 1026926274868150296)) (node (node (lf 1695919) (lf 7453250300183650320406) (lf 1695919) (lf 1695919)) (lf 12953526453) (lf 1657386792259289136) (lf 15704883244)) (node (node (lf 120409073868947) (lf 891803992664358950) (lf 120409073868947) (lf 120409073868947)) (lf 98531217785703672605851654) (lf 3391789) (lf 16107044936)) (node (lf 15235080355) (lf 14966972619) (lf 9060483096) (lf 7453151213295266594824))) (node (node (node (lf 188423) (lf 8781541968785162420236) (lf 188423) (lf 188423)) (lf 12953460909) (lf 61029942616103) (lf 125352379449368)) (node (node (lf 11879456905) (lf 1071939182069088278) (lf 11879456905) (lf 11879456905)) (lf 106115691405487) (lf 25233924200) (lf 12080578612)) (node (node (lf 88521223397517) (lf 909823888732012592) (lf 88521223397517) (lf 88521223397517)) (lf 1663051) (lf 3350935) (lf 1785976)) (node (lf 12416589961) (lf 101553901283135817486237712) (lf 98960878764043) (lf 7231844327605877866504))) (node (node (node (lf 1155085) (lf 7674566191972782178324) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 62129454243913) (lf 105563585773596)) (node (node (lf 29139004497941) (lf 909828290133966874) (lf 29139004497941) (lf 29139004497941)) (lf 141300197744817) (lf 3178761) (lf 128658297012326)) (node (node (lf 6375858207) (lf 7453376426261984362564) (lf 6375858207) (lf 6375858207)) (lf 1679437) (lf 3318163) (lf 15705358438)) (node (lf 129205167022243) (lf 2023623) (lf 1105992) (lf 936849886690279432)))) (node (node (node (node (lf 1106053) (lf 675616916899020812) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 14967070879) (lf 1026906483658555416)) (node (node (lf 385035) (lf 828750302432985110) (lf 385035) (lf 385035)) (lf 105015777091735) (lf 132507192058031) (lf 864785692898099244)) (node (node (lf 1261025489527668744) (lf 891800694129475616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1017924579749298371) (lf 3162395) (lf 1785928)) (node (lf 106113677910173) (lf 7449747535) (lf 3539321) (lf 14899675230))) (node (node (node (lf 2483134469) (lf 7453250294686092181516) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 8634112179769926238370) (lf 112155286896664)) (node (node (lf 3288473613) (lf 8781442895090918227990) (lf 3288473613) (lf 3288473613)) (lf 102816351084699) (lf 140753663541424) (lf 12483723316)) (node (node (lf 981886983818403986) (lf 7453376411968333201450) (lf 981886983818403986) (lf 981886983818403986)) (lf 15503843527) (lf 3244337) (lf 112158239883340)) (node (lf 55528894341157) (lf 16040845519) (lf 131950455947288) (lf 5903633718300100444168))) (node (node (node (lf 1237127) (lf 7231799298206673846292) (lf 1237127) (lf 1237127)) (lf 132504104607917) (lf 127008828350631) (lf 1916952)) (node (node (lf 14027202705) (lf 7010483408616565243930) (lf 14027202705) (lf 14027202705)) (lf 864796144299327662) (lf 2097372) (lf 12886425664)) (node (node (lf 990879889489084564) (lf 936856486981271620) (lf 990879889489084564) (lf 990879889489084564)) (lf 129206509478091) (lf 3195205) (lf 1917024)) (node (lf 12349390984) (lf 114912791199888) (lf 12214255623) (lf 891787497707962376))) (node (node (node (lf 95117487743109) (lf 936849887495585812) (lf 95117487743109) (lf 95117487743109)) (lf 20669964324) (lf 66527500738633) (lf 1026906483659112476)) (node (node (lf 99516339626117) (lf 7674737332057157451802) (lf 99516339626117) (lf 99516339626117)) (lf 141300197695649) (lf 3293449) (lf 16107651184)) (node (node (lf 14966595743) (lf 8781541999571487998020) (lf 14966595743) (lf 14966595743)) (lf 1495237412451287052) (lf 3514795) (lf 1917048)) (node (lf 1053944579064422562) (lf 135254830006422) (lf 125351037239307) (lf 7674728314962298044424)))) (node (node (node (node (lf 1204359) (lf 7674539165976971395084) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 193520556818464) (lf 864785690750451736)) (node (node (lf 1302673) (lf 7674566193072293806102) (lf 1302673) (lf 1302673)) (lf 105015642742935) (lf 1080995317913796782) (lf 112161729380396)) (node (node (lf 87421711769747) (lf 96764002959396) (lf 87421711769747) (lf 87421711769747)) (lf 13758931139) (lf 3440925) (lf 1080989262411497544)) (node (lf 105563922088092) (lf 6375989319) (lf 3383707) (lf 13959495760))) (node (node (node (lf 10000343173) (lf 792710507210866700) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 195720049893412) (lf 112156629106712)) (node (node (lf 3288604689) (lf 101165136936982) (lf 3288604689) (lf 3288604689)) (lf 102816283967642) (lf 2023651) (lf 112162266251316)) (node (node (lf 18143888236557) (lf 909828291610361904) (lf 18143888236557) (lf 18143888236557)) (lf 40136939708425) (lf 3473717) (lf 1080976068808933452)) (node (lf 10847144912193109417990) (lf 53331750412361) (lf 1035913685262712860) (lf 7674521149379438624776))) (node (node (node (lf 79791760533807327459983364) (lf 7231817312605183361044) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16174686353) (lf 1108016365720846502) (lf 1053936881274028060)) (node (node (lf 1812127763) (lf 8781370839695903424538) (lf 1812127763) (lf 1812127763)) (lf 860289795624386718) (lf 3195139) (lf 15705260218)) (node (node (lf 2214846491) (lf 111063023288394) (lf 2214846491) (lf 2214846491)) (lf 120410416439491) (lf 3260743) (lf 8855473108646722584676)) (node (lf 10994466657705893576714) (lf 131955422757008) (lf 15704997899) (lf 747672311913824264))) (node (node (node (lf 112711552868493) (lf 7674737328758622568468) (lf 112711552868493) (lf 112711552868493)) (lf 101716973740181) (lf 129207851638955) (lf 125354795368476)) (node (node (lf 810733704834072708) (lf 747685506053357600) (lf 810733704834072708) (lf 810733704834072708)) (lf 1153027620231119008) (lf 3162383) (lf 14631305280)) (node (node (lf 12819095703) (lf 936857581124190278) (lf 12819095703) (lf 12819095703)) (lf 112713566560397) (lf 3285391) (lf 114358336749576)) (node (lf 24741897609229) (lf 122060556427418) (lf 128658162089995) (lf 7674737322161552801800))))))
set_option maxRecDepth 524288 in
private def p16037 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xafa1cec39d0612114c1984a6782f60ad40984a6582ee02c2392c47708e61c9238fc46d08e211a438f43f587ea2822531c98503a912b62568a6185b2164a509ca130659046e0b380df0235297e11680b094bb03a409c44e1809e13820efc1a903bd294621784c909890eb61d68a5094b70b3413582b894b3103c043815c94af093c1804a5581c604c2529c22d05b90f6e06583da94a30c4419c4a4f81960232526c54304ed292e18c8376949315e421e4a47880e021c094815a948b0c8c1f345718ac615c2521c4cb07ed290626582a2947f136412e84b6947b0c8c2224a3b83ce0afa51cc427090128de203835d07f909662048258946b0f7c2684a33845a0b6a518c4d909ad28be0c88422945b0c6421e4a2b81f20f9a514c42b085200aa12cc12907fd091e1238258944f1344512c55105cd288e07d8284840708f41014a2183ce120a50fc427088d28760f382b8938701b403383748a3f270c28f4375878e0dd24ebc18d028d270e2c784d08ac308b415a89d6801701442b0855d1386140c00581bc943701b41ce84fe9433101c2014a17808a022a197c32f0ab315640304a15885a1202163c54b058d284e2ac805e942300f40454a0f882a0ff2506c17901ce04c24fac43513e9115622a84590989282e20684d694130c4c26242f985f2135a1d3c3a70671066e0a9819a940f098c1404a05884e1112501c4b509ad280605783d693ff102c26b49fd85b60b7413582be93f70b44058499983062662248c491016116761db859c933308d44cc49eb884e121a2c4c58903292736277852a93930bb426b49ad80520caa1e7c4ff079d167611a84a28b37041428d811a8a5b14b40ef4599876a0c2c19c451782fe038227cc0df02be145c27c44f389e601722c8c0cb07060232284c05d09de14242b4458781aa067205bc30f098901ce11a82dc806f02dc01b820100e5161606a83d68a2f145c08d458389960a9a0dfc1bf0b032734197457f81be041a039c06700e5141603385048a6f014429b44dd80a6137229ac16113910e6e1cd85348af710344d6457780b627aa2b4c1610b090186026806080bb013402e405f809a017a0ddc0510375046e034811a823b01a408e432f80a60cba196c05306590cc60298330837f01440df4107809e041a082c04f02090d46036835080eb019c03a45138b22144a2b1c59d0ad114be2ce852e8a3b167428e44ff8b3213fa2aac5990ac5154e2aa85528a8715542a145758aee15d22b7c5870af5153e2a785828adb15bc2c045238ade148a2abc57f0ad9137e2cd84de89c7166c2ab401589c6005226fc4df0029064e05c804d032527e606a8994838f01640e3433980b60ce2086c057021927de0208996930b01644c2419383260172070c05701c127d6219802a8a5702ec29549f385ee135a4f8c4030831152e2b7854a93df135417e45178b32145a4f6c22f0949141610080b70a8d06f602881bc8137141404d49eb81ae0e9c05849e981ae0ea405849e7849202c24f2c24b016115662ac84ee8ab7156c2b2c59b0ac9096612c80b093c7034c0ce456b853e0b7a007c28b001d14b6279852c879f15ac1e749c787a602c22c2c04d0226041227fc4ff013514de2c281bc82070134081452789e614da081c03100b9003e02681030ade149c0dd800f000a271a081c04d09ee1444081451b8a1a146a280c501013527862a882e8832716240c949df89e613f24eec22705b5077e03581de8aa3163c2a849db87be107a2c7c5910b1d141e283809a93b3043c13c49d782f60b7a4eac4691311274e1db841889cb031427249d180ae05fc14b810c8a53166429445898a4213ce2c484f28a57014429549cf83060fda4dfc9bf099d272e01f89968a5700bc02e44fb8b3613ea276c4ed048114962cd852a89cb00f404444dd8a4a149c26e84e509de15844e545038a06026a4e5c9cb00c115762c4855c939b149c2b785608a6b0c24198410380ba000c081407380e608fc27d859b0a6914362c4850c8a73139429c49cb800e0cba284c5990a11272602780310172044c274c05d013613a427745198b3614622acc5990ab1138604d850309c2143408240e181c204324e3c10300ba14242cc84ee938b02fc2a349c389ca149a2c2c527013613942834547847e13b604d853309d3166427f42d989d2161216bc2d901560b5a0d7c4ed0a8d06b60d681af098926de20789b69383062c20f407d80fa0e324dfc58d0a77167429d42e5846e0b922cfc263050515162cf85448a7b063417344e78a7a0b9c27385508a2b101c26b44eb89d614524dec51f04c3164429e424d84c2093405849bb804a009c21b49b9836608bc0f949b7833201f40ac49b5845607ca4d9c40706ba0e1a4d8c4cd083a0f7e2c785910ae50f561ea80a307bd26be11681f2935b13540cf819d02ea0bf24c9c311132526ae15782809353038407f49a7848214942cc8532934b027c05184188a9316642a449a3814602b40ce49a18abe143e2bf850e933f0994140499d815200aa4cdc3af06d926661db80b0932f0334032c05500c9069604e80a50341067e0d2809f033d26561d483dc845308a42514993875a0d9a4c7c30d131d26460bb83a90831263e1bd83a506cd263620784d6931706ac0f84989899e10fc2c685798b3a15e24c3c23d095d26160d5822b038d1cde1e283cb0e6d) (q (ReplayFast.packedGroup 6 0x201a197c421005a0cfc1a18345065e05b41cf835112f2168402d8059009624ac221894909661184406897a86a300b419f8343068a02a404e83dd12f10cbe02b88c6805b02a404e8513005a0f941978343068a0f5c442432f80aa0f94054809d065e0f5c3d8402d87ca16b4210851307360d141cd836f073e02a404e805900ae2214439885d07020dec1c183dd110620440368309005a02cc1a88331073a221c2598875042a214c4ed8870873701541b7839f00b2012c3d887a706f61ebc184839b0f6516b6289805506860d043d9451380b601542d683e510fe144c3d641bb834e06ea2d6c421082202a404e83dd07ae0e041bd83e507fa016c02b885900aa1eb44ed886d022616b20ecc1d907b90e6e2288351073513fe26083f682ab029404e81550339110e05d821509fe1384277800300b909f60db827d14e2110a469c16b001d203622985b48ff726fc13c45fb82522a422b9c7f1067a1faa2afc05b12fd108621085fa8a270d34440446588160f9a210c05501be119421085130f6100262af855d0a1e140c00481048a2702a404e83d706de0154205880107ce0dec3d7805500b21e9c02d87ad0f66234c22885fd0c0d108623280df0152027402d805900aa144c21087ff07ba0f8c518857311b611842da85e78322179a2b9c05500b602a404e87ff07ba0f8c02c805b00aa1f6c40188db089e2012289c46501be02a404e84210ff620341ee844d0ae6114c289444d8912016c02c844d08c216d40c88a3f0bcd203606f84650ff6016402a87dd08a60f943fb85128ff702a404e8055101a0f741f287fa901b01541f283e30b1e236c3fdc8090fef0cf43fb458f901a0cf43fd457380b201543ef45138912037c02d805908c22552210c4210ae6163c289811712af13442dc478b884a111a2fec47108ee17f2245ca1b09dd119624580df12ae1194054809d00ae0f941f189b1067e1e2c4bc8aa307b926c602d80a9013a015c4bf88cb07ba276c522891688cb016c02b834b068a2aa41f2897311860fac089805f08c9255e24580df12ae26c41a58aa515512aae0d1838114612aa6054809d00b60f944b8890f07ba2a9e1f189da954b0d2c02d805707ca230c08985b908e216d24d8c05b12fe02a404e83dd00ae232c1f189db122e044c4d885b892af122c06f80a9013a015c19f83450f16255c4bc83dd07ae102c551c9db1226291608985ba93b728c4413495787ca122a4aac9b10c0d1e2e1f288c68917037c054809d00b21e2c19f8345110a21cc43e83dd07ae0dec1c084a706de220c1cc830911b6122c44348db8962135a429c04b10a6058427448d386120e642258351066111962dc84770b61118623284bf08c11e2e02d878a904f029404e81a2903b0584469448b843e114c2454807900e0d2c19f895c900f25541a289588b570cfc4ab41d99406076206fc05b00aa037c2d587ed069a2572307c60f11b60504413460f828604f440e45ab8c1e0d2406f805b00ae16ac40389db07ca230c089890e93b7029404e819d034605544f948078b56183c1a680df00b6015c40381111195201e06f860f069a016c44047c98ade134a2d5c60f06920d3406f83c300b616e42d584d30b1a15e421e87c90b6120062058a448f930c8c4ba477d86ba1202307c05b01be01543be45b7810e0e3206fc3cb01be183c1a084d30b2a15d419d834300aa26043fc83e50b6e1eca06fc34306820efc1e180550fe20d041a1805506761fe41f287b31002260405480a5013a1f2426c81a301bd1f2602a834106860cec3fc84e387c2135a06fc4e3021e10641a0834300aa0cec3fc83e50f66260440080a5013a037c271819d0346159620689f281bf058406d80df020a1f2428583fb0aca2a84403455b93b6134a1a8c55b06a12a861848350953f163429d8276953b06dc22145b78b6e043c20f4a9b90161fb254cc05b00aa1fb41a087f0865f016c02a87b306821eb2002c013000a0cba4c0c05b00ae01543e083410f79138e02d80550faa0d043e8431d863a138c278486984ae0c0242ac7ad06761eaa3d4c05700aa1ea2405c34306922552400c05b00aa202c4c0834d1001202e1a18341101516de2d783cb0b6d149e29382408f53215443487a900ae015408787b890d3015c42a80550f9921564348113022a2152434c8690222225a54bc7bf021e1ec254ac1111179214e02d805900ae044c08a885310b2114442e490d8516243242dc113022a216a27ac27904c215ca02fc05b00b21094231400789ea157c1a1832d000e017a29bc1ab04a607ca26ec2150a6d06f626e81bc952707dc548c26b05752a3e10f81bc807b00f40628064951b267419c4a8b876a0ce22b6c0ad0146068a2b5c2310ad5159e1bf830d06cd122e1a8848b0ada159a544c16f04420b2a2bfc1670afd2a1e063814f01112a1618a84c4844b089410381ab03e52a0e0a88a548b37101c1aa8a0e81bf059c06f813d021e166a524c329088928960c88a2509a515be524858c8a7f132c262443f863611dc21e427b84f615bc21f427b8a7e09ea540c17514bd29fe1ae838a94fb10942224a7b84d203d41424a79810e083253bc04501212936526857c94eb06dc13d4a7384f2150c2cb84d094e315bc29f4a6f81de09e20d7c29109a206bc2cb481f828604f440f4a6d808a0232535c1b103661312534c4c50366) (ReplayFast.packedGroup 6 0x15d42114013801603b400987a900aa003c02b802f0f720cfc1a188b9005a2a52017c00b002604442d380550026002c08880ed0f5200bc016c0a9014a02741eb8aab07b9004e02a8013005a00be54c87ee805b003c02a802d002615ca016c05500b202a404e802d07020762016c0a9013a0f5a00ac0a9013a0052009c00f0152027402d8343068a004c059880712c2211400ac38307ad004e005802f00ba003c1a283430152027402d84ef0aaa201c4b083d706de0dec4af83991541003e02d8013002a201c009800b00ae016c00a88bb0222003c01780a9013a25741a6895b07ae0f741b7838107062104059805d09e213ec03a813b1462069200ac00b0026003c01d802d002a044406d82eb104d036e00a805b00b2036c497897f129a25ac10a80bd11a5036e02d8059069a24b44a58969042a02ec469401580b6015c00a40c1881a0f9a05ac23d05d100ee05480a5013a06741eb83dd081e276a01ac39d06920d2c4bf402d85e6209a007c00f00b61e3a00ac8c9069a232a007c0150076004c1a6800f001602e4017802d00b6015c465401782c2064a00ac0150026002c02b805b1192036c08a80b9005e1422007c0150026002c08a80b9013a016c02c8057002e04ec0a1813d006a24b4464884b11ee058404481f9001e081c49189390206069c10d852c801f007c02b805b11920164496894b018214ac00784ef12d214a453381df127100d6009805b00ae0d344658013069a016c02c892f001604ec009834d016a050c02d80351099012e2038388806b029400f81330026002c04e8017011602240258207069a0d2402d810502aa0dfc06f8925127601b401a4155869a0d24197410580b60e541c880df06fe0fec4b940df80b625f2025c161003e0294098834d022a02e402d80c1020a037c025839112f90416060809d002e022c052801f02660d2402d837f07f625cc20d83950b46012a06fc06b00da24dc15a800f12cd030602d801f042a087410d894314ce24c2025c161022a02e4017804b09d102d609e805b11f100d610d8534805b05842214015802a0584009800b00ae016c08a80b9005e02a404e83d706de232c1a588c300ba0e0c278881509f600b200ac013001600bc05480a5013a016c00f83d707ba0dbc01a8015016a103c20383810266183c060834b01be13f4016884c81bf045405c802f09e5030602d8057108e230c47984f9005902d61b78115017200bc02d804b09ae280c25880b50696017427784f109f600b441e884f108e08541bd8a1b109102d608a802f109a253401689df0a550056054809d07ba0f5c1c1837d070a045405c802f00b6012c26b8a030962005410f80b5069625bc245805c816b087c08a80b900b6012c4be894d1436273201ac0a9013a0f5c009805b0016016401a882d070624a41a5892e806b015c02d80591152036c054809d07ae0dbc017802d09fa14342b4401592ee0d2c4c1401380aa016c02b87bd00161fb400987d102c2036c08781050a1a148428885390a1e142c00a87ff018200ec0ca813b028600d43d1403b8836037a01ac0c100aa016c02b87bd02c2036c08781050a2214e428780590fb602740258017011207e401a87e1016a081c1e583c10fce168c10a809a806b015402d80570f7a058406d810f020a142c29280590fb6086c0ef401580aa016c3e880a9013a0f5c1ee84a7002a055401a803b0f460e0c3fa415586de13ec02a805b00ae1ef406d80590fb6012c01687a307061fd41be80b50ffa1f841838154816b027400b808903f2016402d80550fb6081c3f38215017e0902016c143005900561b784fb00aa016c02b87bd0fa2036c02c87db009604ec05a87a307060df43fa87fd00760c1c0368015034e1f5a0aac06b0352137a05ac035005b02d403a401380b6015402b87bd01b6209c170805500b6015c3de82eb0fe605ac02c87db05e61f9c10a828b020e0b1c288400b8152027402d8055084200b40aa851307ba002c3d6805500b62a9c3e8880300b21f6c009839b09622014227805b00b2118425b85f90b6a13642f34013896a0e6a005c0a9013a0f7402d805900ae01541cf85030f561f643dd87f9154e05b422887cf00161f9425984610b1e11342fc400b88a2085405f800b0662003400984dc8a070e7c054809d07ba016402b8055060a0cf43d987c1154e05b43ea87df0a0612c41cd450380b6016402a84610b1e012c10f84530bf216d42d283310aba063c28145a780b601542d34513805a055428945ad80b601542d4c7cf0fa60cec3e8451380b6015428985a90fe9144e2af85128b531ffc1a388028b4f15cc3f645a180b6016426384628b130cec3df455f86821fda289c77f06a30cec3fc41558a260d441a581550152027402d83dd0abe220455389168abf144c1a8834b02aa00b4210805b100e016c44080a9013a0f74208805b00ae232c08985af00b6015c1f18a310b520fdc0c684cb0b4e03ec158451386a20d2c1a481550abd110e089858900b90d460aa802d00b60d441cec971069a25d21a8c05b005a055443d8057118602a404e83dd06a2044c553890e86a3016c4ba83510b710e6e1f184d686a311c423b85b514fa16c2197c05b12e90556197834506860cfc016805706a221f40aa8113118d0556052809d073624440aa89f303450e6e054809d07ba2a9c489435180b6))) (q (q (ReplayFast.packedGroup 6 0xda6204845d07fe0da4093899c8247048c1ff461981e6049430c47f7897a1fdc25b47fd89921fcc26247ed86820d343f640f1888e130c214842b050a03c4015426984ce09a401547f384da1fca2c8c0450b210fce1f984c48ff3028405184a48fef0eac1eb47f384de00aa3efc3a907ad1eee3dd85fc89d313a43ef84b88fc30f0c21147df940207da3eec12708051f6e07d82868b0708bc27481f68327132c13784c48303064c20c81810b051f660858a428faf039426247bb82ee055a277c40f0715117620483fc845301ec0ac4023884e079c2418023045204a420483ff057a08d40c189fc845313bc0f3805f810e083a011c42703ce120c24383b10e4a008c26087bb09de079c213848709060ec439280230982117453c835b0fae181402f82288f771c94094840907fe0af4518899900be1672277c1e7084e121c24183b109de0d9a3b8c2cf13f5008e15f82b9024204a416780b100460d9c4c682ef14f11c9603d8255041909ee0db827a8e43131c22f471d918a1eec1a188c28d8311ac3b8468b836e26222f7c3190025027639087650eee02742ae86ae813b027413286ca849b136412683008abf131c26280a9885e02a20e1c431038514c609482ba85a30c7c1f3409d85a202743a54415855a13642af42d185a2132c39286a085a31ddc20a82d1081a17bc18c8530882b1ddc511841505a3096409482d0882b1b0434542d1882e08e204ec129057e16ec04e8129057e06cc01482bb05a2102412c841508061c744db83688faf13644c647cb813a075202cc4c300b11b062ae86c08953030c254821909d91efe04180748f7309cc2dd46a194d216ea298c5310d411ebe206812908051eb609486188f5702b41eb40f781ee0a123d4c77f047701140ad4239857e294c15d409b847608e404d47a7878e18ba3d1c3af06d11e3e1dd84110839070e0e184628f030644174477f82ae056c063808c8ef7296c04e81a9859a06a23b0c04103a91c8639287208e4f103c00e8083064e0db2392c1290e951c8622384c3085616ea38fc60505711c7601081b503d202c2322c265144518be51a841c8c3317f415d817502ad181e15d860584e209cc01545fd82ae056c06381a286db0db41c545f985720b1c26241a9899606a22f7c3e70bd703b4539422b8e96101451886cb0eee10141ff82590d0e1d5c3878119045603bc32b45e7894a12e22dfc15113f916ee15f89af057516e62058a308b6f130c15c45b584d614fa0a4c0ed029116c603889d68b5f10ac22345ad898e13122d3c31901da0f9a2d2c26b05a60ae22d1c2dd057101f6207807c8b1f10ac222452b838a14aa2b9c1f3057115ae0db89d485cb0b04172455f84ba0bf22aec1b7153e13422aac0c9097114de037814a8a6b097c4f24531836e29342204277836e09da296c26b059a0aea295c4c9035114a612982088a4b0c5421b45218206084228fc12f07fd144e23484ce8a1b09ac528450b857205ec0994509874a0f72281c18d0312191227ec24f00ca07521b6c36d074a0e32226c44d0cd113ee05682dc89f3063430c44f388160c94515400b801617ba278c9e109a113be186844489d306cc22344e78546137e0bc80e70265119e23384d089bb03541ee422b8a3e08aa250c4e704f1127e1608a26893b0424521448b84aa08421efc3df09a511be127821088cf154429e445d864e1112228c1710161113e12782fa889b062c317444384a60842210c00b0bd508ae0c68144835706ac11581f6883708bc2504007817a001a0b6c3bb02d90f061158536873f0d142af439d880e29fa1c8c4690e4900be0be802e805b03240164385881e16da1c0c4d910d10dbe0bf856a865f060c03942f3855e0a1a175c26505710b1e23d89b8851708ac4c5426186d20c341f34241839e12e2002c4530009087602183e684370edc102c22f0161077e1e3841c83b306dc10241bd80d6019c0db82050a62098413b41a984d60a820d2c4c308c5066e2578a6109a5065613282ba800b00140de4193876e060c20c418788ea11bc23c876082db0d0c01a415588ce11d42398726820b1c8438f871c8207031450840df82fa295206dc4c5016e02a6218802a813b06ac4da405d82e6031c0cd405b88660d6c2404059898e117202bc49d015e127a01dc1e7041100b61038015808a0222009c4690f91003e2298a8e8017015c02a8013001e002c00a87b7007600b200ac34500ae040c01d88a08017015c009800f001603b40c3805d067e0d0c1a280db002a01d406f88cd00ae02a404e805b00b20f7426b84b1102e22ac46784610286114c2df40df80ae037c1c088c6802b0cfc1a28057020600544634103868a0d0c06fc0571199036e1a2834300ae02a404e83d7119901d6207815c80bb015400980570ef500b64c087be8027003c016833f06860d1400989790016004c07680a9013a11941eb402d8026002c2dd810f01da02a4052809d07ce1034205819d07ae16b2009c0750026003c00580a9013a016402a80db005a044406f805d02061f2c3e984510c0e17f419183d682070f8402c805500761f74228860708f2276c302405d8222016c02c846109c602a404e805500ba1f4c25883dc81bf0154404803b0fa900b606d80750b5e255c016859481b7002c08785ba80eb003c02a834306821e0202ec2f7104d00be1fd8132805b) (ReplayFast.packedGroup 6 0xe941be441b8762106a337c40507f912a60a9875e876b019c33740cb819621d20c0c3b703010e5e1cb84a8840b120424383b5040924360638a1691ff0114186837f065501861d2806085df0bbc26b48f987f6266a0dfc21f037d23de54d895a91e703e407980a889f313e40c581910cd513e627c86308b4f134c2c6857914e6169c21e48db87be270221fc579087d236620882588967136441244ad895a133a229c24f0411095e26c825687430eac25941bf8742114c0df48d3814a0d8c0588123882e048a467c487090208bc25141a381a6068a13ac2751411232e11881c688eb27d4243439388ea11cc39840038726000a00bc113002d231e41584371376006c07f485f86ba217c1f34131826204dc0be83fc918b0cfc0fa455982b2010c0ab41f58ab207d2461c9ed101a0ae2427c84f08051d9e07181328ebf031c360c0430115159e202874a830f121c10783b10acd041608281870d8211dc238875e8d83061c3b38439030e1b0245dc1e7041d21de1e384aa8ad3123c2b444918926124241fc32508c920ae013801d01fd07ee1d78a6482ab055441f882b03f620ea01bc221006d1c1e45e887702221fba2abc17d0271148e26f8a4084af095c17e451b94721c1c24044f783ce121a22dc39d063e0e46015843503de0802184c0fd034d08061ae848683ff13541c3838b0113032c0444083881a020c192838a83fb038c184415582aa24cc0ff891e82ab08040fe891c820b04141c881550e590f66022854c80af015c25183b1090d06e60418848834f0994142406186f60f62018c1a7006201840dc852309ed104e2ab841288af115c22d84c4820f041c4d081f4865b002419644b389660f7205eca6b03ed018605e8060823715fc28d811a917301ec0ae44e187de1312091c4090245117e247845e802313840048011065922ae15f817b057122a6450890d11fd2236129803a910f03a4098488581a210821a8c34306a119f61e3842286f301c41bc4035868a00d2307c60f0cf9069626081a484eb00a401382749107081c11382bf02f602c2440c02b025e181a43fc1e7007621f610780c9011508d611a848290f704a4296455183ce296a29ec53d0aa2144a43ac383142d193e06982108c5318a40db864e90e7132415345f982e2278a15bc2b70bf121a603d821090c31f5c015485f9432213e06f83fc905b079415f4817803626b2029c17d102d01360268052904f02ec05f80c30fa5014e02780530f791ede0b3815f0f6d0086014802100361c7a412c40509ad00be0f382bd0572130c074802f090d0dce216882c863b0aac5034307891e28520e1c4c70386118c015400587420012059c033060e0dcc18e80b300c1206e18d843c901f203c0a0813d1049203e40d814311b119f6413880e8397072c33e484d90be04fc435482790da04fc4304819804a03fa40aca6b03e12046442834311011c1e187832a82c7058c446467d853e0a6c17d466f80d601a440c464d8052009c13a80b682e717f40b981568c6b00fc4d4461d8c3a1c1c31a818b0cdd187630e867d0312193230ec191031a18723fbc3a3072e10723d6c03d03a11dfe1ae8a188a4f02ec293806088c710bc19a84628c3311cc4c4459f81f6167a18ac3ff08060c543d1445f885a117a252c24f007508ce1b283fc8083097426c878b097a12dc22384490756109c25287f90466075402080648bcf26140e945a18552167a1edc2a9140d0df61be83da873307b40f0809c8613054409941f587320c2419641b383ea07c40d984808b070bc426b441b88fa106a2c0c40507fd15a62168a20828b26f40a2450f88121eb2003c3a1034e001a277c33f12f113a6088810f0fa9122e26184bf0549117651081e70b6d109604384ee801f102440a4009809e0022003c4530b02003a001c113000e0d0c28785690022000c509425584a6076a122c255048a02c2210c03f00c90e9e0778a72811b01ec245401f803e112422384c307ca0a1200fc01f011a103c2d7832303820f9c1b4c0f30517002c01540a7875a0e9c1c3408d864e112200fc5af011a094c294878b0892111c1088429084e011403d87f7014e007c30c858309d10706214832108890296204845c811b023453e8321109a0a2c212824b0b5e02941b485a100550296426808d14fa0f94190824b0b5e1094206877f014a03a42d6408d889207042068a31143e092c1f2882702ba179c050808c84970ca422441c18f161124125884d143e20441908329109e03cc21087f3038200aa429c1c9054d0a8e26184bf0545213e194825f04ba103404641c1885607040da408d811a1dfc0ae81710345092e125825f04ba112422383290856071c158806503ad209e0468a4f104d1fde26c87f688bb11742018a0f02fa02c2426ca1f01391866302840d0c3200aa425c1710271179e2b685850bcd212601581250c0d211e3d58418814b04e4052802a90830494075483d8d9211c435d482d891e120a145c427091e120c1458720904f1fe425c481783060aea40ac12707fd204611181f48f57027c3d547f78fee1fe425b454f84ca0a0a0bcc17901ce04322a6c30d00551236246854f0a9908b611681f6901b08d425243b387660ce208fc11f02ae05cc07547e98fd2251c19f894a814f267401583d7014e179a403c3a7151612e21b4c409024e0da4402c7a30805)) (q (ReplayFast.packedGroup 6 0x11dc39442a1859a10520d9c1b309090a76202884e8387010c10841a585a60b540584181853a0fda0bfc0fd0ee101563c481c500aa0ab412e81d280ab07143c4817f00aa132422f86ca80ab0154150406389aa12da02ac751054a06440e2805508c2150426483f1093e0a9a02ac789092e071402a80630f3a06040d283ed10e506963a882a503220b0416d84a101da03bc287872080c707141f481a480ab1e2402a8497092a071422a849d0fb2070c058853500c6075202ac7510f120a940c881c5074a132422f84c304da0cbc2b387c30ec20f9c02a81d48f3b105c0c0417f838a132413182ab02fd1d463a884770e350a9632884770c790a8637d84770e1505fe4cf82a1054a05fc4ee81d28f37060c05847898db2167e23b802a89cf09ac16684e70a590aa6154859e8ee303d4145472f855a096c17d472b859a0bfa38fc2cd055a14aa36cc76908f200aa08bc0ef022e09e235dc08106551a7607680c0835f06bc4e24679885a16b2247c48f147d193612787ad08dd126624c849b01611866135817d0575181e26f82a68c0b0b0451245b7831202d2122c12104890c16182815a831f063c2a3435386a6035a2d3c64d0655116e11b87b482e705e40b9421b84b6116a047c0c9011d002e005821a88a3002c228413f801604fa2cec00b1239157e00586788abb002c4964205801608122adc00b11e5153600588d28a6b002c29a41fb801607ea054c00b015114f6005855e8923002c24841b9801606e21ecc00b07b114c600588828a3f002c3fe45058016220223ac00b1451116e00589e68387002c0e1445980161c7a122c00b04890dd60058848814b002c05240f1801603c21b9c00b0a990d3e005877084d3002c134432f80161fca126c00b04990c26005860485bb002c30340db8016036a15bc00b1501091e0058a5e8467002c1234203801627a2058c00b016100ae101802a8293050c18f802f864a0e42015c6d9005e1c5c202872b0e460524119802b06e60bac39486bb0e6211a42d3402b80161c5c15b872b06ca1b640a4812f0e4607bc0f3802b0d3a0c24398855d0d750ade36c8717029204a4395866f005e0c1c39484110ce2101451886fb0e461c6c398818d08d2156a119c6d90e2e04a4338802f080a1cac51886fb0e460b0415a83730e361cc429e872882931b640a481950d760af436c872b0e46079c34e855d0e61052638b872b080a160436c802f1462052415f84c304d60cbc24141498b02060c2028403146207b4159847f0a7e0b720a1c00b0efe04b41ae89b307a604fc24881ed090901e6005877f025e28dc1ae82b508ea12144cc83d300f2012a048c1e70b6e13da017c00b0db21c5c39581430122109c5248149005e0d941fd8606805f002c20284271492087401789eb1472100c0f781ed056e0edc097802b094611641908316843b002c09487af06ca181a0a4c717080a024439584271492050c36c851f046609c40f782b881231c5c0a1872b0db21c8c048835d146e1dfc3d78119025e00bc338869d043a01bc0a4421d8016116c192839c81231cbc389871b07aa0f1c1a783750e261c5c20281430e561b6401786710d3a01c43c4809114ee08721bac72f0e460e4c3988717080a050c36c85310b4e1aea1a7c14307aa1c4c397871b078e1e6c3918717080a17b436c83fd04b21e741a7867102de1cc41c98619099a16342c985950ac60b642ba837510ee12bc33e83a30442063428241498e5e0e4c39886d90c3213340db858d0d7614740a481a688cf119c15a877e88cf0d741008485085a1672101ca1f0e55050e39882c10e5e1cac38b86d90e36080c35d888b080a1e9c33888910e46109c23386fb0b06135c17782ed0f1a29cc0a18a05147a00ec53b878691231c5c20287310726169a3d3c7170e36104439586d902521dfc3d387129117080c35d87310e2e1b6412c8671074e18f2101c6d90e2e20944cf82ed09b5077603781dd040508ce005823300550e46005832b0efe04bc1c84889898a212e00589f4860b212c0ae4007860a001a414c4d30b1a14ec53741af820205bc0d7481d880a0f9a401c06d00d222423e1c23709e11ed604382108a63099429844ef81f60302114c19904510f460f782be8477011c11d435183ce28ec15e84c304d6060c0398a208283050440484ef12fd05b62408487045e20520a0c16d06a2200a09fc3d1138d04f609e8141027e21ba09ec783027a20a2196c1ab04110046008800d0659059e27b83b11441057e0af8167113905ae0b5815f02ce22520b5c81d111505a63db87c302c21ed20b1c16302ce05840b588d682c7058c0af81691131058e0b188889127237c451815f1125237e0b3816111bd24be0f3820c81d704bc0754861813e02b41ee478f93661e3c51b405580aa00fc430492d85ae181411c492b885a138206bc0d707b924a60358067106900561c48015070d206e235881a826b04dc09a84df004e02b419c83f6924b05f409a4923878e12ba48fc3ab07b924763f9802b086a14fa488c0cb042121d60f184848ebf042407547218ce211dc33f454189861c82275c87109d2228208bc54109d615d408b834d08450e5e0af83968cf3090c12880b08c8f13e438186790312191a231c3ed141a0ffa098c131080503a6074813686a30d041a843a181ae0e82168c40b05a10e96263846286fb) (ReplayFast.packedGroup 6 0x10241b28402855f02bc27d42878142028c25140e58fb60392130c87d041108be243822f090108c639b857682630b44202823102620d7c13042838316062438242818c960634319426780de1dda12ac33f120903964cf86f501ca0a0412a8266850316ac01e80cf819e0842133c28702ea09261f1824883670ce454583ad015e06ca12ec51d0f9908c6013840506ca04c2086c133047103961408287133e099c0bf8231098613040b6836106b60a0426184c1133e05b44c9828701ca00ac086809f04b90436086841907ed09761408267098613044cf816d050616ac1eb85368493136c26b423186ca0a720fac84b0a7d074e1ad8486838f0d8c5074033817200cc0fa41138fe2242c08988be82eb0abc1ed828102ea0a1c01f826904ce13044e5899f038e074c17d88cb04620dbc16f8335139d071e0ba8287007e033c032417582ea0abc3ed417587b605d4157825d038d05d60ba840b14620abc1df82810986125c015831703b60d4c01a417587b605d40e3c2fd04920abc0e3439b8056075e1f28034838f0a040eb8267038d05d6157817504bb0cd42d885ad04ce127a0bac2af02ea0f5412e828685fb0abc0ed425d80560f9429b417584ba13640ba839b0b4105d626c82af060217b417e817505be0abc26c839b0a9d16a648d8343122d13ae275811502262172087c5890c5e16a408786368c5f0444317863086930d241a189448c6f21543d8463190d60cfc436462f822a044c42b833f10b116de1c383ad006915de3968711078e1c62274c4e90f8112de3d58576878b18ec31b83c70c710a0e25b830d05050f0e1e18649078a18fa2c4c71d0b6e16243de461988d200aa141c26905050f0e1e183cb0c81185e205838a80af015c241422f845e07c22f8c84b090517be01a802a8a3b147448445ed814202ac0ce41418fca0cec3f34035806a05022dbc349067e23222d5c06501fa0a1a234c4690b6d14de47b85370b561fba1dfc3e5063e0efa2dbc7f112c20d0c4ae45b1898610bc218828382fe0a0a2d7c75d03161a222c7c3c30e7d14de405833b0fd514761a489028943268c26e44958812135a23ac475065f0cbc29f41938646064a1a3c347061a100a054ca510152147a111c22301790bce12981c505e511b6345869288ab08cc43480b0887b0c6440e43bf892e0a0a1a3c8050b01098e0c58696832b266c11540f18f16140a037c6d500de1c3c13180f100e213342cb85530eea1abc34385b70cad03c6037870f04c603c41a38647033e0efc03884cd0b2a15d40ca86e508460bae1e5802a832b01c426685970aa60b9c160819505d605e44c288a8868f191c37986850b5e069a131c06f028f136c505406f88da01bc07b40f185621252037c455077e03c40378647028e163c250828501da0d1c343414781e211541df826281e303c422a83bf09de191418c86e900261bba037c2530c6201c4266858d087a19ac108806f0a3a1c0c32388db0822051c08c85810df910f621e83bf08a910f6078870900e213342c685790b6214dc21e40f18f1603c42d8c2b10b1d16be07683468b47221419f87f088ab094c22a82108b1f094c28145678bde13ba29bc31909dd0da6206844507ce163c21480f906d114663d682108a07082410889850f59113628c8503089a1c0216ac2d50c3106062608180800702e40014187830e120a29ac03311891486203885e800b087c00245198cd2185c0c886768a1f25644ae833b12c10db600e8085008e0db2236c07108d9140645585a2877f1bd40d380fd04ca0efa27cc211041e090c0fb44a184fe128225ec335062d12de023828689430b4424b449f82fe0a1a24bc26702fe20fc134449580e21e62236c19f0c8e1e421e6c07109a616342bc843d0dd10d1e26884f10b1a08dc28e853704210cb60818a6285af062c211407382f601ca0c2c2d7033e0612155c07f0421098e1298529130a098a096c12d08050a9619681d48327064c23a412f825e1ee2075c27301d503de04e86f480e300ac155807108f211c43b6407180560aac1e6834700e20a94078c0f1088e130c07b434780aa14a4129898505e70d1c108407188da11c41e682ab054a11241798a770e72067c340875309f21e1403886ac88db0f3c15243cd879a00aa178c12506ea056c15f815700f60bc42b682b6879b11c423c82ab0eda0a941558471079e1ce43a983c30c5e1bbc208822a877f29ec29e42f388920bcc4d5832104ce05fa1cfc423079a0efc2764347807a075201ac035073e1fd41a387fe88d31fb43f7834512b51156158803d03b50fd620283fd0806131420b888685571e2c01582a588ee1d9214bc495066e1182131c52103a909360ed829503a9045e14b81da80ab015450f878b022e11b43b74117822e015450f8774832703cc060414b884e064a08bc055094e007c0a583f5049a098c30e82a5107a045c31e85ed0ce21c6c2f880dc822f11c43298683022e1d52131c5af0556098c2238283085205fa126c4d9055a097451f84bd0f560eac2c2824c882b1e8c11543f580aa0f3e191844887670edc40642a58e1a11c437d414b8f160156152805508e21c8a02ac055054a1d8a08ec9bb0325037626885970aa616542ba858d0a3a06444e0842309e20b9c1ca80c302de085c27683cf0a0201c42d885190296037408e43a587ea0eca152c05508d2)))) (q (q (ReplayFast.packedGroup 6 0xf1c49182190fee10740d78422850b0a14347434986ce1ada15bc2b70d890abe1cd8374843b1034094821d01f208ec40e409181221ad20a4c31d0193026c2cf80c881bb0b4440e883f072103260a4834900de075c06e836f06ce00ee0f3803b1176074c042830908b20abc064436f8d9a1ae41b783810d1d0dbe267859305b216342bc8285130e101c1ae83bb145a0e1a06ec34901ba01ba0a4c14906de0d24446806e874b22ec172808506110dbe371834900de075c0a4836f073f0d74203859b080628dc0be839f071201fc058849110e90e7e2588875027d0dbe28a81d682930d2403781d702920d9c3474149899e16342bc8439050a05241b7402f805e050a1cdc1ef08b10d262cf809b06921b2c34383a70cad0d261a484a501bb075c3e480dd0dc50e0603c86c286930d9c1a486ca86df28b4290434983ae1f2418c86c301130e744d9808910390d1e34586ae81231a2c348407986ba01e404841d781360d1c0eb804105890d1e02081d70d8d07de0fb84f8865b071421b41d781360d2439e8349065a01541b781d7068d0dbe1a486dc85cb2874172803a86cf1f2418c87fb01da207434586a286930cb402a8348865b0d7c19684770e250cb61af809b065a1afa1afc59f06910d4e158879886930bc43e4432d831601bc36e81d706590d1e19686be865f06dc5268a9c858b0b1433f418b8082062c33f804101361b1c162c3a70ca10ade34586a88317167c0c5809b09a629cc2b780ed06322074162418b81361b1435f8665056e1b34197818b0c550cbe1ef867c856f026c25986c2850b1a2c3614245880a0d1a0e9c43303a501e603c8467146d03260648530811b00ec45d808d010209141a781670986212c0928a3a83af079c43f828503ae006400e881d056e130c2858a3a856f13dc0b3836684af0e0412b89a3018e0ada122c1e701220af422e83b104890cb6345869e863b136450542f1863600aa020c04105e20c5600f8a1f09b612543a541f7808607da178c3150e7a010418a828109a616542ba802b0c3a1f843ab41cd940a109c19482f082070ca4190847481ef103400c80f906090106020824f0659010650f8041020603dc10481cd042206ac15687ac81ef287c07b8103943e010419682110206082419781ab06390cbe10882cd055a27bc17d890d09520f9a196c041143e0cb43bd86f4865b0ab4020431d855a074218ac427140a0ca402082f186420cba078c24f01e107362068a0b06d20c8419481cd03ca082417784588083287c020874a839b0c24206828b07ca0bc2020c041143e1bd42048129062a0d1c2224041839a010423784530f16093c1964041839a010450f8775143e1cf404d828109a61a1c2c6874b0ac614ec36586af0eae09e41e380ed087a0de2162c6750d860e9c321418783ce061a161c0a301150a1643f8045117507de13086c1014207da141c60705750a0650f807084ff0eb4545848484d30d5c05841418fd20d240a0426592ba25642d1850e84bf10cc19583e68487203c42687828483216c54b40b7902e02dc21b41d790fe010c45d41d587860f120e6ca1f00dd069e26481c508bd03960c880e481370c7404d4189876e233a074c3190f9103960c4865c81bb0c64290409b82ea039407484a70136094c0d386f90c5a1b5c373819103f217942f186d105860b1426884f10b2a15d406e86670f6a1b7421183c9077a13b206ec191073e037204dc17501ca069c34a86e70c5a1be436b81910da217942f182c509a213c42ca8575083e108c1ca84130135069e07286f902ea039436b86e709a2165c2a982e7032218b2086c9b30dc503f614181d7032219ea072c0e502ea073413340e58c8a039207ac8110f6503961df817501ca03f413288c3015a03d41d883b7004a043207ec0e502ea099407484930a0211ec23e81ef034e05fc1f284e1062d03960ba826701ca03a407e8241110a069a07ec0e9077e069c53d80fd0be2212c4c281ef090207540bf831106c2097c02d83d7073507ce1d683a50cdd075e31982830cd902ae05581f3115503a60ba8267143e03a20e6c26502ea079c01d82430a010436337810c830b05e40ab4147875a166424040f5815e0abc2b9408980860222074c17501d203d401e814701f613bc20689f702b9051e08284db028e00ac4ff835e828f136c13281a714f600fc032809f104a043207ac0e9020a03d4277831906de191407ac0e501d204140ba819f028e00ac13380f5030a1be431686ed0de20814009835306361b6a0c2c10508ca0c641b740f589b609fc07e80f513fe0f941ea803507de138450484351519051e0ba81a704ca136c07e80f507ca051c3bb89ff10960f5427085ee82ab0a0430d414780de00ac4ff884b07aa13840eb40e982ea039407481cf039a051c015803d04d20a1426085410df201bc0c2849b0422055434a426994f600fc13f853c828f09940d3803f00ca027c11c80e30a7903a60ba814701d1055640a8154840b13ac27487b2830b11e423b86ea81d305d407283bf07b6099c1ea84c70056136c33c827f09c619e4216881d006a03a44c983e907e20cd40b6818504d2081403b804887b705d426d89fe877f09940ba867904cd0d7e1af86f886df1be43e486ec86bf13342c685790de21bb440d86dc86a705e41f6858085fb14241c542558f9a095448142df8252) (q (ReplayFast.packedGroup 6 0x15541604085882e0d741ac88f906121a84265823880ff0fb41fe4079880e0b1c042812d00f2094c108820900fe0784005813f097501e60e38085080e0234096824700f2136403f80b104e716941334247810a101c50741c7810a101c046812d00fe078450780b0810b094c0e383590422082404281e50515071e163835906aa0fec012801904e6141402982bf048e08cc155408d880e04b4025808d038e04fa163c079013608aa151c54b05950a4602180e302a203fa12dc2b5045908ee04d80fe816710ec0594237876e02c202ec04302a601740ba89a884432a0c0a881fd034a166c360421f92560eb20f6c12903d9086e3ee828a824f049c3bf420d831e0272018c86510de219c3d28871069a00c20f6c35104b1072e26a807b0c9e22e20e3c1e1041906be1568a5683531be402b86ec83170ea43cd41218036206208ac04f0d8d023e148808f068a0d043e9408f922a0d343e84075813a00de38f82a1006e287c0824037811e0454207852d02760b3c156871f0542296c0f682cd05c201d417d814f071208ec01b4075811e0454207826b059a0be403a853e822b0a842a8826b14b607b438f82ad059e023c296812502420b340c5872f05f60bfc26a80b1035e045452084d30b260fcc1f883ed05b20b1c10d83bb0771045613582cd14b614b42a881ed05421c7c15682cf011e04940c5872f05fe13540d78115147208ec0808960822b09ac166852d0aa20a8438f82ad011e04940c5872f05fe13540d782cd055a0b3c04d826b0aa229040d481cb0fe2257c48589210172087c08a887907e60fc4425895d008e14d44ac41af835e281408241af94da057402381f48317023c0d78a5b03da14b404782ad029e21ec09d82a10e3e0b3402a81c7077608ec4c884d30b260b640c5821b851208dc257896312a608844b241c784d60ab4166808f1482296c0f6852d033211441678551038e0b1c29f41c787da0fc41dc418b85c200de4a98965108a250401b8920811f0a8416782ad0e3e14b4166808f13de062c24082a307da0bf20c5c2ad05f605c4143819c811f0ab4047879704d60ab429682cd00a6148c10d83f9038d023e29685f90822096c16782ad0e3e0a8452d81ed0aa20b3417f84d505fa120411d8015011e062c3c987950f0e0dc43a042fd897e0ff427342cf94b611fc2da422184420e8c2468a888593066405842c18096269215bc327140a1c9a159c7a1106a0d0c41c42918b521f520ddc4bf0986214c15141a7842a06ea074c59f034e0a4415980e9018203e428f850d0de90ace206855b01d20f9a148c04f00dd069e0d38056850b0a1419e834b0fa10a3e51d84c309ed035e1088a0301ad0a360f1820e850b243c1a287ce83bf05740ef815a81430284500426990de1f4c088889e84870414485423b8756128a118c3cf008108be400804083e315ec0f8421f8c5218920f8c4d5060107ae18b83f7075e106209ec2430c1e0cec09e88dd027a207c43141df82e2068a0dcc26f0ebd06ce213877c835f1be443d874e83130bf41ea41858cc203bc312416d90560b420b2ca8506d5052620680f904760302086c26b1439040611887590b1e1cb2068ca6b04c1018651b835d00c1024613580a8811b280c1c4402183ca008203ec47d097101860c4848080af026c2cf805680b70d6c145405786a6013e04d859f009e0324046804f0b72032402b804f081e016c04e898d0b060bdc030843309e60aba030c40f0b060be40cc819702ca06e40d7841b06b613cc22c405b8192015c0cc8197009e103c02d831f064a0194015807d045e135c17b8061012210b42638679029205b452e837f02b502460d9846880c3103c4fc838300c2137451b8305015e0eac01281f1090901f61f2805b809e119402780c900ae0664207815303be185c1c6835707b9015e064804f03d6103c10f8a310056024402d831f06120abc33c80d1059e01f402b856107ca055a03ec4bf10960614420405b881e119403e80f31096016c080867906120d6c25e41018b6e0a1c48f4091899e16342bc8a2d009e0324207821f146207ac23280f310960434430810102a20242080c40f02b226dc080407d80fa0192117c3470d95087e064809d03bd07ae07c87be830b03cc07c884b00ae0acc44440d18a2e061203ec0d100f9077e23686ca80b7016c24181ef051506e624c8164835f179c2434075886a10cc0dc8375035e011c03a41af886a10cc261840f057206e423f838a831f0d743d74165890612041cc826882931df4100800b146d04061be8487045e12040f583ab0932128a048c39d02710236043846e80a31c941a7404f8122032402786dd011a1cf2027c14909a616542ba858b0a8a164c16c858d0ac602440fc82e10202063c0d781df0cfa248c4e188770746059410c80bf047e151c299804f00a2175c2a482c9051906be064808d0ead063e0a480910202134c2ca85750b260b642c6856303f20b8437381df0cfa248c4e188770746059410c80bf0bc6151a080c0c90dee02343ba409182920b8406481af0582024415b84cf0b26162c2ca82d90a8a15d41a482850d160a3c2e586b10b9a1a7c313829110ee0f1c49181010fee087c0c78422850b1afc36683c7050a236420e41af829203241708091099e164c2ca82d90aea0adc1a4809d043a0a1434585cb0d62173434f862710ee) (ReplayFast.packedGroup 6 0x424045842500ba0a440248033057e0aec1038116806703444ae826512b21fc44af80331215012604589d10576012406bc3d50bdd03460248104812300f400c84cb0122021c0b24091821200c400c84cb041e084411185b50122079429240cf81f210340858109006200f400c84cb098a096429e83fd0b02149454180bf94d6083a053c40b06d900c6018810902061122018c03d0a7e029c2158439003207e405f8801045e033c1948103011606e415680d1052a096c0bd824d04c214a40d1812507aa040401882410c5900c6018889f0fa6044432a40d1807a14fc05f80cf02060ca4045822f003206ec15280eb0e91033e05f822f018f006440e8748817f0f9422440a7849600f429f842908ea0424045801903b6094c2248231079e0f9408083d50e0e1952052c43700c7006c068405b84ba095405084b68093094c04582a4807b006413586f48033026c00c826d04de018c052805b00920dcc145831106c200f44e585850bdd00f600c8049014a09b4137828b06220d94053809b00c603fc206815900b60dcc1b0807b07ae00f42f7404980c60f9400c84c304da09bc052828b062e0fa43378048816312c41ea405b80b60a2c415831f084902960318047008602942058617071a0d5c06b40a5803209ac031804301f20aac058882480c70064137826d04d6130c265806300ee02941fa881d104a0f64058c44308de136a052c049003101de505808101ee072c146854c80c70064137826d04d6130c145806306e60c2c240848703c6022c03b840d1416072c0528305040e029c0ab80b1046e0bdc0c081d081631eec3ec85fc814f09bc13585570fb204e203bc01904da09bc14580630616130c1b9848105a209ac0eb813100ee067c38a80fd014d01de00c826d04de0a2c03184c306e6121c24082d100ed029e053808b011d029e1d08910811700f4067806480ef04fc23782ad142e095c1434063803209b4137828b05a2073440e83e701821354031826d04de0a2c261807706220cd41f8833303ae1c544678253042200f404580c7035e03f432c82390ed60c6c399407789860c5c3ec84ff03020d842af82930a31018e13581d70e2a09bc09b826d0516130c26583e907da26940328317075e07ac42389a502ee043c045813d0c35012613586e2803301dc00c853f0866109c33c84cb009222240dc806307c20cac26b80a7016204d452c87b5023e068a058c39f09b5029e44684da80c7207423280c110fe04d2024c077003214fc2138679107e02c440e83e7018204b40eb80fd009200f410881cf04a6090a024c1d70e2a03f4219804900c609fc0f4406383ae03f426a842708f6081c03184bb014d018e03183d4817702ec10a89a7034d02c641f83e1008a135c45d828d0422083c23f80bf0162094c1ea40bf8396029407b40b1884e067c0eb80fd04a6029e08280b080ef01dc08482ad049e11bc520803d049901de00c84cb11120ab4127846f00ee01140f883e6803314fc33c809b0996006405383e307ca093c21984350516010c07c820f033e11fc1c581d701fa109c1298251020a0624058c1011235029e44480f901b1006604d853f01be19e41f180a70162043429f84330cf2127400c827e8163026c33c853f07c6029c0798109037602c2053c0e30212109c0fc8a31020a05540c582e1051227242c18941117e242c47880bf0afe144429c823f0426086449a847b12c9006604d853f0866037c07980190212078c2138679093a0f8c19c80a3015a268c21080a7146204140b1418b85de06ea0b1c62d055a044a053c10905b606ec108401981e60f9400c853f086619e40b1849d07c60ce405382c282c703cc04d853f01be11fc14e89a5040e03cc1f2853f08fe078c33c809b0d82102c4ff8387132a062c26c80b0821b060c519810793ba082206fca3b03ce0a4410740b181b20f8c26b882b041211ec15880b1093903660e180fe8163092425c8885021a0f940cf83ed01be058c1088209008611fc07f80d90162015407e82850e6102c60cf82890c3a245c45089190162041a158c80709b50aae0eb86e08507094c26d4155855a290207ec0fd02a90086010809c84e70614346423782ee08da131c46b0055097e3e388fb068623d2123c09b0d89063640e88ff0805039607286150c3e063431040e581ca098c32d423991361f3c088886a84570bdc0cf4073824a074c425845900e6120a106c09b056107fe02a84ce83d30a1405841c7881a1ebc12c8129038e0c343d183510f51071e523820c810b021420a419d806e1dea0cac42704bd04d649281348263009c098414381da08ba03ac04f00ea1b9a09fc2ad038a1932097c24f0a5a0b3415682fb08de053c0638171033904b6060819e8163245c489833f0fa902ae077867a811b28f40204085802a065203cc39d103a0a443bf4053806e013a017c26b0505005603c809b010a00bc029801b04d616ec00a83fb04550056042802f0036145403c805304d602ac2038015041a0e1c1c584b5027e13943e585a4810b00540a140538a2a1364133402f8136005403c8515041a02140ff401580f20c7c191802f01620c94184853d0a2a0c7c191802f064a026c04283090456014c03c84d901620a2c00a813f03d209ca00ac079041a101c00a83fd0ff20232058c025025d021628a84d900f20214115408d87a6))) (q (q (ReplayFast.packedGroup 6 0x1f22009c01d00ae0154345801701361b1431586b90322134c2cb8553016a1b3407486c90026002e18c800a802f015c02a80170d16026c332401d83ae007400f835f0e75007e074801f0b3e133a00fc09b0b1a14ec00f847304ee1b3200fc59305b2026c00f81f90d161afc36689230d6e08f404e80530d71007e00e875501d21d6c239868b048d00762b3856b0d7e0bc4009401b838e207200bc13b01920154345809b0d8a04ec06480550f920c640eb800b8d86134c2ca86cb0aea1e3a003c0050002067c10680070f190016000840d002e0014060815b010e006c263801d02e61eec1fb83150616002a00ec001003a03c400b840d000a05d400d84c702b6021c0a480c10002002c47f818d061e169c27b874a803b005c20680050aca055a00dc01b000a030400b840d02b6021c122874a8037005c206800502b6021c0a480c1004a00040ca8147003608342fe87ab0c31006e002840d002e135c0ab800105f20bdc281400581e6005c0a480010036007c18e8005003a10cc27b81e714760d4418882bd0a2e13fa00fc01b01e6005c0a4840d003a135c42581e702ce136c02882bc803b1ddc00083e506d201bc027876480370074015831d081a0f9400b8229003e0f540a4801b01f603cc000803507de09d414581ad09f9007e043818907090076206800109ae136c00f81a88037272c03280c502b1005e00d801702a2103426b84db003a0bd4108401d802e0544107840d09ae006c26d8017029a00042b0844e8037094c00b81510421005e00d831d01820084187830b06420b4400e801b02ea00040bc802300420b4420680c1003a00941858321003600040bc813b020a00ac00b8199029e093c105898509f9005e1ea80f505c2023c10281d5124e20244668039002d00964fb8065018a0572011c4c707ee05f42d685a70252274c02c4021803603040008023049e0084195801f07aa05e410880410116053c0808659048209a2010c02100ee1bd2011c01b049e006c52c84f3132e27fc17b81da8043006c2068021010e296417c82108043008401180248043049400d840d0052020414581e500420bbc104402988de006e0008267081a000410680c109ae136c00f801b004a0074186830b0a3602c4015808b08d10096060832b001622ec03b401b881a135c26d801f0002021c0ef892f0351001e07e80c908990016145830910590006002813f0002001c060846503ae031a003c3e1000a00f400080190996006c1048211008a29ac06d81c5000d006e14184d680171aec0604007899604240dc825b054d00160158005099600041688019006200f429f843714d6017c08e800703e60ce40568133057e1b7a003c0050002119426582d1003200c401e853f086e29ac107838300be27fc41f808b000e08ac2344007800a000423282d1107e022c52c8007007a00c400c84cb0a7e27fc21b8a6b041e08241c1846905ea191a003c031007a0064265808f0a7e032c05f8436800b00f400080310032132c00380c1103a075c015853f023a0294002801d062602843d585870116098409980bd0a5a03f40f44007806200f400c84cb016e14fa002c001006200f400c84cb0a7e02dc060800514120292002c03d0a7e000401880190996030401a808b003a0292000c031007a0064265802f0002006c00e8043042213e42da8437000a115c19b82a704a20692002c0010036006402184f90422083c0f0803f008e00bc26583f705aa080c2f74001806200f400c84cb0a7e000400281ad06590016000803d0a7e00bc01880190996122c1538005086e0bcc1f184d71392136a002c005005e132c01e82a70a7e00042188a6b0672083c10480af014602b41f18221031627f2002c02f099600f4153853f09160004018801907ee0f8c0c184d71392136c002802514d6083c10482270b7e08ea002c2f3086d000601e853f005e022c1f28019099600a40138303085e0c4c54283f707c6135c005848b054e27240c1823b000208b40834001899600f415382d307ee136c25380190766060c026828903f204ec22a838f075215b4129820904b6001408d8033000e01b404b800104be149c3e34033828223a447081bf11cd001e413800709da085410c88e2800f05ac0b4816101762342002c04d1006162400388270066224c0b58005037e223a002c7b7000a057a003c8b7116622d44528007114d00ce41384ed042a0864456400b807a00bc26583e3011614fc189804d07ee2a141f28019051207e404d882b0276109401982d5025e01243d781fd00f6054c02d82bf15221f7c00580690236089414a88c1112e22c41cb88bc80930124107405b88062a4420c82950ada23bc3e288ed11d6235405c85348067135c0d5820903160a0a017c3e50066042400c84cb005e016c2058463014e08ea02dc06303ed00be01e853f0066042c08480310032132c0178a070c6a048407f88c7008608444f1805d09aa102c202872b03ae059407e89030f9a23f44858823120e016c059405d8086083c0f082110216006426584d707da01743b384e71526136c14f8297046501762c0825b0a5500be01e853f021200c400c84cb0536274401782b9080a01fc53583f1150a14940bf808508361182019c109006200f400c84ef01f20fc41f6808b019e024421280a90066084412980d6809308441e080d68067) (ReplayFast.packedGroup 6 0x12423f83eb0fad003600b804109b60034025817713e100360208017001a034c06a809f00260274027807d13f9013e03e82bc801b07ec0064041832e0b22005c00b0091004e0048017008a079c14784d7057a011c020801309b5012e0228017009500c601980ef0061013600280ef0041001e01f8006806f00dc1318002801b0ffc006404b88020032024c4030019011e1b1800c808b04a40064043880a0032020c52903ce002201fc4b30019000e001876a807b000c2d7401d8006007201dc00304e500e60018658806f000c3b9403580060612019c0030d7900c60018672805f000c330402d80061a9a015c0030d6500a60018778804f000c3a0402580061be2011c0030eb9008600186888037000c34640198006198a008ca6f01de0512004c0030eed001636780038012075c1e780090032067c001844d000a01543c8400f801e0032005c365001900260088009001a001400c800a801308c4004401980220014156812f0339004600186f5143e1bb2004c7650007015c00080090006013c21c809b00aa0062004c00300a60022001c0030011002e135801b01e603e40fa40038006015c0ff8055001615bc18c800d002217ec31386a90c0a1a6a008c00d0112075a001c05703fe165c2a985950aea0154144843900160274008865f0c461a642e386a505ce0ba446d8a2f042e05bc001401788120032001c2a3000500260058694800b001450f80050136002200ac04305220b72004c28100421b2a002c057000a1b4c00a806f0dda005c0064005809e1d140118a73080a0014076881d0012075c3d48129009e1bb2004c0ed009e002406e87648013008c02780ed103a0c640ba82c5096600241e64005800a013c162802382ea045200ac28901921c2c0eb82890192009c0068289019201bc011844b0d56009400a86ec804b1da4082823d099e066c256858d07761224297800d06ba12140ee804a80470a24064806f004600940eb86d9060e0d743a2402780de00ec3764025851203243b1402380460a2403781d70ff603b406486ed01ba1d12011c28901360324363402182861fea00fc27107a1007605586c48007030c1ca800280331b2c1a387648007000c283401181ca002c226400d8e2e026c36186430e9e003433a882900221bfc3a7847900e211c43a6848f0e8d003600886ff0e9e026c361800d0e8a11dc34584d30d46163412787b5087e1cd2008c74f0136190c3618743002200343a284770d16134c351858d0b2e10fc2a9873508b61e02008c3a70ce9003602082b703260232004c40f06ba01e40938083063e212c030853d043606c410040038046002430980030b1a133c23986028013184c001858d0012182428980230c050026308860d085a17942b485cd003e06f42238602800700a404d85d50a5e1834309806700d6000c00680090b81003600680030c1a00442ee83231409004630686130032015a006c0030bb2184c2b1806d00ce075c52586130bd60302004c1d9004a1772001c00d000600bc309852f00ce01ac02081d70012183440e812905be03e4079830907a20a2a006c003005e184c2b1852f00da019c0358319008200340ec83770b8500362b1806d00ce0ddc2f940038c1a00bc0018325140a00341ae852f00ce01ac004400d864a14bc033806b0c2e010c40e80098bea07642e240038a7600c43068003004e0d6c219831f062e0fbc44440038a76008413c80ed1002102c017860d05c20f9c00181ef051600241bf8011001a06e4106400d8c1a07bc145837f00220084309806d150e0ad4092802d001a01544a7896d05c62462008c02100d201b44778a87056a0494016801c80131834309806d00ce0024421847f0b6a015c30140098c1a14ec309803100da019c00680550012131423f8850801b0084170820c801312fc2da4003881614ec010827901da0f9c018802f0c1a0b84033806b000620c41da8009024a01cc157829911110026306806700da01ac41b853b004209e4076840b07ce00c410f88010722263c1da88310012212c1458133036a05ec0b881c910662084171882e801301ac03383b509be204c494802105c204ac004882103420334159802a801314ec4ec86130126003404c8095012e019c035800900220cc4238883a80071834034806d00d60dfc2c888e5090e24f4543842d1096240413f812501ce24dc27288af00061f8a018c27901da0b4441f8308805f00842cb85530c1a079c01781d3074900be30680210c260b8401781ed03ad00be01086130b2e154c29d860d05ca075c2618279030e1a72010c0210053134430940218bd2008401180290966176c30985f50542013a014c6130c02182c02985e0804708c430940218bd20084309804f0b1a14ec01185ff01361b2c0a18278804700a404d80228053184c027858d005200bc309804f0ac601042f989c30bed00be2c68613009e14ec01785dd04f2063c2de80ef0b6500be01286128053184c2fa8025884e0232011c613009e174c2c982d90c260a0402085cf0ba206cc24484ab07961b12010c6130bd2008400585e90042000430985c900a61702010c0210046287c2ef4023806e1832010c5dd006e17fa00fc09b0ba900764a8890705c624fa00bc12905be08740a481230ab9004e0f38050801700740fc805700aa005c00982a90d1601d4005805700aa)) (q (ReplayFast.packedGroup 3 0x4c20580490232008401e80110009001e004879f07aa001c0018013004e0bc400c8039001e003413e80170065006601c8031003a00ec178832f002f00641bc857105ad002650f80088003000412580170002052c0044017800200240e0859c8003026c0218000801f00b413e86c480030094002800104d6003c076802b000609ec01b86790011003e1f3800300720c640078013000a06dc220857d0a86013453a401380160092007c0010055003600d8039005e00d427a82d68017011400b84d700260274006800b008e0122006c399057e0af426182348017005c009809d0016007c00681570ab20c2414582bf001e) (ReplayFast.packedGroup 2 0x9000600141c9800100510016000800500520bac0114001807e00940058000800b026c0098005000300040cf820d0c3a1e32002c007002605b43cf8001001a119444285b910c212840708005004a00e420584d7049e084400a82ed022500160768009000600ac13d8004801b1e7c003837b0072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16037 : (runProg 6 (evenMask 217) (s16037,get4 s16037 0) p16037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h82 h84 h94 h106 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6866,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1088,(R Z2345 u125 125),Z4683⟩,⟨⟨Z290,(R Z7156 u116 116),Z290,Z290⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z2766 u118 118) u125 125),(R Z5047 u53 53)⟩,⟨⟨Z499,Z7428,Z499,Z499⟩,(R Z1658 u94 94),Z3384,(R Z5632 u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z7830 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1961,Z3824,(R (R u61 Z6023 61) u116 116)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1149 7),(R (R Z2479 u44 44) u64 64),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u71 Z321 71),(R Z7200 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1389,(R Z2875 u127 127),(R (R Z5288 u45 45) u53 53)⟩,⟨⟨Z628,(R (R (R Z7529 u28 28) u82 82) u116 116),Z628,Z628⟩,(R u106 Z1746 106),Z3471,(R (R Z5696 u100 100) u124 124)⟩,⟨(R Z808 u112 112),(R u7 Z1996 7),(R Z3895 u76 76),Z6719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6994 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u20 20),(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z4856 u76 76)⟩,⟨⟨(R u7 Z343 7),(R Z7256 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,(R u121 Z2957 121),(R (R Z5393 u45 45) u53 53)⟩,⟨⟨Z657,(R (R Z7695 u28 28) u116 116),Z657,Z657⟩,Z1824,Z3569,(R (R (R Z5752 u63 63) u124 124) u127 127)⟩,⟨(R u84 Z945 84),Z2036,(R Z4199 u29 29),(R Z6762 u116 116)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7061,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1228,(R Z2662 u116 116),(R Z4935 u124 124)⟩,⟨⟨(R u65 Z415 65),Z7321,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1606,Z3322,(R (R (R Z5564 u29 29) u45 45) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z7761 u28 28) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1909,Z3649,(R Z5855 u124 124)⟩,⟨Z1051,(R u108 (R u106 Z2173 106) 108),(R Z4411 u29 29),Z6822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6876 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),(R u126 Z2384 126),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z294 u69 69),Z7173,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1341,Z2825,(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨(R u107 Z535 107),(R Z7448 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u1 Z1672 1),Z3422,(R Z5639 u53 53)⟩,⟨Z770,(R Z1974 u118 118),Z3854,(R u61 Z6083 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6941,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1165 71),(R u121 Z2541 121),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨(R u71 Z329 71),Z7220,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1421,Z2888,(R (R (R Z5297 u63 63) u112 112) u127 127)⟩,⟨⟨Z635,Z7605,Z635,Z635⟩,(R u106 Z1758 106),Z3517,(R (R (R Z5701 u63 63) u100 100) u127 127)⟩,⟨(R u1 Z823 1),(R u71 Z2012 71),(R Z3998 u76 76),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z7016,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u84 Z1213 84),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z4886 u76 76) u112 112)⟩,⟨⟨(R u71 Z363 71),Z7273,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1577 u29 29) u63 63),(R u121 Z3059 121),(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7710 u116 116),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1831,Z3606,(R (R (R Z5833 u45 45) u53 53) u124 124)⟩,⟨(R u84 Z1001 84),Z2045,(R Z4239 u53 53),(R Z6777 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7072 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1271 121),Z2668,Z4985⟩,⟨⟨(R u65 Z430 65),Z7352,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3335,(R (R Z5573 u29 29) u53 53)⟩,⟨⟨(R u7 Z719 7),Z7777,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1920 u69 69),Z3672,(R (R Z5861 u63 63) u127 127)⟩,⟨Z1060,(R u108 (R u107 Z2220 107) 108),(R (R Z4467 u63 63) u127 127),Z6834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6899 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1128 u82 82) u94 94) u118 118),Z2401,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R Z298 u69 69),Z7182,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2854,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z548,Z7463,Z548,Z548⟩,(R u65 Z1698 65),Z3428,(R (R Z5661 u100 100) u124 124)⟩,⟨Z777,(R u7 Z1981 7),Z3861,(R (R u61 Z6343 61) u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6972 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),(R u121 Z2548 121),(R (R Z4834 u53 53) u76 76)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z7238 u28 28),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1443 u76 76) u124 124),Z2912,(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R Z646 u69 69),Z7636,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1791 u43 43),Z3530,(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127)⟩,⟨(R u65 Z854 65),(R u71 Z2019 71),(R Z4026 u76 76),Z6743⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7025 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1220 84),Z2623,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z367 71),(R Z7293 u82 82),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1582,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R Z5430 u29 29) u63 63) u127 127)⟩,⟨⟨Z683,(R Z7735 u28 28),Z683,Z683⟩,(R Z1893 u45 45),Z3616,(R (R (R Z5842 u63 63) u112 112) u127 127)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z2059,(R Z4283 u45 45),Z6786⟩⟩,⟨⟨⟨Z267,(R Z7080 u116 116),Z267,Z267⟩,(R u121 Z1279 121),Z2674,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z472,(R (R Z7360 u28 28) u116 116),Z472,Z472⟩,Z1642,Z3352,(R (R (R Z5580 u29 29) u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),Z7798,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1928,Z3759,(R Z5866 u124 124)⟩,⟨(R Z1070 u69 69),(R u108 (R u107 Z2224 107) 108),(R (R (R Z4511 u63 63) u100 100) u127 127),(R (R Z6846 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6920,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1139 7),(R (R Z2451 u112 112) u127 127),(R (R Z4747 u53 53) u76 76)⟩,⟨⟨(R u7 Z310 7),Z7193,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1374,Z2863,(R Z5243 u53 53)⟩,⟨⟨Z599,(R Z7477 u116 116),Z599,Z599⟩,Z1712,Z3443,(R (R (R Z5691 u100 100) u112 112) u124 124)⟩,⟨Z798,(R u7 Z1990 7),Z3866,(R (R u61 (R Z6563 u28 28) 61) u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6977,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1184,Z2560,(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u7 Z339 7),(R Z7249 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2927 u116 116) u118 118),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R Z651 u69 69),Z7668,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1814 u100 100),Z3550,(R Z5743 u53 53)⟩,⟨(R Z887 u20 20),Z2024,(R (R Z4042 u76 76) u124 124),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1224,Z2656,(R (R (R (R Z4903 u63 63) u76 76) u124 124) u127 127)⟩,⟨⟨Z387,Z7299,Z387,Z387⟩,(R Z1602 u127 127),(R u126 Z3305 126),(R (R (R (R Z5531 u29 29) u63 63) u100 100) u127 127)⟩,⟨⟨(R Z702 u94 94),(R (R Z7746 u28 28) u116 116),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1902,Z3642,(R (R Z5850 u112 112) u124 124)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2079 u100 100),(R Z4379 u29 29),Z6810⟩⟩,⟨⟨⟨Z286,(R (R Z7135 u28 28) u116 116),Z286,Z286⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2683,(R (R Z5038 u53 53) u112 112)⟩,⟨⟨(R u106 Z484 106),(R Z7381 u116 116),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1652,Z3372,(R (R (R (R Z5586 u29 29) u63 63) u124 124) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z7810 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1950 u46 46) u54 54),Z3776,(R (R (R Z5872 u63 63) u124 124) u127 127)⟩,⟨Z1076,Z2325,(R Z4654 u112 112),(R Z6861 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6867 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1100 u30 30) u54 54),(R (R Z2346 u105 105) u125 125),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z291,(R Z7161 u116 116),Z291,Z291⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2767 u118 118) u125 125),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z514,(R Z7445 u28 28),Z514,Z514⟩,Z1659,Z3385,(R (R Z5634 u53 53) u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z7832 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1963,Z3825,(R u61 Z6031 61)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6936 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1158 71),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4780 u53 53) u76 76)⟩,⟨⟨(R u71 Z322 71),Z7201,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1390,(R Z2876 u127 127),(R (R (R Z5291 u45 45) u63 63) u127 127)⟩,⟨⟨Z629,(R Z7547 u82 82),Z629,Z629⟩,(R u106 Z1755 106),Z3495,(R (R (R Z5697 u63 63) u100 100) u127 127)⟩,⟨(R (R Z809 u76 76) u112 112),(R u7 Z1997 7),(R Z3947 u112 112),Z6724⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6995 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1209 84),(R (R Z2586 u54 54) u58 58),(R (R (R (R Z4882 u45 45) u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z344 7),Z7265,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1558,(R u121 Z2962 121),(R (R (R Z5396 u45 45) u63 63) u127 127)⟩,⟨⟨Z663,Z7698,Z663,Z663⟩,Z1825,Z3570,(R (R (R (R Z5822 u45 45) u63 63) u112 112) u127 127)⟩,⟨(R u84 Z947 84),Z2041,Z4211,Z6764⟩⟩,⟨⟨⟨(R u84 Z179 84),Z7063,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u121 Z1265 121),(R Z2663 u116 116),(R Z4950 u124 124)⟩,⟨⟨(R u65 Z418 65),Z7331,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1614,Z3323,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z7766 u28 28) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1911,Z3661,(R (R Z5856 u63 63) u127 127)⟩,⟨Z1053,(R u108 (R u106 Z2175 106) 108),(R (R (R Z4417 u29 29) u63 63) u127 127),Z6823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6881 u116 116),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1125 u82 82) u118 118),(R u126 (R u106 Z2391 106) 126),(R Z4711 u53 53)⟩,⟨⟨(R Z295 u69 69),Z7175,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1358,(R Z2848 u53 53),(R Z5200 u45 45)⟩,⟨⟨(R u107 Z538 107),(R (R Z7451 u28 28) u116 116),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1689 65),Z3424,(R (R Z5642 u63 63) u127 127)⟩,⟨Z771,(R Z1975 u118 118),Z3858,(R u61 Z6143 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z6957 u82 82) u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1167 71),(R u121 Z2542 121),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z7225 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1422 84),(R (R Z2899 u54 54) u64 64),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z637,(R Z7610 u116 116),Z637,Z637⟩,(R Z1761 u100 100),Z3519,(R (R (R (R Z5704 u53 53) u63 63) u100 100) u127 127)⟩,⟨(R u65 Z849 65),(R u71 Z2013 71),(R Z4006 u76 76),Z6740⟩⟩,⟨⟨⟨Z88,Z7017,Z88,Z88⟩,(R u84 Z1215 84),Z2613,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z7276 u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1579 u29 29) u63 63),(R u121 (R u107 Z3060 107) 121),(R (R (R Z5414 u53 53) u63 63) u127 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7713,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1834,Z3611,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127)⟩,⟨(R u84 Z1002 84),Z2047,(R (R Z4249 u63 63) u127 127),Z6780⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7074,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1274 121),Z2669,(R Z4987 u53 53)⟩,⟨⟨(R Z436 u105 105),(R Z7354 u28 28),(R Z436 u105 105),(R Z436 u105 105)⟩,Z1638,Z3337,(R Z5574 u29 29)⟩,⟨⟨(R u7 Z722 7),(R Z7780 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1922 u69 69),Z3689,(R (R (R Z5862 u63 63) u124 124) u127 127)⟩,⟨Z1062,(R u108 (R u107 Z2221 107) 108),(R (R Z4498 u53 53) u100 100),(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6905,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1132 7),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩,⟨⟨(R u7 Z302 7),Z7187,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1370,Z2855,(R (R Z5231 u29 29) u53 53)⟩,⟨⟨Z551,(R Z7466 u116 116),Z551,Z551⟩,(R u65 Z1701 65),Z3434,(R (R (R Z5662 u63 63) u100 100) u127 127)⟩,⟨Z779,(R u7 Z1984 7),Z3862,(R u61 (R Z6547 u28 28) 61)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6973,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),(R u121 Z2550 121),(R (R Z4836 u76 76) u124 124)⟩,⟨⟨(R u7 Z335 7),Z7240,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1484,Z2914,(R (R (R Z5312 u63 63) u124 124) u127 127)⟩,⟨⟨(R Z647 u69 69),(R Z7641 u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u107 Z1802 107),Z3545,(R (R Z5730 u45 45) u124 124)⟩,⟨(R u65 Z856 65),(R u71 Z2021 71),(R Z4027 u76 76),(R Z6746 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1221 84),Z2632,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z368 71),Z7294,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1590,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨Z689,(R (R Z7739 u28 28) u116 116),Z689,Z689⟩,Z1898,Z3619,(R (R Z5843 u53 53) u112 112)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z2072,Z4291,Z6788⟩⟩,⟨⟨⟨Z268,(R Z7105 u116 116),Z268,Z268⟩,(R u121 Z1280 121),Z2677,(R Z5010 u124 124)⟩,⟨⟨(R u106 Z473 106),Z7370,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1649,Z3353,(R (R Z5581 u29 29) u53 53)⟩,⟨⟨(R u71 Z736 71),Z7800,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1931,Z3760,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨(R Z1072 u69 69),(R u108 (R u107 Z2225 107) 108),Z4531,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6924,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1141 7),Z2463,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u7 Z317 7),Z7194,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1375,Z2864,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R Z621 u45 45),(R Z7481 u116 116),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1724,Z3445,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127)⟩,⟨(R Z805 u76 76),(R u7 Z1992 7),Z3868,(R u61 Z6583 61)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6980 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2576,(R (R Z4846 u76 76) u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z7250 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1496 u94 94) u125 125),(R Z2928 u118 118),(R (R (R Z5362 u63 63) u100 100) u127 127)⟩,⟨⟨Z652,(R Z7671 u116 116),Z652,Z652⟩,Z1819,Z3564,(R (R Z5746 u63 63) u127 127)⟩,⟨(R Z938 u20 20),Z2030,(R (R (R Z4046 u63 63) u76 76) u127 127),Z6756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1225 84),Z2659,Z4924⟩,⟨⟨(R u1 Z389 1),Z7300,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1603 u127 127),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z5534 u29 29) u45 45)⟩,⟨⟨(R Z703 u94 94),(R Z7749 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1903,Z3644,(R (R (R Z5851 u63 63) u112 112) u127 127)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z2080 u112 112),(R (R Z4391 u29 29) u45 45),Z6811⟩⟩,⟨⟨⟨Z287,Z7145,Z287,Z287⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2758,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u106 Z485 106),Z7383,(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1653 u94 94),Z3373,(R (R (R Z5597 u63 63) u100 100) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z7817 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1951,Z3780,(R u61 Z5963 61)⟩,⟨Z1077,Z2336,(R (R (R Z4670 u63 63) u112 112) u127 127),Z6862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6868,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1101 u30 30) u54 54),(R u126 (R u106 Z2380 106) 126),Z4698⟩,⟨⟨Z292,(R Z7165 u116 116),Z292,Z292⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z2769 u118 118) u125 125),(R Z5051 u53 53)⟩,⟨⟨(R Z515 u43 43),(R Z7446 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u1 Z1663 1),Z3386,(R (R Z5636 u112 112) u124 124)⟩,⟨Z754,Z1965,Z3829,(R u61 Z6043 61)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1161 71),(R u121 Z2535 121),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z7204 u82 82),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1391,(R Z2877 u127 127),(R (R Z5294 u53 53) u112 112)⟩,⟨⟨Z631,(R (R Z7550 u82 82) u116 116),Z631,Z631⟩,(R u106 Z1756 106),Z3498,(R Z5699 u100 100)⟩,⟨(R (R Z810 u76 76) u112 112),(R u71 Z2007 71),Z3955,Z6733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6999 u28 28) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1210,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R u71 Z361 71),Z7267,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1559,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R Z5402 u63 63) u112 112) u127 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7705,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1828,Z3572,(R (R (R Z5827 u45 45) u63 63) u127 127)⟩,⟨(R u84 Z952 84),Z2042,(R Z4223 u45 45),(R Z6769 u28 28)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z7068 u82 82),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1268 121),(R Z2664 u116 116),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u65 Z421 65),Z7337,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3326,(R (R (R Z5568 u29 29) u53 53) u112 112)⟩,⟨⟨(R u7 Z714 7),(R (R Z7768 u28 28) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1914,Z3663,(R (R (R Z5859 u53 53) u63 63) u127 127)⟩,⟨Z1054,(R u108 (R u106 Z2177 106) 108),(R (R (R Z4419 u29 29) u63 63) u127 127),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6883 u116 116),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1126 u94 94) u118 118),(R u126 (R u106 Z2393 106) 126),(R (R (R Z4719 u53 53) u63 63) u127 127)⟩,⟨⟨(R Z296 u69 69),Z7179,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2849 u53 53) u63 63),(R Z5206 u124 124)⟩,⟨⟨(R Z540 u76 76),(R Z7459 u116 116),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u65 Z1692 65),Z3425,(R (R Z5646 u63 63) u127 127)⟩,⟨Z774,(R Z1976 u118 118),Z3859,(R u61 (R Z6311 u28 28) 61)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6964,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1169 71),(R u121 Z2544 121),(R (R (R (R Z4825 u29 29) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z331 71),Z7226,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1425 84),(R (R Z2900 u54 54) u64 64),(R Z5303 u53 53)⟩,⟨⟨Z641,Z7613,Z641,Z641⟩,(R Z1787 u43 43),Z3521,(R (R Z5705 u100 100) u124 124)⟩,⟨(R u65 Z851 65),(R u71 Z2016 71),(R (R Z4018 u45 45) u76 76),Z6741⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7020 u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1217,Z2619,(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z7285 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1580,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R Z5416 u63 63) u127 127)⟩,⟨⟨Z679,(R Z7716 u116 116),Z679,Z679⟩,Z1837,Z3612,(R (R (R Z5836 u45 45) u63 63) u127 127)⟩,⟨(R u84 Z1004 84),Z2048,(R (R Z4251 u63 63) u127 127),(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7075,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1276 121),Z2671,(R Z4989 u124 124)⟩,⟨⟨Z440,(R Z7355 u28 28),Z440,Z440⟩,Z1639,Z3339,(R (R (R Z5576 u29 29) u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z7785 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1923 u69 69),Z3754,(R Z5863 u53 53)⟩,⟨Z1064,(R u108 (R u107 Z2222 107) 108),(R (R (R Z4509 u63 63) u100 100) u127 127),(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6910,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1135 7),(R u107 Z2438 107),(R Z4734 u76 76)⟩,⟨⟨(R u7 Z308 7),Z7189,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1372,Z2857,(R (R (R Z5234 u29 29) u63 63) u127 127)⟩,⟨⟨Z557,Z7469,Z557,Z557⟩,(R u65 Z1704 65),Z3437,(R (R (R Z5685 u45 45) u100 100) u124 124)⟩,⟨Z780,(R u7 Z1986 7),Z3863,(R u61 (R Z6551 u28 28) 61)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6975,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1175 71),(R u121 Z2551 121),(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z336 7),Z7241,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1487,Z2924,(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R Z649 u69 69),(R (R Z7650 u28 28) u116 116),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u107 Z1805 107),Z3546,(R (R (R Z5731 u45 45) u63 63) u127 127)⟩,⟨(R Z859 u82 82),(R u71 Z2022 71),(R Z4030 u76 76),Z6748⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7043 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1222,Z2651,(R (R (R Z4899 u53 53) u76 76) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z7297 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1591,(R u126 Z3202 126),(R (R (R Z5505 u53 53) u63 63) u127 127)⟩,⟨⟨Z691,(R Z7741 u28 28),Z691,Z691⟩,Z1899,Z3620,(R (R (R Z5846 u63 63) u112 112) u127 127)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R Z2077 u100 100) u112 112),(R (R Z4311 u63 63) u127 127),(R Z6791 u116 116)⟩⟩,⟨⟨⟨Z269,(R Z7126 u116 116),Z269,Z269⟩,Z1282,Z2678,(R (R (R Z5035 u45 45) u63 63) u127 127)⟩,⟨⟨(R u106 Z476 106),Z7377,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1650,Z3355,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z7801 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1948 u46 46) u54 54),Z3762,(R (R (R Z5870 u53 53) u63 63) u127 127)⟩,⟨(R Z1073 u69 69),(R u107 Z2232 107),(R Z4627 u45 45),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6925,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z319 71),Z7195,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1381,(R Z2872 u127 127),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z7510 u82 82) u116 116),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1735,Z3452,(R Z5693 u100 100)⟩,⟨(R (R Z806 u76 76) u112 112),(R u7 Z1993 7),Z3875,(R u61 Z6679 61)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6985,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z7252 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2930 u116 116) u118 118),(R Z5371 u124 124)⟩,⟨⟨Z653,Z7673,Z653,Z653⟩,Z1821,Z3566,(R (R (R Z5749 u53 53) u63 63) u127 127)⟩,⟨(R Z940 u20 20),Z2032,Z4099,Z6757⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7051 u116 116),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1226 84),(R Z2660 u116 116),(R Z4930 u112 112)⟩,⟨⟨(R u1 Z392 1),Z7302,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1604 u127 127),Z3318,(R (R (R Z5541 u29 29) u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R (R Z7752 u28 28) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1905,Z3645,(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127)⟩,⟨Z1023,(R (R Z2081 u100 100) u112 112),(R Z4399 u29 29),Z6813⟩⟩,⟨⟨⟨Z288,(R Z7150 u116 116),Z288,Z288⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2761,(R (R (R Z5041 u63 63) u112 112) u127 127)⟩,⟨⟨(R u106 Z486 106),(R (R Z7401 u28 28) u82 82),(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1654 u94 94),Z3375,(R (R Z5628 u45 45) u53 53)⟩,⟨⟨(R u71 Z746 71),(R Z7821 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1954,Z3783,(R u61 Z6003 61)⟩,⟨Z1079,(R (R Z2342 u105 105) u125 125),Z4674,Z6863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6872 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1105,(R u126 Z2382 126),(R Z4702 u124 124)⟩,⟨⟨Z293,(R Z7172 u116 116),Z293,Z293⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z2770 u118 118) u125 125),(R (R (R Z5053 u53 53) u63 63) u127 127)⟩,⟨⟨(R Z519 u43 43),(R Z7447 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u1 Z1666 1),Z3388,(R (R (R Z5637 u63 63) u112 112) u127 127)⟩,⟨Z758,(R Z1971 u118 118),Z3830,(R u61 (R Z6063 u28 28) 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1163 71),(R u121 Z2538 121),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z328 71),Z7216,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1393,Z2878,(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z632,(R (R Z7559 u82 82) u116 116),Z632,Z632⟩,Z1757,Z3505,(R (R Z5700 u100 100) u124 124)⟩,⟨(R u1 Z814 1),(R u71 Z2010 71),(R Z3974 u76 76),Z6735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7009,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1212,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R Z4885 u53 53) u76 76) u112 112)⟩,⟨⟨(R u71 Z362 71),(R Z7270 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1574 u29 29),(R u121 (R u107 Z3058 107) 121),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7707,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1830,Z3579,(R (R (R Z5831 u45 45) u63 63) u127 127)⟩,⟨Z969,Z2044,(R Z4237 u53 53),Z6773⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7069,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1270 121),Z2667,(R (R (R Z4978 u29 29) u63 63) u127 127)⟩,⟨⟨(R u65 Z424 65),Z7346,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3333,(R (R (R (R Z5571 u29 29) u63 63) u112 112) u127 127)⟩,⟨⟨(R u7 Z716 7),Z7776,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1919 u69 69),Z3668,(R Z5860 u124 124)⟩,⟨Z1058,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z4450,Z6832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6894,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),(R u126 Z2394 126),(R Z4722 u124 124)⟩,⟨⟨(R Z297 u69 69),Z7181,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2852,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z547,Z7461,Z547,Z547⟩,(R u65 Z1695 65),Z3427,(R (R (R Z5649 u53 53) u63 63) u127 127)⟩,⟨Z776,Z1977,Z3860,(R u61 Z6323 61)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6971,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1171 71),(R u121 Z2547 121),(R Z4832 u76 76)⟩,⟨⟨(R u71 Z332 71),Z7232,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1431 84),(R (R Z2904 u54 54) u64 64),(R (R (R Z5309 u53 53) u63 63) u127 127)⟩,⟨⟨Z644,(R Z7616 u116 116),Z644,Z644⟩,Z1788,Z3528,(R (R (R Z5706 u63 63) u100 100) u127 127)⟩,⟨(R u65 Z853 65),(R u71 Z2018 71),(R (R Z4022 u76 76) u112 112),Z6742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7021,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1219 84),Z2620,(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z7292 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1581,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z5417 u63 63) u124 124) u127 127)⟩,⟨⟨Z680,(R Z7721 u116 116),Z680,Z680⟩,Z1871,Z3613,(R (R (R (R Z5837 u45 45) u63 63) u124 124) u127 127)⟩,⟨(R u84 Z1013 84),Z2053,(R Z4267 u100 100),Z6785⟩⟩,⟨⟨⟨Z247,Z7077,Z247,Z247⟩,(R u121 Z1277 121),Z2672,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z452,(R Z7356 u28 28),Z452,Z452⟩,Z1641,Z3351,(R (R Z5577 u29 29) u53 53)⟩,⟨⟨(R u7 Z725 7),Z7797,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1924,Z3756,(R (R (R Z5865 u53 53) u63 63) u127 127)⟩,⟨Z1067,(R u108 (R u107 Z2223 107) 108),(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6915 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1137 7),(R u107 Z2440 107),(R Z4745 u76 76)⟩,⟨⟨(R u7 Z309 7),(R Z7192 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1373,Z2858,(R Z5240 u112 112)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z7472 u116 116),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1706 u105 105),Z3441,(R (R (R (R Z5686 u45 45) u63 63) u100 100) u127 127)⟩,⟨Z787,(R u7 Z1987 7),Z3864,(R u61 (R Z6559 u28 28) 61)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6976,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2556,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u7 Z337 7),Z7247,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1490,(R (R Z2926 u116 116) u118 118),(R (R (R Z5339 u29 29) u63 63) u127 127)⟩,⟨⟨(R Z650 u69 69),Z7667,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u107 Z1808 107),Z3547,(R (R Z5736 u112 112) u124 124)⟩,⟨Z882,(R u71 Z2023 71),(R Z4038 u76 76),Z6749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1223,Z2655,(R (R (R (R Z4900 u53 53) u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z370 71),Z7298,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1601 u127 127),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R (R Z5520 u29 29) u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),(R Z7743 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1900,Z3633,(R (R (R (R Z5849 u53 53) u63 63) u112 112) u127 127)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z2078 u100 100) u112 112),(R (R Z4365 u63 63) u127 127),(R Z6799 u82 82)⟩⟩,⟨⟨⟨Z285,(R Z7132 u28 28),Z285,Z285⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2680,(R Z5036 u112 112)⟩,⟨⟨Z483,Z7378,Z483,Z483⟩,Z1651,Z3357,(R (R (R Z5585 u29 29) u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z7802,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1949 u46 46) u54 54),Z3763,(R (R (R (R Z5871 u53 53) u63 63) u124 124) u127 127)⟩,⟨(R Z1075 u69 69),(R u107 (R Z2241 u105 105) 107),(R Z4651 u112 112),Z6858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4771 u76 76)⟩,⟨⟨(R u71 Z320 71),Z7197,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1384,(R Z2873 u127 127),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨Z626,(R (R Z7520 u82 82) u116 116),Z626,Z626⟩,(R u106 Z1743 106),Z3454,(R Z5695 u100 100)⟩,⟨(R (R Z807 u76 76) u112 112),(R u7 Z1995 7),Z3881,(R (R u61 Z6683 61) u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6990 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1203 u20 20),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z4852 u76 76) u112 112)⟩,⟨⟨(R u7 Z342 7),(R (R Z7255 u28 28) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2955 121),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨Z654,(R Z7691 u28 28),Z654,Z654⟩,Z1822,Z3568,(R Z5750 u124 124)⟩,⟨(R Z942 u20 20),Z2035,Z4102,Z6759⟩⟩,⟨⟨⟨Z163,Z7060,Z163,Z163⟩,(R u84 Z1227 84),(R Z2661 u116 116),(R Z4933 u53 53)⟩,⟨⟨(R u1 Z398 1),Z7306,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1605 u127 127),Z3319,(R (R (R Z5562 u29 29) u45 45) u53 53)⟩,⟨⟨(R u7 Z707 7),(R (R Z7757 u28 28) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1908,Z3647,Z5854⟩,⟨(R Z1044 u29 29),(R (R Z2082 u100 100) u112 112),(R (R Z4407 u29 29) u53 53),(R Z6816 u116 116)⟩⟩,⟨⟨⟨Z289,Z7153,Z289,Z289⟩,Z1317,Z2764,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z487 u76 76),(R Z7421 u116 116),(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1655 u94 94),Z3382,(R (R (R Z5631 u45 45) u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z7825 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1957,Z3823,(R u61 Z6011 61)⟩,⟨Z1082,(R (R Z2344 u105 105) u125 125),(R Z4679 u53 53),Z6864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16037 ok16037)
