import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 8191237151226128269324) (lf 90117)) (node (lf 15235063971) (lf 954848888681562140) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 8412697187890150195264) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833871) (lf 138003608223776) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10268778629) (lf 9328836666) (lf 882806692101259286) (lf 10268778629)) (node (lf 11476942986) (lf 123151745351724) (lf 11476942986) (lf 11476942986)) (node (lf 15101173905) (lf 1117004865827684428) (lf 15101173905) (lf 15101173905)) (node (lf 17114783975) (lf 1103503966308384816) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1117024658312331376) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 1098977826827436180) (lf 9371864822732938641460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354006204568) (lf 134699301470216) (lf 136354006204568) (lf 136354006204568)) (node (lf 3277077) (lf 8781280757807751200776) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897477251082) (lf 1080980469002928212) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 1116998268757737530) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 134702523645972) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 891813890416492552) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335429) (lf 123155503964256) (lf 6125057704176870785044) (lf 1335429)) (node (lf 1368103) (lf 819754091852234796) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 954875276826345544) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723713584) (lf 1103492970386636836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017446539126980612) (lf 105562176667712) (lf 828753601236353050) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 139646433148972) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 1080980466318524500) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941725) (lf 138004682702958) (lf 1941725) (lf 1941725))) (node (node (lf 99516339658901) (lf 10201251884) (lf 7969876238833885413418) (lf 99516339658901)) (node (lf 105015642742935) (lf 100061329965110) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1103490769484300296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277089) (lf 6493929528659879837704) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 1144050654995529848) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 116554004594746) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400238163494748198) (lf 1130496975025029142) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 882806691967041556) (lf 4630585349)) (node (lf 1368229) (lf 954863182198259756) (lf 1368229) (lf 1368229)) (node (lf 112163810721930) (lf 1117009263874179144) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 1103490771497566246) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 116557561380948) (lf 999895880608120864) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1117024657037197356) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1144040757645852758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 1103512763743715396) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 864791194214334518) (lf 972885284000301124) (lf 10256632915856606773254)) (node (lf 136901614297241) (lf 918834384642572342) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701911) (lf 1103472078054785036) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 909801896485847048) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 810733700605444124) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1144039658134208570) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 137999044313114) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 7231799293808627335180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 9329000492) (lf 7231817313704694988822) (lf 13221798021)) (node (lf 1515657) (lf 136347495383084) (lf 1515657) (lf 1515657)) (node (lf 121509793849485) (lf 1035951066443415624) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 1130514568553513002) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 1035947770391609434) (lf 7969786163542802956324) (lf 3288473609)) (node (lf 1080969475564880016) (lf 98963160514612) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287348821) (lf 1144039658134257764) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 1103512765488545886) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 1026926278358106176) (lf 8781623061066245931070) (lf 119309428007063)) (node (lf 11584834533905444192282) (lf 9150593966940080570422) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139652943790238) (lf 1130514566540247052) (lf 139652943790238) (lf 139652943790238)) (node (lf 3211591) (lf 7453232278088559411208) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 1144000075715264540) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 1035933474257174592) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 134701314785312) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424633) (lf 828753600296828940) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155655) (lf 9060565003) (lf 675621310113693716) (lf 155655)) (node (lf 12013887651) (lf 1026906483659030556) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332299202606) (lf 1130494776941264932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 106507) (lf 126450682773515) (lf 1071957876451164182) (lf 106507)) (node (lf 26941055131661) (lf 131948912115756) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034056848) (lf 1026937269984608340) (lf 15034056848) (lf 15034056848)) (node (lf 206716307161176) (lf 134702926594110) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 864776900563173404) (lf 7969885243834116915238) (lf 14161207443)) (node (lf 34638307581975) (lf 9150539922645040398388) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 1103473177297993736) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 6493920521460625080328) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 131951596798038) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608588390430) (lf 5771952186) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 1103489670777962516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 7969849198544423469064) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 136349643497592) (lf 8191093040436098662420) (lf 1597575)) (node (lf 10847144907794593103878) (lf 918833285130780716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477229061188648968) (lf 1026932871938015304) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1974511) (lf 1130525563267301412) (lf 1974511) (lf 1974511))) (node (node (lf 7526974222789667537028) (lf 112159246352456) (lf 792723697592205344) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1144034160575987756) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 9372026969911710318676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640414) (lf 1130514569895690302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516339626117) (lf 10201415724) (lf 999900284157935664) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 100062672142390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1103500665089097736) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 7453160220494521352200) (lf 3211559) (lf 3211559))) (node (node (lf 120956816408724) (lf 85766739165212) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362592289) (lf 1144030862041055290) (lf 4362592289) (lf 4362592289)) (node (lf 16577847527) (lf 138001058545686) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 6124985642184786214924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 100064886702124) (lf 7969849205141493235732) (lf 2483200005)) (node (lf 12416508041) (lf 1144014369366392876) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 125351037157448) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1130522264866586662) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 1117009264881107028) (lf 118759604551712) (lf 1433745)) (node (lf 62125695672337) (lf 819754093060210740) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 9150593986731289870426) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 1130522267014070342) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834835) (lf 1144014371111813174) (lf 972886383511928902) (lf 100615582834835)) (node (lf 12416622745) (lf 1116992771199664182) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 1130496974353940492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 6125057697579801018376) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 8412535038512355262492) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1144040757645852730) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 1130500273828397082) (lf 16712081639) (lf 16712081639)) (node (lf 3408241) (lf 7305604284502109274124) (lf 3408241) (lf 3408241)))) (node (node (node (lf 319495) (lf 139647305891884) (lf 891795194289324054) (lf 319495)) (node (lf 58827026571307) (lf 105558888153132) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758931085) (lf 1080989262411497544) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 1130534359763107882) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187981) (lf 1144034161180262490) (lf 828755801064947750) (lf 1187981)) (node (lf 3959873587) (lf 864790089333997620) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 9372063008604333998182) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 5682227753418909384712) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 116558433779784) (lf 8781541999571487998020) (lf 828746454143238280)) (node (lf 483357) (lf 1116992771199942710) (lf 483357) (lf 483357)) (node (lf 1585320401457315872) (lf 1103512759985618956) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 6494019600652427411464) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516209168) (lf 9150449837458353291292) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926681115943859833552900) (lf 918839882871832640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957302001868) (lf 138000520839200) (lf 131957302001868) (lf 131957302001868)) (node (lf 3187075) (lf 8191102043237306908684) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 10201653292) (lf 7231799298206673846292) (lf 548875)) (node (lf 55528894341157) (lf 9371927859933582409756) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 9371972915721065496640) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 139654084813030) (lf 134702523777060) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1155211) (lf 136348770959418) (lf 8191237156723686408214) (lf 1155211)) (node (lf 26941055082509) (lf 1144026463994478636) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1144030862041071700) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 138001998348358) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801187861) (lf 1035913686403563548) (lf 8191147095726255112234) (lf 46732801187861)) (node (lf 105015777091763) (lf 9150593965840568942644) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 1103478674856214536) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 7453151213295266594824) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 1144034162321113178) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117039) (lf 126450682888250) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3211615) (lf 8191237149027105013768) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335443) (lf 85771235573788) (lf 7305658332095684329492) (lf 1335443)) (node (lf 15503515811) (lf 1035926877187244076) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 1117004865827602504) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177905) (lf 1103478676869480486) (lf 16175177905) (lf 16175177905))) (node (node (lf 385041) (lf 125353386082376) (lf 792724797103849504) (lf 385041)) (node (lf 16040468655) (lf 125351439925292) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 1117012562409111638) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310257855) (lf 1130534361105285182) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6641530511650192507012) (lf 864790094702706740) (lf 7453376415266868084784) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 1103512759717183496) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 828747002958528520) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 1026906483658686492) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 131948912230458) (lf 106115624272048) (lf 106115624272048)) (node (lf 15503777959) (lf 1130511268676403222) (lf 15503777959) (lf 15503777959)) (node (lf 3424615) (lf 7010429357724455305228) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 116553870049287) (lf 8191237155624174780436) (lf 10000343173)) (node (lf 11879620745) (lf 116553870164012) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 136347495612488) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 1130534359494672422) (lf 2056419) (lf 2056419))) (node (node (lf 1433735) (lf 123154362794070) (lf 972885277557686304) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 98960878813236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 47834326425623) (lf 9371981937213971415130) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 1130534361642156102) (lf 3482023) (lf 3482023))) (node (node (lf 819738705199775878) (lf 125354526933050) (lf 999917876880851032) (lf 819738705199775878)) (node (lf 16711688377) (lf 9371900852629469298742) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 138001058463756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 7305649318299359805448) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 85766739279900) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1117024657037197370) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 1103490770692259866) (lf 1974501) (lf 1974501)) (node (lf 3359091) (lf 101164465258508) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1116991672695062580) (lf 7231871356900223533078) (lf 1368199)) (node (lf 58827831861283) (lf 105560230330412) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 1080990361923141704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 1130507971886301232) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 7305703377987562766374) (lf 1204243)) (node (lf 12282388643) (lf 9150449850652492824628) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1103458883646619656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 6272523563778688778248) (lf 3211535) (lf 3211535))) (node (node (lf 972878684850651272) (lf 126454038577224) (lf 7969903275824812474438) (lf 972878684850651272)) (node (lf 434221) (lf 105557948629050) (lf 434221) (lf 434221)) (node (lf 15101305049) (lf 1130488178797658132) (lf 15101305049) (lf 15101305049)) (node (lf 3195211) (lf 828759097586614280) (lf 3195211) (lf 3195211))) (node (node (lf 3422855203) (lf 85767678918684) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 134703328296992) (lf 62129856929871) (lf 62129856929871)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201653320) (lf 8191048004439824875540) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9371981903129110954012) (lf 12148056197) (lf 12148056197)) (node (lf 15436669062) (lf 1080969471202246720) (lf 15436669062) (lf 15436669062)) (node (lf 1144046262788341934) (lf 1103489671851704356) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1155085) (lf 105557948629003) (lf 8781623039076013375510) (lf 1155085)) (node (lf 3288719399) (lf 1117009263874179116) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 138003206307928) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626131) (lf 10201022508) (lf 7453340383171314171946) (lf 99516339626131)) (node (lf 101717107859607) (lf 9150666023434607001652) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1103486371437723656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 5682272789415183171592) (lf 3326235) (lf 3326235))) (node (node (lf 2214830107) (lf 126454038610022) (lf 2214830107) (lf 2214830107)) (node (lf 864796144030826654) (lf 139646433034298) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 1103472078725873686) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 7969903241739952013320) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 828759098391920660) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1144013269854748716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1026937269984591944) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1103486373450989606) (lf 974931) (lf 974931))) (node (node (lf 647175) (lf 112159514869836) (lf 999890383049900064) (lf 647175)) (node (lf 12819226791) (lf 1144040757645852716) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1117018059967332438) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443547838) (lf 1103500669115629636) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7822230220957683957892) (lf 1035926880543096884) (lf 891817192172601406) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 8486367065097252634678) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1130485979237498892) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 101164196823048) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 810733698726395932) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1144034160575987770) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 1103500666028621846) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457387) (lf 7969660049559096819724) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 119856096297004) (lf 8191246162823429537812) (lf 11074117765)) (node (lf 1351817) (lf 125351036928044) (lf 1351817) (lf 1351817)) (node (lf 15906480331) (lf 119853881704520) (lf 15906480331) (lf 15906480331)) (node (lf 1859763) (lf 138001058709546) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 131950455947350) (lf 828753601907441700) (lf 1140957193)) (node (lf 132504104607919) (lf 981883680853540916) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 9372063002007264231514) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1103512764146368586) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 105563317403712) (lf 8781532989073698357310) (lf 101715094462613)) (node (lf 4228341803) (lf 1116992771199778870) (lf 4228341803) (lf 4228341803)) (node (lf 139653010940122) (lf 1130511268005314572) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227973) (lf 6494001586253917896712) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732817) (lf 1026906483658801180) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 954868679756546112) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1130525562596212762) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506547) (lf 999876089398689804) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772475125814) (lf 7231916392896497319958) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 112155286896684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1117024657037197384) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1130512369932877872) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 1144040758250029158) (lf 909828290939273254) (lf 3422740499)) (node (lf 101716973625493) (lf 1008905279020531764) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930329) (lf 1103464381204840456) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326223) (lf 7305541231908302716936) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 139648178307144) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1026926274868150330) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 7969786148149640167432) (lf 3342667) (lf 3342667))) (node (node (lf 6644097059) (lf 1080949679992668188) (lf 6644097059) (lf 6644097059)) (node (lf 1026932878448541828) (lf 1026926274868330560) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897071) (lf 134703730999328) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506559) (lf 891813890684928012) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 7453376395475658784780) (lf 155653)) (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 981890278997311552) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826438324303) (lf 134706147213344) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268844169) (lf 119855827861562) (lf 891813891356016662) (lf 10268844169)) (node (lf 95668988559498) (lf 125351037042732) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174915729) (lf 9150611993433217990732) (lf 16174915729) (lf 16174915729)) (node (lf 17114783927) (lf 1130525564072607792) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 1144050654123114616) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 1098979476296204436) (lf 954862082821095476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354476007576) (lf 137997836353544) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162391) (lf 5534689829625983565832) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1117009266021957716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 1144019866924613690) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 972878683709308936) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597573) (lf 125354527219812) (lf 6493992585651732906004) (lf 1597573)) (node (lf 30239724199971) (lf 98959939239980) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 112155958018120) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 1130514568150859812) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112710479126669) (lf 105560230330375) (lf 7305793443383040573466) (lf 112710479126669)) (node (lf 7449468971) (lf 1035947767908483116) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 137455329968348) (lf 1103489673596534846) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117108525703317) (lf 119856968712236) (lf 882806693846089776) (lf 117108525703317)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1130512367248523272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 828744803935240200) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230805) (lf 810733698323677212) (lf 121506572230805) (lf 121506572230805)) (node (lf 1144019320927797406) (lf 1008922871206674490) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208400242012120989734) (lf 1103478675795738646) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375461) (lf 5682263784414951669772) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 98965106622508) (lf 891813891221798932) (lf 1409392645)) (node (lf 12416589991) (lf 100061329932332) (lf 12416589991) (lf 12416589991)) (node (lf 119860459298954) (lf 1144030862041055304) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056437) (lf 1130512369261789222) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 104465953177632) (lf 1187979)) (node (lf 35737416622125) (lf 1144046255204073516) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 136347495776342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 10256777031044682629126) (lf 100065759264822) (lf 999906881764573252) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 954863182198407222) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 1130493675819008012) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260721) (lf 972852292208558088) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 9150395794262824747036) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 126450951569466) (lf 6644359235) (lf 6644359235)) (node (lf 16175128805) (lf 1130493676758532122) (lf 16175128805) (lf 16175128805)) (node (lf 3309935) (lf 7305586270103599759372) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 136348502523948) (lf 7305604289999667413014) (lf 1105927)) (node (lf 828759099600830600) (lf 139646432919596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 123152416637000) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007253) (lf 1103500667370799146) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 119853881704455) (lf 8191237164420267802660) (lf 3288604689)) (node (lf 1466419) (lf 1080962874132086836) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 9372063007504822370404) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 1130534363252768862) (lf 3178765) (lf 3178765))) (node (node (lf 101715094446217) (lf 1035933477612863552) (lf 7453376426261984362564) (lf 101715094446217)) (node (lf 532539) (lf 9371954895824997842998) (lf 532539) (lf 532539)) (node (lf 1843297) (lf 1103500665357533196) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 7969741112153366380552) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 864776895194464284) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 1080969471201968192) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 137999849668640) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 7231871351402665394188) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286727) (lf 136348502523915) (lf 6051207677487115059220) (lf 286727)) (node (lf 15235113123) (lf 1116978477548617756) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735783) (lf 1130496975964553252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221195) (lf 7114014727) (lf 7305793441184017317910) (lf 221195)) (node (lf 3020251173) (lf 136347495497772) (lf 3020251173) (lf 3020251173)) (node (lf 16107798672) (lf 116555346788436) (lf 16107798672) (lf 16107798672)) (node (lf 25233924214) (lf 138001461477438) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 85772108103708) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 65424633159703) (lf 9371900851529957670964) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1130494775062216712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 828743704423596040) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 136349643374678) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 119852807815226) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 1103490770289606676) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391835) (lf 7305793433487435923464) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 139648178380926) (lf 6494001592850987663380) (lf 1204363)) (node (lf 10847144912192639614982) (lf 954862082686615596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1035940071326974024) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 1103512761596231716) (lf 16175194289) (lf 16175194289))) (node (node (lf 918813498284261508) (lf 116553870278663) (lf 855774093314916384) (lf 918813498284261508)) (node (lf 11879702699) (lf 1035951066443415596) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 9372062998708729348180) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 1103500668712976446) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525670533) (lf 136349643374636) (lf 7305793455477668479024) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130522262853320712) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 7969669054559328321544) (lf 3227943) (lf 3227943))) (node (node (lf 120956816408716) (lf 954848888547016732) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738356162593) (lf 119852807929914) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911047) (lf 1103486372377247766) (lf 16040911047) (lf 16040911047)) (node (lf 3506533) (lf 6272559594774731063308) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 3892674571) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 1515687) (lf 105557411708972) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 126450683002952) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1103503965637296166) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 122058139484192) (lf 1302667)) (node (lf 62126769446929) (lf 819754093999734836) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 9371972930014716657754) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 1103503967784779846) (lf 3285391) (lf 3285391))) (node (node (lf 100615985504407) (lf 105563317338170) (lf 999907981276201030) (lf 100615985504407)) (node (lf 16711622837) (lf 1144014369366540342) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 1103478675124649996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162431) (lf 6272631650169745866760) (lf 3162431) (lf 3162431))) (node (node (lf 14966579355) (lf 819740901202378780) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 131948912394298) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 138001058578458) (lf 1974503) (lf 1974503)) (node (lf 3441009) (lf 738667307118886924) (lf 3441009) (lf 3441009)))) (node (node (node (lf 581639) (lf 98959939239947) (lf 972859988789952534) (lf 581639)) (node (lf 58827831877675) (lf 1008911876090232876) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738445) (lf 1117018059967332424) (lf 14832738445) (lf 14832738445)) (node (lf 8121147495) (lf 134702523875376) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1144034161448697946) (lf 7453250308979743342630) (lf 11879456905)) (node (lf 12282405043) (lf 8043645206227906461748) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1117024657037197418) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 630578716770140168) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 10201251912) (lf 7969903274725300846660) (lf 972861642219094152)) (node (lf 532533) (lf 1144014369366818870) (lf 532533) (lf 532533)) (node (lf 193520556769312) (lf 1130534357749841932) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457353) (lf 7305676339897124077576) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 9371810766343270563868) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8412634137495366893632) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 16443179040) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 10201686060) (lf 7969669061156398088212) (lf 286739)) (node (lf 10773132750418740527108) (lf 8412724189696705167388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 1035933474525855808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144046262788341934) (lf 138001058660388) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1269899) (lf 139647037456442) (lf 8781532967083465801750) (lf 1269899)) (node (lf 3288702989) (lf 116554004594732) (lf 3288702989) (lf 3288702989)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 134703731900490) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182836931262867980292) (lf 1080949682677350428) (lf 882806693443436586) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 9371954894725486215220) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350171) (lf 1130500272620437512) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 7969660047360073564168) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 1117015863091724384) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 7114129466) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 1130488178931875862) (lf 15369543845) (lf 15369543845)) (node (lf 3277151) (lf 7453376393276635529224) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 85771235688476) (lf 7969741118750436147220) (lf 1597587)) (node (lf 12282355879) (lf 98963160465452) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 116554004594760) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177905) (lf 1130500274633703462) (lf 16175177905) (lf 16175177905))) (node (node (lf 647185) (lf 136348502523976) (lf 101166210138144) (lf 647185)) (node (lf 11745452199) (lf 1117018059967332396) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 1144034160575987798) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 1103490773510832196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7822122132367603810436) (lf 98966247637044) (lf 7969885249331675054128) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 864791189785149494) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1130534357481406472) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 7969687068957837836296) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1035913683047645212) (lf 2214846491) (lf 2214846491)) (node (lf 12953567416) (lf 139646433148986) (lf 12953567416) (lf 12953567416)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 7231790286609372577804) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 116557561364524) (lf 8781532965983954173972) (lf 11074084997)) (node (lf 1450149) (lf 5771837484) (lf 1450149) (lf 1450149)) (node (lf 182524098150412) (lf 139646433149000) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056403) (lf 1103478677137915946) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 125353654517846) (lf 999906875724562464) (lf 1433759)) (node (lf 11216124835161333678096) (lf 918833285130829876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65427317907527) (lf 1080983764853407834) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 1103500669518282826) (lf 3514795) (lf 3514795))) (node (node (lf 819742003801809030) (lf 10201415738) (lf 1071975470918910040) (lf 819742003801809030)) (node (lf 136902151184537) (lf 1026920777310191670) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862875) (lf 1103486371706159116) (lf 140202833862875) (lf 140202833862875)) (node (lf 3350935) (lf 7969732104954111623176) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459926) (lf 954848888547131420) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 1144046255204073530) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1130512368456482842) (lf 2040037) (lf 2040037)) (node (lf 3391859) (lf 882782497342226444) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 1116991672963498036) (lf 7305658333195195957270) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1080969471201902636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 131948912394312) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1103489672657010736) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 126450951569415) (lf 855785095410728998) (lf 1543675923)) (node (lf 12282388627) (lf 918833285130944564) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1130480481410842632) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 6493884492663606050824) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 10201415752) (lf 8191327255104513048646) (lf 1269787)) (node (lf 434205) (lf 954868679756480570) (lf 434205) (lf 434205)) (node (lf 123709958095064) (lf 137998641659924) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244363) (lf 7231916385199915925512) (lf 3244363) (lf 3244363))) (node (node (lf 6644080675) (lf 981870486714122268) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182341) (lf 9150539929242110165056) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929839) (lf 138001863180320) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408255) (lf 8191147079233580695564) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 116558434197588) (lf 101165002129428) (lf 1106053)) (node (lf 15369412773) (lf 1116978477548781596) (lf 15369412773) (lf 15369412773)) (node (lf 126457193447558) (lf 1144019866924957760) (lf 126457193447558) (lf 126457193447558)) (node (lf 139654017630382) (lf 1130511269615927332) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 42334217805837) (lf 918839882200645639) (lf 738675003700281370) (lf 42334217805837)) (node (lf 4228259887) (lf 1144030862041055276) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1035944469642133588) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 134705074077790) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 105563317338156) (lf 7969849217236121141290) (lf 117108525670547)) (node (lf 135802102669463) (lf 864791188308705334) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 1130507969201946632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 675614713043927048) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 1144040759390879846) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656622) (lf 954875276826345530) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61029808136231) (lf 1130493676490096662) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 8191264170624869285896) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 7231916391796985692180) (lf 872488965)) (node (lf 11879637157) (lf 100059450884140) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1035944469373550664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 1026932874287022156) (lf 101166881308704) (lf 385055)) (node (lf 16040452263) (lf 131948912394284) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1144039658134208598) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555359906676926) (lf 1130522266879852612) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7822230220957885309060) (lf 1080962876816883764) (lf 972881985465417790) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 864791191127326774) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 855758700152094728) (lf 3326251) (lf 3326251))) (node (node (lf 2080595991) (lf 7084360458003596869660) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1144037459110920250) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 1103503964563554326) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162479) (lf 8191020978444014092300) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221601413) (lf 123154631229484) (lf 8781541973183208931348) (lf 13221601413)) (node (lf 12416589961) (lf 126450682773548) (lf 12416589961) (lf 12416589961)) (node (lf 13758980237) (lf 1117012562409111624) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 1130507971483648042) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 136348502523990) (lf 7305658340891777351716) (lf 2214731789)) (node (lf 12953460881) (lf 1008905279020417076) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 9150612004428334268512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 954868684320047168) (lf 7969885257028256448574) (lf 119307280507029)) (node (lf 4228341787) (lf 1144014369366655030) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373598) (lf 1103490769752735756) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260741) (lf 828753600028393480) (lf 3260741) (lf 3260741))) (node (node (lf 53328528777233) (lf 85769020981276) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734143692867) (lf 105558888218688) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 1130534358689366042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 6125057699778824273932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 105557411708935) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 95668988559498) (lf 116553870278700) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 1144050653250650184) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 1130514568956166192) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 1144040757645852683) (lf 972878685722574886) (lf 5570224147)) (node (lf 1098979476296319140) (lf 1026919677798449204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354476007636) (lf 1130485978969063432) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 7453115184498247565320) (lf 3178773) (lf 3178773))) (node (node (lf 50031738707987) (lf 116558433796180) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 1035933474257109050) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806307) (lf 1130496974890811412) (lf 6778806307) (lf 6778806307)) (node (lf 3391821) (lf 8191147077034557440008) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 1116978477548503068) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1035933474257289280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574799) (lf 138002265882656) (lf 69826572574799) (lf 69826572574799)) (node (lf 10201653259) (lf 1071957875780075532) (lf 10201653259) (lf 10201653259)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 7969885229540465754124) (lf 286725)) (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 8855419045659984740416) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324271) (lf 138004682096672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 684626317392527492) (lf 119856096297018) (lf 972878684648833046) (lf 684626317392527492)) (node (lf 26941055131685) (lf 126450682888236) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079569) (lf 981901273039814740) (lf 16175079569) (lf 16175079569)) (node (lf 16577781943) (lf 1103512762401538096) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 85772107874332) (lf 8191237165519779430438) (lf 10403111059)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554264) (lf 1103472077786349576) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211543) (lf 666607513789169672) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 1144030863786229844) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 112155286896698) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542276) (lf 1103486372243030036) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359063) (lf 999900281473581064) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 126454038847590) (lf 828752501322055700) (lf 1204359)) (node (lf 56628540203047) (lf 864790088797028396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061188665412) (lf 981896874993221704) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 24696987696) (lf 1103500666968145956) (lf 24696987696) (lf 24696987696))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 7969885237237047148570) (lf 112710479093893)) (node (lf 4228243495) (lf 119853881704492) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1144030862041235540) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 1130511271360757822) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190661) (lf 123155503644716) (lf 891813893100847152) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1026920777309962294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1103492968507588616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 7231799291609604079624) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 85765799641116) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 116555346772026) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 1130500273559961622) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 666609712812425228) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 98959536521227) (lf 972878684514615316) (lf 2483134469)) (node (lf 11879637129) (lf 981884780365135916) (lf 11879637129) (lf 11879637129)) (node (lf 981896882577490058) (lf 119852807929928) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 1026937272333533268) (lf 107764488110112) (lf 1187975)) (node (lf 35737416605713) (lf 1144050653250650156) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 1144050653250650198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 1130514570432561222) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965446) (lf 1026920780799967286) (lf 1071964475802632260) (lf 10256777044239291965446)) (node (lf 106115288703129) (lf 100061330079798) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364451415) (lf 1103473177566429196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 999873890375434248) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 819740898920677404) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1080990361923141690) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 1130494776270176282) (lf 16711999717) (lf 16711999717)) (node (lf 3342703) (lf 7969669056758351577100) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 136348770959404) (lf 101165136347158) (lf 73735)) (node (lf 1400875) (lf 105557948629036) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 1117015860944044104) (lf 14832738501) (lf 14832738501)) (node (lf 2007221) (lf 1103503965905731626) (lf 2007221) (lf 2007221))) (node (node (lf 9731940489) (lf 119856096428122) (lf 8191246171619522560036) (lf 9731940489)) (node (lf 3691421747) (lf 1116991671687921716) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1117019159479009382) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 5460866824533992112136) (lf 3195149) (lf 3195149))) (node (node (lf 119307280490633) (lf 105563317682240) (lf 7969885260326791331908) (lf 119307280490633)) (node (lf 483381) (lf 9371972910223507357750) (lf 483381) (lf 483381)) (node (lf 53332690018337) (lf 1103503963892465676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 8191102041038283653128) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 7822284264148849655836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1116998268757803072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177933) (lf 138000118136864) (lf 16175177933) (lf 16175177933)) (node (lf 3473785) (lf 7305658327697637818380) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 85772107743239) (lf 6124994653782087483412) (lf 155659)) (node (lf 8338730055520019054755) (lf 1144000075715493916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 1103478676735262756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 352267) (lf 7114014731) (lf 7453367393773962166294) (lf 352267)) (node (lf 24741897609229) (lf 139646433034284) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107962512) (lf 1080980466318360660) (lf 16107962512) (lf 16107962512)) (node (lf 206716307161176) (lf 134703329247300) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 85772108218396) (lf 7305703380186586021930) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1008905279020646452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 1103475376321282056) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 7231790284410349322248) (lf 3326231) (lf 3326231))) (node (node (lf 981871590655615114) (lf 139648178307158) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 123151745351738) (lf 106115691372703) (lf 106115691372703)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 7453367386077380771848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 85770967023644) (lf 828753600833699860) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1008905279020367916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50032947060803) (lf 112157300195400) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194289) (lf 1130534359360454692) (lf 16175194289) (lf 16175194289))) (node (node (lf 918820095555379338) (lf 9060401224) (lf 882795691481792544) (lf 918820095555379338)) (node (lf 11879702695) (lf 1117015860944044076) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 1026940568519524438) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563509310) (lf 1130522266477199422) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136348821) (lf 139648178307116) (lf 7969876242132420296752) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1144014369366425654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1103503963624030216) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 8191029983444245594120) (lf 3260711) (lf 3260711))) (node (node (lf 990878240020267148) (lf 85767678689308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389105) (lf 125351037157434) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 1130507970141470742) (lf 16040911015) (lf 16040911015)) (node (lf 3359079) (lf 6493920523659648335884) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 9328607276) (lf 7453367392674450538516) (lf 4630814725)) (node (lf 1368201) (lf 4832313388) (lf 1368201) (lf 1368201)) (node (lf 182524098199620) (lf 7114244168) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 119855827861590) (lf 130854232637472) (lf 1433739)) (node (lf 11215908654132681342992) (lf 9371765743541136310324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 1035947768177016922) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 1130525565549002822) (lf 3293443) (lf 3293443))) (node (node (lf 6715326495144419672198) (lf 10201137210) (lf 1071965575314260038) (lf 6715326495144419672198)) (node (lf 136901614280857) (lf 8265096208204882935862) (lf 136901614280857) (lf 136901614280857)) (node (lf 105785658228184424664121374) (lf 1130500272888872972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 6493992579054663139336) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 136347495776314) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 1130507970409906202) (lf 2040039) (lf 2040039)) (node (lf 3457393) (lf 747674506507845644) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122439) (lf 98965375107124) (lf 7969732112650693017622) (lf 1122439)) (node (lf 32438747488291) (lf 1026926274868150316) (lf 32438747488291) (lf 32438747488291)) (node (lf 15906480269) (lf 1144039658134208584) (lf 15906480269) (lf 15906480269)) (node (lf 8121147479) (lf 138001058758704) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187977) (lf 1026943869403299936) (lf 828759099599880230) (lf 1187977)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 1144050653250650218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 6051162634893771505672) (lf 3326221) (lf 3326221))) (node (node (lf 972878684850667668) (lf 123155503644744) (lf 8191327254005001420868) (lf 972878684850667668)) (node (lf 532525) (lf 9150666024534118629430) (lf 532525) (lf 532525)) (node (lf 15101321437) (lf 1103464382010146836) (lf 15101321437) (lf 15101321437)) (node (lf 3490121) (lf 7453250292487068925960) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 918820090991411228) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8855355995265201438784) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 16845832224) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 7969759128750899150860) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 100065759780918) (lf 828747003763834900) (lf 548883)) (node (lf 12148056227) (lf 9150611967044938924060) (lf 12148056227) (lf 12148056227)) (node (lf 13356253318) (lf 8855473088855513284672) (lf 13356253318) (lf 13356253318)) (node (lf 131957436235950) (lf 1103486373316771876) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1400971) (lf 139647305891898) (lf 7969885235038023893014) (lf 1400971)) (node (lf 1433647) (lf 1008922871206674476) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 138002266783818) (lf 2089211) (lf 2089211))) (node (node (lf 10182981046450943836164) (lf 1144000077460652060) (lf 891813892698193962) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 9150620987438333214772) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 134702523547656) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 8191020976244990836744) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 1035953268822163556) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 131948912115770) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 134700240994326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 7969885227341442498568) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 8781397857995132813332) (lf 1597603)) (node (lf 15503646887) (lf 1080962874132037676) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 981901273039798344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974449) (lf 134702523793446) (lf 1974449) (lf 1974449))) (node (node (lf 253963) (lf 139647037456456) (lf 882796790993436704) (lf 253963)) (node (lf 12819226795) (lf 126450951569452) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1026943867054456918) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555360443678942) (lf 1130512371275055172) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7822230220957885309074) (lf 98966247751732) (lf 8191327243009885143088) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 8043645207327418089526) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 747672307484590088) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 85769020866588) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 1035947767908483130) (lf 12953567408) (lf 12953567408)) (node (lf 131407143526567) (lf 1130512368188047382) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391851) (lf 7305577262904345001996) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 9060401196) (lf 7453376399873705295892) (lf 13221568645)) (node (lf 12416491657) (lf 119852807700524) (lf 12416491657) (lf 12416491657)) (node (lf 13758980293) (lf 1008926169741606984) (lf 13758980293) (lf 13758980293)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 783713206245867654) (lf 126450683002891) (lf 909835981346619424) (lf 783713206245867654)) (node (lf 12953460911) (lf 954862082686664756) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 1144034160576118874) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 1103503968053215306) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 136349643374650) (lf 7305793463174249873470) (lf 819742003734659206)) (node (lf 16711622809) (lf 1035927976699150390) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 1130507969470382092) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178821) (lf 8781388844198808289288) (lf 3178821) (lf 3178821))) (node (node (lf 35736342749213) (lf 85767678803996) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1144050653250650170) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 1130514567479771162) (lf 2040049) (lf 2040049)) (node (lf 3424627) (lf 891789696731185164) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 7969741119849947774998) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1116998268757737516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 136347495776328) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 1130511270421233712) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 126450951569419) (lf 882806693175001126) (lf 1812111379)) (node (lf 819754100241744018) (lf 954862082686779444) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930389) (lf 1103463281693196296) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 828739306377019400) (lf 3260687) (lf 3260687))) (node (node (lf 32437673631771) (lf 131951596798024) (lf 8781623065464292442182) (lf 32437673631771)) (node (lf 368669) (lf 105558888153146) (lf 368669) (lf 368669)) (node (lf 1859683) (lf 1130493676355878932) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 7305703361494888349704) (lf 3260747) (lf 3260747))) (node (node (lf 2886000675) (lf 1026906483658915868) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 9371900858127027437632) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826572574823) (lf 134703462531104) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441023) (lf 855785093665898508) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 10201653334) (lf 891794094777696276) (lf 1138821)) (node (lf 125906229436549) (lf 9150666010240467468316) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 9372026958916594040896) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 1103490771363348516) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 918839882200645643) (lf 101165404782618) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 119852807929900) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 138003608961118) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283283) (lf 10201137196) (lf 8781505956480817807402) (lf 117110136283283)) (node (lf 105015642841255) (lf 100060390441014) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 1103489669972656136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211553) (lf 6051207670890045292552) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 136349643374698) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656606) (lf 112157300195386) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 65427854647335) (lf 1103473178237517846) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473761) (lf 8191327221019652587528) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 1026906486007955484) (lf 7305703368091958116372) (lf 1409359877)) (node (lf 12416508069) (lf 864791188308672556) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 116555346772040) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 1117004867103031372) (lf 882802288551657504) (lf 647199)) (node (lf 16040583343) (lf 136347495776300) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406084) (lf 126450951569494) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1103503967650562116) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1144013271600185396) (lf 1071961177267748926) (lf 1237015)) (node (lf 136902151184567) (lf 8855301946572114755638) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 134699569905676) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 882780298318970888) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 810733699665920028) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 125351439925306) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 1130525562327777302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211631) (lf 8781316788803793485836) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074183301) (lf 126450682658827) (lf 8191264177221939052564) (lf 11074183301)) (node (lf 1515697) (lf 7114014764) (lf 1515697) (lf 1515697)) (node (lf 130305886871749) (lf 1144034160575987784) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 1130511270018580522) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 136348770959446) (lf 7305676355290286866468) (lf 3288473613)) (node (lf 16174817457) (lf 1026919677798334516) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038389123694614) (lf 9371972933313251541088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260681) (lf 1103503968992739416) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462601) (lf 105563317518400) (lf 7969903271426765963326) (lf 101715094462601)) (node (lf 3959775259) (lf 9371927874227233570870) (lf 3959775259) (lf 3959775259)) (node (lf 1144037465621479582) (lf 1130512367516958732) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342661) (lf 7231871349203642138632) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293661) (lf 1080949679992553500) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1008911876090298432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 134701180551200) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375481) (lf 7305649320498383061004) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188989884648439812) (lf 9060286522) (lf 7969786155846221561878) (lf 1188989884648439812)) (node (lf 95668988559498) (lf 5771952172) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449862223) (lf 954875278302806092) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 1103500667773452336) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 131948912394247) (lf 999900283486847014) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1116991671688036404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866671256) (lf 1103466580228128776) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195157) (lf 7969624018563054534664) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 1008922874964869204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 105560230330426) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 1103478675661520916) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 855785093397463048) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 1144000075715379228) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839556) (lf 1080969471202082880) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574767) (lf 134704670638112) (lf 69826572574767) (lf 69826572574767)) (node (lf 85771235328007) (lf 7305793435686459179020) (lf 85771235328007) (lf 85771235328007)))))) (node (node (node (node (node (lf 548869) (lf 125353386082315) (lf 8191327223218675843084) (lf 548869)) (node (lf 15235080355) (lf 981870486714236956) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 9371927879724791709760) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 1103473179177041956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1138699) (lf 123154631229498) (lf 999900282413105174) (lf 1138699)) (node (lf 3288703019) (lf 7114129452) (lf 3288703019) (lf 3288703019)) (node (lf 16107962572) (lf 1008922871206690900) (lf 16107962572) (lf 16107962572)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 85772107989020) (lf 8781532975879558823974) (lf 12013723795)) (node (lf 30239992635415) (lf 8855392017465150701620) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1130493675550572552) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 6124985639985762959368) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 123155503644758) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608856825886) (lf 116553870278714) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 195719848542244) (lf 1130507970007253012) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424599) (lf 1071957875511640072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335431) (lf 131951596986480) (lf 7305649324896429572116) (lf 1335431)) (node (lf 10846928735012479320070) (lf 98960878764076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477229061188665352) (lf 1008918473160097864) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175194349) (lf 1103503965503078436) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 1144019866924613643) (lf 747687700647411744) (lf 702640716170477700)) (node (lf 7449468967) (lf 1117012562409111596) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 9150666041026793046100) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 1130512370872401982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136316053) (lf 125354526933036) (lf 972878686393663536) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 1035927976698921014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130514566271811592) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 7305586267904576503816) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 864776894657429532) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592305) (lf 1117009263874179130) (lf 4362592305) (lf 4362592305)) (node (lf 15504007367) (lf 134702523662358) (lf 15504007367) (lf 15504007367)) (node (lf 3424613) (lf 6051198665889813790732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 98965375057964) (lf 999900282278887444) (lf 4630618117)) (node (lf 1450151) (lf 100062672109612) (lf 1450151) (lf 1450151)) (node (lf 119860392116362) (lf 123151745466440) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007251) (lf 1103500667102363686) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 1080980466318344199) (lf 108863999754272) (lf 1302673)) (node (lf 62126769446957) (lf 819754092120686644) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 8412724223781565628506) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 1103500669249847366) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 1116992773347541046) (lf 909835988728627270) (lf 84023517546408279781031942)) (node (lf 136902151184565) (lf 1008906378532159542) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451407) (lf 1130494775330652172) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 1071931485487104008) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 8043600157037493141532) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1117019159478976570) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 1130496975293464602) (lf 1892581) (lf 1892581)) (node (lf 3375473) (lf 828747003226963980) (lf 3375473) (lf 3375473)))) (node (node (node (lf 188423) (lf 139646432804871) (lf 882787994900365334) (lf 188423)) (node (lf 32438747504683) (lf 954868679756480556) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480325) (lf 1144037459110920264) (lf 15906480325) (lf 15906480325)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 8191327236412815376420) (lf 11879456909)) (node (lf 3959857203) (lf 1144013269854797876) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348809) (lf 9150666050922397696102) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 5534653800828964536328) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007061) (lf 1144019868669952064) (lf 8191246189211708604484) (lf 119309428007061)) (node (lf 483373) (lf 9371981917422762115126) (lf 483373) (lf 483373)) (node (lf 193520556818520) (lf 1130525561656688652) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 8781397851398063046664) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 8043645193033766928412) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926681079912863791333380) (lf 1144019866924679232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 134701985955872) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 7453232280287582666764) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 85772108619804) (lf 6493929535256949604372) (lf 286731)) (node (lf 1351717) (lf 8486484144393913319452) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 1130500274499485732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 9329000506) (lf 7969876227838769135638) (lf 614411)) (node (lf 3288703013) (lf 112157300195372) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 1117009263874195540) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 134703463465030) (lf 25233924184) (lf 25233924184))) (node (node (lf 1220629) (lf 1026906487148806172) (lf 7969786166841337839658) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1116991671688151092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 1130496974085505032) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 7305577260705321746440) (lf 3162395) (lf 3162395))) (node (node (lf 981870491076804746) (lf 1026940572009267290) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117047) (lf 125351037042746) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906676933) (lf 1130525562193559572) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 7969876220142187741192) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 85771235459100) (lf 7231871355800711905300) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1026919677798285356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 1080976068271767624) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974509) (lf 1130496976098770982) (lf 1974509) (lf 1974509))) (node (node (lf 253969) (lf 123154362794056) (lf 891802890870751264) (lf 253969)) (node (lf 12819243183) (lf 1144037459110920236) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 119853881704534) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388927) (lf 1130525565012131902) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117110136283269) (lf 98966247522356) (lf 8191237171017337569328) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 864791188845625398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130525561388253192) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 693629111553441800) (lf 3309863) (lf 3309863))) (node (node (lf 120956816359564) (lf 981870486713892892) (lf 120956816359564) (lf 120956816359564)) (node (lf 106115624272048) (lf 7114244154) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781959) (lf 1103489670912180246) (lf 16577781959) (lf 16577781959)) (node (lf 3408231) (lf 828743704692031500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 9060286508) (lf 7969876226739257507860) (lf 9463472261)) (node (lf 12416589989) (lf 112155286781996) (lf 12416589989) (lf 12416589989)) (node (lf 182524098199564) (lf 131948912230472) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023603) (lf 1103512761730449446) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 119856096297046) (lf 891820483057057824) (lf 1302663)) (node (lf 11216124826914795126800) (lf 864790088797077556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470487) (lf 8855473103149164445786) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 1103512763877933126) (lf 3318163) (lf 3318163))) (node (node (lf 711652314142883974) (lf 116558433779770) (lf 972888582535184458) (lf 711652314142883974)) (node (lf 12953526425) (lf 9150539923744552026166) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 134702523580428) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 7231862342004387381256) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 864776894657544220) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 139646433312826) (lf 14161600707) (lf 14161600707)) (node (lf 16712081637) (lf 1130511268944838682) (lf 16712081637) (lf 16712081637)) (node (lf 3482023) (lf 792710503452639244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 1008905281637974068) (lf 828753600967917590) (lf 1237127)) (node (lf 58827831894059) (lf 1035933474257109036) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 126450951569480) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 1103486374122078256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 1035951068658057312) (lf 7231916401692590342182) (lf 1450129)) (node (lf 12148170899) (lf 864790091615698996) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 9372063014101892137072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 6124949611188743929864) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667656) (lf 125354526933064) (lf 8781623064364780814404) (lf 972878684850667656)) (node (lf 532509) (lf 9372062982216054931510) (lf 532509) (lf 532509)) (node (lf 15101321433) (lf 1130485979774369812) (lf 15101321433) (lf 15101321433)) (node (lf 3162443) (lf 8191120055436793167880) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 954848888547246108) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 954868679890862144) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 138001460477984) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359103) (lf 7231916387398939181068) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 10201686074) (lf 7305604288900155785236) (lf 548899)) (node (lf 125906229436579) (lf 1035913683316555804) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457193447558) (lf 9371981922920320254016) (lf 126457193447558) (lf 126457193447558)) (node (lf 139654084812974) (lf 1130507971080994852) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1663115) (lf 105557948628999) (lf 8191246163922941165590) (lf 1663115)) (node (lf 3288719403) (lf 1026937269984591916) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 9371954912317672259668) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 134704671424600) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190675) (lf 98966247473196) (lf 7231979454286396899370) (lf 99516071190675)) (node (lf 105015777091735) (lf 9371981916323250487348) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 138001058430984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 8781316786604770230280) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 1080989265095950436) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 136347495497786) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 137998775877654) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 8191246156226359771144) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7231889370199221420052) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1116991671687872556) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1008922871206674504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 138001058676774) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 954875280248963148) (lf 891803990382395424) (lf 385031)) (node (lf 16040452267) (lf 1080990361923141676) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1117015860944044118) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443678910) (lf 1103492972534120516) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7822230218758660702340) (lf 1008905282778824756) (lf 8781623053369664536624) (lf 7822230218758660702340)) (node (lf 136901614297269) (lf 8412580088802280210486) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832803997) (lf 1130484879725854732) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 792708304429383688) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1080949679992438812) (lf 4228128799) (lf 4228128799)) (node (lf 12953518256) (lf 119853881704506) (lf 12953518256) (lf 12953518256)) (node (lf 127008828350631) (lf 1130514567211335702) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441003) (lf 7453151215494289850380) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 119852807585799) (lf 7969885233938512265236) (lf 10000375941)) (node (lf 1515685) (lf 123151745237036) (lf 1515685) (lf 1515685)) (node (lf 14832738507) (lf 1035947767908483144) (lf 14832738507) (lf 14832738507)) (node (lf 1859795) (lf 134702523826218) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 9329000534) (lf 972886377069330464) (lf 1187857)) (node (lf 16174686383) (lf 98961818337332) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 9372026973210245202010) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 139648178307130) (lf 7969876249829001691198) (lf 84122774184073)) (node (lf 9150449853405433594008) (lf 1080963973643943990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140202833862815) (lf 1103489670241091596) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195205) (lf 6272640657369000624136) (lf 3195205) (lf 3195205))) (node (node (lf 53328528793629) (lf 981870486714007580) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 918839882200711232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549855972) (lf 1130522264061280282) (lf 136355549855972) (lf 136355549855972)) (node (lf 3473779) (lf 909804095509102604) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1188959098322862084) (lf 100064886849590) (lf 7453250300183650320406) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 1144019866924613676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 139646433312840) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1103490772168654896) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 891813892429758502) (lf 1812127763)) (node (lf 1482805) (lf 98961818452020) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1130484879457419272) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293455) (lf 7231754255613330292744) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 136349643374664) (lf 8191327257303536304202) (lf 50031738724379)) (node (lf 1564735) (lf 981890277923356730) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1103473178103300116) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 7453277314084833198088) (lf 3293515) (lf 3293515))) (node (node (lf 3422871587) (lf 85769021095964) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 1008911876090413120) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856897103) (lf 138001997414432) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473791) (lf 882806691430170636) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 119856969080922) (lf 999880487445200916) (lf 1204357)) (node (lf 1026919682161262724) (lf 9372062967922403770396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 24696987758) (lf 1130512369127571492) (lf 24696987758) (lf 24696987758))) (node (node (lf 81000833945388945089052676) (lf 954868679756480519) (lf 891797393312579610) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 136347495612460) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 134706147819630) (lf 2007261) (lf 2007261))) (node (node (lf 86321931657349) (lf 116558433779756) (lf 7305793452179133595690) (lf 86321931657349)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 1130511267736879112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 6124994647185017716744) (lf 3244321) (lf 3244321))) (node (node (lf 2214830093) (lf 1117024659184746608) (lf 2214830093) (lf 2214830093)) (node (lf 1144019871287591070) (lf 1080976068271767610) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13208400242012121219142) (lf 1130494776001740822) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 8781623031379431981064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 7453277320681902964756) (lf 2483101701)) (node (lf 11208532105) (lf 100060390408236) (lf 11208532105) (lf 11208532105)) (node (lf 981896882577490058) (lf 1080980466318344264) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1666396739890462770) (lf 1130511269750145062) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 116557292945492) (lf 891809487940616224) (lf 647215)) (node (lf 8781505959783715651750) (lf 139646433312812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406036) (lf 1080990361923141718) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 1130525565414785092) (lf 3187075) (lf 3187075))) (node (node (lf 47832446984211) (lf 100065759150134) (lf 891820490707484740) (lf 47832446984211)) (node (lf 12416639129) (lf 9150449851752004452406) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 137998104789004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 891787497707929608) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 7822230220953321111580) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1117018059967332410) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1130534358420930582) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244399) (lf 828744804203675660) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 126453166161964) (lf 8191327227616722354196) (lf 13221666949)) (node (lf 1450121) (lf 131948912001068) (lf 1450121) (lf 1450121)) (node (lf 112713566560397) (lf 1026943867054456904) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 1130512369530224682) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 1035947770123173978) (lf 7969759141945038684196) (lf 2214731785)) (node (lf 132504104607889) (lf 1035926877187293236) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 9372063005305799114848) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 1103512765085892696) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 981890282084319296) (lf 8191327250706466537534) (lf 119307280507017)) (node (lf 34638576050203) (lf 8412724203990356328502) (lf 34638576050203) (lf 34638576050203)) (node (lf 139653010940062) (lf 1103492968776024076) (lf 139653010940062) (lf 139653010940062)) (node (lf 3162439) (lf 7305658325498614562824) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293649) (lf 1116978477548388380) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 1026926274868215872) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 137999715434528) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408249) (lf 7969732107153134878732) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188989885118226438) (lf 9328721978) (lf 855785094336987158) (lf 1188989885118226438)) (node (lf 11678343306) (lf 119852807815212) (lf 11678343306) (lf 11678343306)) (node (lf 16175079629) (lf 9150539935839179931724) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 1130522265537675312) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 136348770959466) (lf 1071957877524906022) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1144013269854912564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454554264) (lf 1130488177992351752) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227925) (lf 8190984947447971807240) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 1035944472729141332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 1080969471201902650) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 882806691161735176) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 918820091662532636) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1116998268757917760) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 134705073340448) (lf 69826438324327) (lf 69826438324327)) (node (lf 112159246352395) (lf 7969876222341210996748) (lf 112159246352395) (lf 112159246352395)))))))
set_option maxRecDepth 524288 in
private def p36859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c14280e308fa480a928c5970825493e34a83ad062a0e6a926c29900d21a5406092030de60e94363839b0e560c14113524ba4120e94182839aa4930e8c1cf8315076d219e4338726a48f06ec0a052458fd21c9a921c3a324320e7a920c7eb0e2148fe0fe8282a47b1fa43af523b8e221fac37841e583ca3a8291cc71b03c548be07b8067245d48de0719232a46b1c9c3f4871aa467078406086cb0e3548b634b818d812606328fed1fd032e02446b5521d87460abc1db51f58caa192c0378071065647d20f2d2131cd21a5470281e51d0e0eb41cd8305062e0c546df8e5100ce07d414f824f04b6089c7168d330e4e00fc06f920d8d7e1b5c03b41e5a42639a40f282851c5a0a246b5805901220a5c90e86971c0a483412a8d33245a064c05380c723e606341828317062a376c6df8e5101ee483e0fa920ea45b0194071920d052e023491681d1039a07247718dbf1bb647e4918c0f7018248be37786f10de61afc36186c70e361c4438381e302fe14f40a1522d852e023434a83a3073e0c541d28e5103ea4892913c1c923d548760f292131cd2023434a80c9019a0a5415c82af1ca23a1c0fa8285051238b46b58059014e064c90e839b074a381491282551a654896071920d00d2078438d871f0d7e1b1c37787270db60304114807f00ee165c20380411da2466c761521da42639a40f282af1d0e0a1471682b91ca207d414a8305062e36fc12a8d331c0a01a411387270d7e1b5c070920d241e000c03b520f80d205048f3c22715431c243e0872c935f050403b89238e06219e3f486d690af1c74137c7eb0df9079634a81e510ae09bc1cd91e70d2a1a5c0f2885704de0e7c15c839b0caa192c195833f1245215e34b8859241e031c0e881cd03923b8c6df8ddb01ee26bc76d91b310cd09be1d292131cd21a5c0f28a55154a09bc42c8857241e02349129226953b112421a492d848e0eda433ced109aa2a720f2d20f242639a4046869503ca219c4348a63157e09bc550892d074a4874912c0c9244924b634a839b23ce484c73481e515421a541cf82b907361954325832b067e24b2915c7f10fa12a8634b869503a207340e48ee31b7e376c2858edb23662a84768521da42639a40f2921d075a3a8290ec3a5242639a434a8a63157e09bc433920f011a3a1c90e81d11dc638148fc80e32405487634a83a324330ce41db4aa189aa2a82909c0952421079690983a5243a4864907808d24560324066829505720abc7288e8700d20792915c06f0d2a0e8c18b83b705b60354702869b0122024c6b581ab1bb6065c417522988b6110a909d213243b486434b8695243a481a913c6952451488e04b8446a43b36fc0339219241e1a5c34a8545243a023c2858ddb0126064490880f11cd2488c1d2922724530e8c19c8ea0a44f024c90780c9052a48961578e8703cb0794702522380ce1a541cd839f060a0a5415c81471ca2488638581f5044e487e367872ea43b151490c86971db6025c9088e6914a60d746ed921b832200cc22352198d361a5c06380cb03a207247718ddb1c0a151428591fd1db6110c4d6845b0355485e3f987b58fda1ed290ac72f01821b3c37b52138d2a479c1cd52058d2e4812908c2b504fd483e702920d83621a5c0d981b51bb636fc905c093240948260fa8226a40f15847715205820a0642901c2cd2403030439e86cb8fd21bba0f2c6970d2a038c166873d0e861afc36586ef0e4203048fc8ee30aba158c0f2819323fa06346ed51ff84a60eda4d7cddb1c0a47f48fc808b0d361a5c28589af02fe06ac0d4871500ae02ac36584490eea10d41de84691d8547f60c98195032e36446b591fb80ae029a8fcc69708f211d48fbced123663b6a8fac695019e03441d151f38d2a031c8f8c0c907451f363fb86210da31b443e651c1a3821aaa8f7c3b7073d47b607280848dab19a436a86aaa3d71a5c8f4c0930321461e3349186a3cf0c5c750439d8cd21a2a1cdc39d01a60e6a8f2c69523c70af430d51e18c161ada103c4f3237d081610282070cb9477e1b489b08da712a43c1868d0da61f9a8eed1d10dab1b543f751db8cd21ab28ebc66523ad1b5636a87dd0d19476633b840909b1475e17582fc94db29b41b18a58867b19fc32f833d0d254756334868ca3a707fc01b51d18cea1ab23a3c7f10e8d473e29586a2a39b197c1a886928fab1f5431f51cb8d2a19ec35b51c98efa1e263f887888f0b1fc43c242d985be0b6406a51c78a72028c0d5427b856a09ea8e2c2b304f9470e35491c18c3e1fbc3f887c6a37f1a248dec56723771f843f1879aa373124425351b7803e00cc1fb51b5879a10fa8d9c097079a111a8d8c66506860bea8d7c7270fd21cf28d6c0c70ab51d2e3f4874aa3571a5435151a98f821c222d3c5a70b5e19720ffc1ff040219728d3c0730829469632f867b0d25468e34a8bcea34319ec34085d6887f025c21f519f8ada1a8a8cecd270a1634ba8cbc097078e465a8cdc073078a105a8ccc06d01da02128cbc455087d465610e8217006d464e3298647232314e4351518f856e09fa8c6c20304f5462e345858723131f7c3d2c7ed0f4914462178510a30f1a2c35587dd230b1fc43f75183821a062a8c0c66f0d1945fe24c849b006d45f62f885f3018145ee1638624a2f314f424a850c97ef2fdc27484eb17b92fde5ed84f317ed) (ReplayFast.packedGroup 6 0x283c363872b24a63714704850b04ae0edc6014a0f8de603040df81b91b8123ce0468d671c523934048805900d203a40559253089211a43948ebf0d860ef49304175a462496c14e817508ee176c30387bf0d8e1cac4798e4d11fb01a492948f38d2e23f42e588f3141e333247ec69711fa334c507d25303af142c6e24175811a1a5c8d9829d1c8a01a4929872b0d8e1bcc34b91b324b6375414e92311dae11f40df81d7018102e655b8175050e02e2138c5ef19a102e605c8175011a002c32586510b82073492d8ab703ca1a5c34a8aa314b62ad455c82710bb6180c9148e451baa05e44d9d24d03af038c6fd40b982ea023400592970c9619442e081cd24b6079455b829d0d361a5c0d58a0f142e0a2406e8aa314b62ad44d9827102ee02e46e28dc11556075c9264a17811a351c69d8d3f24a6038c0d9921481731a5c5618aa314b62ad405c89b30bb611fc0bb84431ba9283e34b869508fa11ec9558d5d1d9a025c22182890aba11fc05cc695156a2ae42f780b882eb002c94b864b0ca217040e6925b03ca2adc14e869702ea484c7178e5f1a1e11ec07092111a9200ec956841f1cba465c7308d491b8e492434d8697035637940cb92b7142e10bc50752b78366065c060809f256b1bbc3f486e2a42305d49098d0f1cbe0244908841f1cba03a4234805b015505d60e6869502ea0ad41cf83a3062e0eda0bac00b252e192c32885c1039a496c0f28ab7053a49247178dc71cbe11ec07692af02ea096470581ed04521c9c35f873d14323524959c0dd05220b3a50cc091009e029a0bac29d0d2e1a5412c8e0b03da08a439586c70de64ac40ba8a170bde28620bac17502ee03041648aa2a5631a545e485ef17854abe037869b255e02140ab81a8a55f1a6c027805103594ab601d86cf00f608a436b80170d7e1d7c20652ab88ee11ec76246cf8e4e1cbc35f86cf0dae1d9c93352118016484494b81e5156e0a747178e5f1a1e11ec07092291cc20efc206875f0ece1afc36786d70e5e01ec0028228a553073403780d4a54f1b1c952c6f3018148460489210a547030437786f30d7e1b1c36b876324cf499c03d52a181821034379929f8fb61d8a94ec2b51cb14a6e39787950ecd4a5e034806b1c854a56114928d83d60a0a929c1f5045148a6048869724512ade55b92531a264a0e06f8de8a4a7098473652438d2a1954325832b076e0e6a902c3bf09aa104a55bc1e52516002c71982a7156e06c40e681c91b92022c9294ab7956e02440058e3303ca4a549218e55252e0344941920525194a0e0fa928b054e01a434b925b1b924a6c11485970b3639e48d992831cf603042ed86f10d861dc49188e830a1610ec1dc8416a537496c6e4928b054e01a439586c70de603040df9299a4623a0a94bcab701221a541cf83a3067247d492a80d4a4871a5415a9242a52b022c0468dc91caa4a468f582b5251f00c4141528da5160a9c929ce6d04ae098492952058122481255bc1e52516002c71982a700d21a546a692130112395455b928d25224a3c06083a3019a48166f481b3036a37249028da4a5271584741529183ea022415380690d2e1bc437986c30d8e1cd439582290b3639e48d98e7b0bb609d41468e0f04ae39b2946d28d1a992ade0058e33242639540fa8d4d03ca4a2c1538069060a089c39586c70de62adc947c08903624a3a55bce33242639540fa82a700d20c14113872b0d8e1bcc6a6808925162adc947c0c1251b036c6f4528b8d2e11dc23d92899cf646cc73c528781aa00ac0a74ab7956e4a0e92d8dc9036637a292dc093240948c634b86950ac12ade6d281b51bd1002e34a82b9001606c492140b98d2a2adc05c8aba80170794941923100152b0e34a886910c217fc42f40b98bfe2b0a005c2b90d2a002c1db839b073e0c1419081d1039239b40468da9049a496a005c2a3011a484c15c8695047a0c54124839b07460e940e881cd0172494c0058d3f1a72350c92f8cf2a4a737a47078d1324be3692005c08d0512037400540b98d2e02e423b847d08f6494c942d1b31d994a0e9099258a5031c1c0a0527f9ba646cc6ea527d80ee000c0a042d185a2030293dc5db1d2949e604e82cd24ef1b9493ac7eb0e7d49ce04b80d4a4e349b40605269a4d20302937c7db0e0d305634a8c1d183217fc60a526d8e0e49ae3ed86f2a4b7345c033829d01c2372c92d80f724d31bd48d48140a463090491842d18dee0b443a2c6cf0e89499e003840c80170a7434b82cd24061cf4005806700d61afc6d08db50e6646cc13a85db1b6d4926045808d1b8d48c615c869524624922932cdc703763682931ce13050a3962930c771086d495e3f48702a4630ae4048918d03ca031c0d881d1039a072492c808d0546495c7078d9b1b86377c71480e308fa48c46bac0910326065405380571ae9495e0f282b90122463492c82a3011a07340e881b124ae37a46d28e8308fa497c9308d12a463019c9185261849239b292fc067007e037c92ec0770d97030436586d6a4af079415c8091231a49640f781c9039a07440d882850496495a92dcda91d3a019c23e80c0a4af024434b8da900ce495c9148e94a4b3092c72c47158f821c5292bc2a3011a1a5c23b85db154a09d439a86c30de203040718dc10a16380292ac695018e47ba70dce1b1a0e107c70f52538546023473d8e231bf6)) (q (ReplayFast.packedGroup 6 0xec04f524d83ea166c117524380d24824116859b1cbd35663ed872a9a3f0a441448e0a98271c7c55bc7db0db52a960ca81e091eb01a466a4087810e022c0468dc51c5e072494846c39c8a46cc72146bf80ce03049368146859703c407b86c283af1a5c34a84d50ac2393205cc2cb00162a9472281e5156e02e492186bf1c5e023434b91b31c8611ec6cf829d03ae378a165c0b90016490c12b82ca8d7f025c34b92ba8c030e7c19c83a2859701a41658aa503ca2adc14e869704c218048d98e231a4e07b4070803f11ea304c16785ed0d7d304e03487410d8f1b1c36d807691eb0a1494b460184c22a940f28ab7053a18047118e1f182611ec2cd8d071c3e01a434b9229232e350c70d92ac8c03079455b8aa500d20a7400581ed0c02349c0ba80e1007e1afe114920d0e4d18060f681e5156e2a9400582cb0d2e025c35f859b2496111c04482910066180491392108d7f2adc60981ed00d2079414e82290e4e1afc36b88f51a4632f601f80769827038406e922919e523d60f2847b0e4e1afc3718097156e1a5c6099229232e33cc2218d1f01120a4402388f498271c9c35f86e3007e1b3c20f80970d2e48a48cb8d590886022414888f588920282361d2271b890b2e005864b156e2a9434a924d0736195405c832b0d864a7494b80670d2a0e6c18281e5053a1a5c328864b012e46cc2e08cbd056a111c7178e5f006611ec2cd9227182623d411692650e561b1c37987bf01820b2c3034cbd8d2e46cc04b8695073e07442238035050632f4717529d8d2e4afa926caa501721a5c926929d257f36dc6d0809725754a769268aa50172002c0f286970ca2192c94b80972366170494e8e2f25770ad495cc283006a111a94ec6550c964aec195929d25714aee34b91b3257a0ce495c82b51cbe166c4cc52b98d2e46cc04b8695074607442238035050632f672f8e670b36135465e5297a4263982926c00b01721b0c921524b8d2e025c8d9844308b63572361c08d154a02e40f28ab7053a002c34b86c31c8a367c6f191b303ae11ec72146c3956e09848f98257011a2a9405c81e5053a1a5c36182851b36388c92591b3036a387c23d924ca3e7038c0708d02954b2adc8f992b903ca4aec2ed929723e62a9423b808f156e0a7492681b50d860a149254c158d2a304c60a85f51835492e12b8dde8d8707d4034869504ea1ccc39a86bf0d861cf4394924b05994af634a834f067e0e6a926c1f5050e493295dd29723e6079423b808f156e0a749098de52576098468752bb836a497c12b8e0aa573038c07082611a054abe0da81bb1b814a5e8f98aa503ca02e455b92972426368294bc08f053a1a542ed81f504c2095c67d8d9b01c20a144d98275157e17d4935c73524c349d416751f3801602e49214ec5850a350a552c00b154a38da66ac03d00ed2a960058de303ca002c55b80b91b3e11dc047829d03af06d413082571a16497c70440b9a42602e20bace450b363b1205cc0b9039a496c0f28ab7053a002c34b924902ea47cc90881d71c8a025c66a8aa50bda48a48cb8d47088638fc144804708920b3c93b80a0a4031fac3724aa9a4020b3a552c00b156e33540f28aa91549335606e92291a8d2a960f2800b0d2e46cc721847b252e2adc14e9261059e1cf435f8cd5154949861428e0904ae38da554c6950bea48a46a38289157d075e0f2800b039a496c05c91f3242205d49248ab70d2e2aa48d981d7050a388c12b8e94955307942cd81f500d22adc14e86951d8a49ac30082750e661cd435f86c30e7a1ca4904830507360e9416680dd24c118060f2859b156e1a5c34a86010bfe48a46ae8aa914c603740bc924ca4d707942cd8ab7051249869148d5ca4570c1490452118d2e37146ea859b2366374a8f9c1cd24b602e42cb800b03ca47cc6e2859b1ba601bc20c51f383ca05d455b85db050e0d7452e4cd58dde1ccc13a827703de05e470480c104b203846854ac3a30a1e8a555c63f24561e8a507c35d176d05d60e6925b249202e40f28ab7053a002c34b86951c5e371c034859b1cbe46cc9188a0f1cc2399c23b81bf0a16030437786f10de61afc36186c70e7a1c443b8872b02ea2aac113830507360e9416985f50bda3352555c6970b36397c8d98e6108ee1a54009801703da05fc21d84351c16064c2ff809b11d6352450bc0e905930164053417580d211dc14e80c10de21b0c3b886ef0d7e1cf492682cf002e17b421d40b9839a496c0f28ab7053a002c34b80b9236648c40ba92131c5e399c6e38e6108fa023c5078069039a48c47338695037e0b2406092030de60e94363839b0e560c141164a0f81c63792164c1cd2462399c28581bf011e01a492d82c90182035c07080dd1a1e35249578a188593023c03486950de21bcc36186c70e221dc4395822d04520c14009801723e60e8c0bf8435019a064c224809b015a35220bac1cd017248c492d81e5156e0a74005817503ae176c4d98dc5059239324d9c08d00d207d492982750e5223ce3f58734859307940058ab7017207340ba81d70bb61a5c2858aa483af02340e692310d2e46cc92d8dd51c8a3b5c0df81f508fa26ca0bac08d24621a5c8d9925b053a0a141448175058e0b240eb8dd51c8a3b5c0df806924a611f490a48e3a4d61caa0ebc69708ee176c4798a0f00d2075c4714a0f88ee176c479808d0d2e) (q (ReplayFast.packedGroup 6 0x37ec8d98df6a65b1c8438481b10196019434b8141028a03c429e9325831e064c0f153238362032c03286970282078407893249a734c8c69c532ba31a36fa69cd25b265634e401d81cb1b7a4c9c0e48dad054a365c06f81b100ca034c994925ca41b4834377532ba4b6072c6de9327039236b41528d9701be06c403280d32652030437787e90dae4b5c66a8d6ea65302340448da1261e34e2993c69708ea11e46db91b31b694c8e0e4806506124b646f780df00ee1b5c36c87e90fd61bbc38186e526460a7c96d8e5aa64b064c0c75323839237bc06f81cb1d5e06c403286972646361c079814309aa3a9c8d98ea9011e11d40605323839237bc06f81cb1d5e06c406580650d2e4b5c07f8d55031e02240c980c108ea11e49488ea8a64339c41848da4a63f1a5496ec2af25b94c764458b7c8e731e5439c531b9c1e395491fc095247d4c5698a8ddaa63307f4981531780de073c0a7531586be39a23acc7db0eb14c4e1558e2ea62303f40a647698ea61da2987c09104fd4c36158918c8e2f1e5438b52b5a56a0302985c6f1018148ee1af80c1247605f2984c0df1bc54c1e72a835f1ce14c1604a91c49aa3064c0cb82c91aa14c0e04a8280a603304c0f052ff80ca036404e807925fb2adc37352fb81ee050297cc35f04e54bde24a853d0a1d4bd629e8cdca5e71a540e482af073d4bbe0468272a5db0d8c57052eb86ca0dac5be47498fda1d22973c06501be06d40f0814124de1c7a968c7390dd71e5437542c98122039c16451c584064712930c739003247be3ca86cca31b18b430b488f8d2a0eb41cd478b8fda1e2a3f0c7e30fc1223637b80c08eff373492d8dac8c27496c6e542c58fda1dfa161c69705860b143098861111e496c4468e711b5a019c6f781b524c2034c0e58eaf25a2396c141918d006a07f471d84471c2e0a64754808f08ea47ba968c0e30d2a023414b92d11d62185c30d861d0b2e2aa44d984791c7616f475352d188fa4b42930d25b111a36b46f781b500ce39c44308697032200cc96d8e5b24c24abc75892d108ee4b862238ea8a5a30a5c04680e301821bc474587eb0e6a092c13a81f51c7549867388e5b052e0234071869525a20aec71d89b303ea165c13a86110e6a187493052d1857e4b061258e8aa3df497c8f2ce8b04c2346a5e1ce17167708f47454abf8506396a446d25b111a2afc32a864b06520ce455d488d874a2aea445c3a5111a222c8d14abf876a291a55dc69514ba2afc1be8a70911f184c16282c31b9a1a544478a5d157e0df453883390761223e4478dcc948f22345be488f8d2a2cec52e4613858a47bc9608dc8858b0b0c32a864b0d2a0b1496a8a47111e496c96f81c90c020e7c19582dd046a2aec30992d11569223e16182c50d2a223c1cd8b6b875a372a447c2c3148e0b1496a8b6b05ba484c55d8dc7048e1a546e2829f1366165c4474b6b85860b1496a86550c961a541cf81cd16d609741954b6ba5aa1a541cf81d11bb207346c981b10196370411d824523ca46346e18cff03ca371c924847d0546497a523c695157d0b161628dcd14ba19543258695157e0df41c18a71148e0ce4123832696772afc1c18a46911b1a5444683790706306a446c69516d60df459d42c584ba496c52e86550c961a541948abf148e0e0c74542c38caa192c34a836723460b0c16292d5111a496c96f81c90c020e7c19582dd046a2f2c5e1888f8c264b42446c2c506ce4baa162c2c306ce0b1412e8dca91170e0459446c784760c9a162d1a30caa192c92d825d06522ca41d992e116f90b0e1b391a30caa192c976888f24b64bbc1618e71076a0b145be42c3a5de0b0c5be834306e22b82161d2ef24b6468c32a864b05860b161c08b2904960cba161c2c505864b6c446888b1cb64b9c1428e3b1c2e07d412a82791a361cdc96c86c6a5df496c8d186550c960ec41948b7d16524b861c08e8a911f372c6e4836725da373444791a30d2e1a5497780c901a64b846e182850522371c69d8281056e00846ed80ab0d4e37642ae847f17960b1c1da8b7ca5c30d9c9768dc925de223c11e825519fe03849708dc51b9a372414d888d1116468c34a8dc7057e07d439fc2790e6e1cd43ed87eb0e561cfc90492530702165c978c2d30c3a1842977c367111e09fc6e3828504ae370a976d1ef25d7372c95e8952a3df4b540e491ef0c0239b2356c6730a821ab2974ce8b25cf08f41218e17050a39c2972d24b1d514b8e75484771d614b6e04992daa5c307f414052df8d2a4b5496ec1c907454b6e140827f0062034c8f5525b838e496a96bc0930d2e4b5a96cc0930d2e00ec01e8d551b0e4b5e07f81a1031d4b5615e92d3855e02e2968c5f503c947be0e48695058202e415e91db8c0247ba3f7c7f10fde476a37ec6fd0fd61b62967cdc70bb637528ced19d19fd4b362d5861aa5970a5c14c8e2ea3cb1a541cd823523c91b0e23c84750d854b2634a81cd062e0e8a963c0e514314b1607f9226a3f7031c06591faa5874b0c9628d37032a34ea962c19d032e35c2961cd731b82066c69f52bf8d2a4afa960d2bb25394afe1d1833b073d4aee15e92af8d2a4ab630d85cb0c2d180634a8600829b01bc0e6814ca53b0b0405c414d862e0532762d2af1b2606cc6cb47338fd21cca68fcd1f1d8a352294bc6971cc246cc72f52918d2e110c925844924cb) (ReplayFast.packedGroup 6 0x6a40be812302ce1c4c3888ba91c921f6c3f587070e3a050c27081e286f704fc6e280c701961a544f08195032e35e46a3805702ce02a472484691c7e108c5cc41fb827e06c403281fb0456371497d87030fd21b5c06f80c70196019403b80390076029c6a3422b81be04fc0d883890456370c98c837b1b8d08ae06f813f0362034c032869503da4cd493e82a70f2a376c397822a9117037c14c9334871301940d892fb0e121f0439687030fd21b5c06f80d30d2a0e2499a8077054e001401f875f045708ac2cb861a8ebf39a498c8e2c871306c406f837b853e4cd20fdc1fb0d3604fc0d5806503620dec97d87030fd21b5c38487c10e5a037c0d880d300ca1a5499a8077053e0a9c002822b261e165c30d8e6886f7037c09f81b101a64cd414f930f1b8d07ee34d813f0356064c06f813d036201946e2808b01ee4bec38487070f821f6c37a871302fa05fc0fd92291c8907ee04581b10caa192c2858e4d03a20cbc71d888b06f610c4060413f83962d7409f93091c9904fe98281fb0712494409f4389811a02240478d4904d348a4730413fa60a04fc1c481c9036201941348e5b1bca037c93880c10de61d7c3ed8003250149c698280d30d2a0aa414d8e69135f463472a475fa60a379406f920c84d31d7c09f8389039206c4032826900064b640a082a124e109a63af813f071206c406580650d2e09a40c780f1135d1d7e03a80df23e603643af8de884d301d4134933d039209a499981b12693019492e533385420a5c7384269839206c406980650d2a09a43af920d01820a84151918d1d614836032920ca64734fc96b8d728ebf05cc16180d30d2a037c69f9229266637ea134c19302e60b0c0d8806501b21d7c134925c8ebf03640fd813f071207240d880cf00ca027437386e50fb61fac38386f1028a030426a82a105463a9c75885bd083107ee982813f0712072c0e481b100ca3abc7008e6701be023415081fb01821bbc37987e90fb61c6c383932307563a741218e8283f74c140e58e67011a034c06586970d2a4d2476b91b3088e3b3401983c708f6063c75f8ee30326010420f92290c2e359c31692ff05123a0a09fc38916ba072c0e481b101a6033c06580650d2e0c140fd8e4d1d5e380498280df1cce3a7404682a1047a38a401f81ef24be01dc36b87e90ebe1af49a48ed72366111c766803507720f1c11c80191d7e165c09f841f081d4d26069869508e611dc7668ee3268f16f430d53458bb63b5a0fdcb5d03f64c2698492db1c5d4c265ae933f0d86072471d93090362019404682a124b94cfe01d803d1a8e4b5c6bc46c38d2e1b0a0fdc1fb24a311f499291f883f7072403281fb0ebe1fa436b9251007e4cfc9a28deea67f494401f81fb0ebe1fa436b930500ca4cfc6f2934581be01da9a1c2a91cd14cfe0fd87630fb61bcc0d8806500ea023415093430182037c8f982431bd14cce2ed9332a4a307ec3b187db0de607240d88065268a08f499f8e171bbe02341509250a68b07ec3b187db0de64c140e481b11cb209040468e17268701941508ded24a3037c0604e1b87560b4a0fdc38903f6494412080cb00ca01d434b8e232366111c70f83b9078e135470d840aa67f4c1472c823d1c1549461c4806503920c140fd9251260a4cfc92c525181a6033c06586971d5246cc2238ea7006a0ee426a925104714cfe046838903620a8492f824b1bd907ee982838902e60b0c0e481b1011e07ec2ed8e5b1bca0aa472c823d24be382a0fdc3050712019499f81fb0b2e48149a085bd1c3e08f474853419c5a08f475041fb81a6033c34a82390c3607ec716533f811e4c141c481c90362034c34a93410c36023c98280650b2e48142de8ea71bee4cfc72f53419d623814734933f8542497a1c4cb5d02e60b0c0e581c924b606c40328d9f1b2e36b46de930501be4c9c6d0808d0542030437987db0ec60e24182933f1b6e176c9928dbea67f034c06780cb00ca1a5c8d984471b6a00d41dc83c7047236c42cb9329883e10321c4d25b039636f499381c91b5a2d746cf93051b420a846cb80df0362019404680c10dea1f043a793251b7e1a9c1c483ab1b52090c6d2532581a61a5469cc5ad0c352d760e581c924b606c406980651a722d746cb8dad1b7a037c15293272652030437987db0e564a3606980cb2412089c9468da096bb01d45ae9325267b037c8f98de8a64b34e40d8932526770a9499a533981a6032c9048227266f4a346f2533580ca49f43ca872f044e004c00289ae96bb34e40e581b101a6032c0329325054a4cd45ae927d0f2a1cbc9048227251a399a93ec0650dbe1c2c93e5335a64a0a9469c81b101a6019406f80d91a7e4b5c9878d731bca03cc9048aa102812d7699282a51a7206c406980650d2a2d743e086f50e5a089c116800f0b2e030430d932d88fa47e25aed3251a72496c0e486550c960884197817305862d749969335266d238e471822ca66f1a5459692db149209ac6f2533581a61a5435393339c0a4ccc30b4b5d8e421c249928d3924b6072432a864b04420cbc06986970d2a2d7499886a7166a4c8c16e86171c094c9669c925b039219543258221065e072c0d880cb00ca1a5c34a92d91bde3abc06f80770dae1b6c36e87e90fb61f04381871f265a05040a28b5d01e2150499253338c563812998c6970d2a2d741be8b22a65f)))) (q (q (ReplayFast.packedGroup 6 0x36a475443a98d4e0d7c1d4838684571a5c1158dee9b63176c5db4d79810e0734165813f01a61a5c06f80d91b8237bc7008e051a7e4c3c9148de5045737ec1af85db0a162eda043c0870196034c6bc822a9b1f48541144d79810e0b2c6de93271b3e35e409f8d93011606c406980650d2a0a7c6c78dbf0c36185c2cb82290e5e1e5437b80c101c218b46d24d8f810e367c14f82cb1b7a4c9c09f8d930d2e363c6db8da98a16283e2ed8a0e9b1f04fc6c9808b0362032c03286972366111c6da83b9078e166c6d8841f081a1d8c3ed86f30182037c6cb44158d2a4632165c087039e07446d68d97059636a41d5825d1b490b2e04381cf1b3e35e409f8d93011607446d682a51b2e037c0d880d300ca1a5c34a82cb0452165c30d8dbf0b3636d48d98db708ee030437887eb0e6a10546d0835f0bb609e26bcc0d3019607ac0fa82831b410b2e0328087039e07446d6813f1b26367c6cb80df0596022c15286550c960cbc0d880d30d2a1cbc39387950fd21bdc39e8d7926420ed41698a470c3a45f430b8dbe9af3073c0438d9701be04fc6c9808b1b3e07446d682a50362019439787950dee030439587db0e9a1cdc0698695082a36840fa835f070e09e4301932a882b034c065827e85970a940d880d301964a3439587db0e9a0e141af822b84fe3682043c087045610541654d518d2e11dc23d932e8e071c0c11642cb8596021c6f74cbd8d2a034c8c64b358bb6396a447c2a700ca038406086ef0de61fa43ed873d0e560b4c114861d0bda165c60a4703a35e0b4a165c0870e0608ac09f8dc10596223c06980cb00ca1a546f683ad1bd2038459a8e050c36185c2cb861d05a61d043ed872b0452494c99b4b5d8506379259ac5eb01711c0e043813f1b82021c38183a5059637ba3e9c7ed0fa618fa165c22b010e1a541cd83050596223e14f92131bc91c0e1158087082b04fc20a8dc08dd7097474e45f78dd61cba20ac309054a0b2e0d8806525f61c243e0872d267108ae0438de283f71a5c34a933106f20e045dc41d38d2e1a5459a8c0707062dda09ec54516e9021e0fd813d03a608ac0438305111e38da043c22b03f604f40e981d11c9a1b0c1658087027e371406f81b101a6019434a92fb25ce1c240cb87c11a8e1bd498780c11c5e0a8c8c68e50845704f495d80b883a7074406f806503a632f4115871f0e421f6c3e086db0e0e1cac37a874300ee06c403280030286034c0678065082a4c6c741829f24a613542cb84191cf1105601d8005000200e406f81b101a6019434a829916ba0b4c0608229032618742fb8617244908ae0e980df036201940f0819304561c0c38487e90f821b5c39e86f50e5a01dc01c8001000a00ec020841516bb06c406380d301961a5414c82d3018208a430e85f7014e185c6b54415818e032c6a692711ce908ae0d880df03c2064c0f38cbd0d2a08ac182839b03a60edc0e8813f00ca2d746e18dd90aca10546eb814301e203cc6b8805d05f2059c0984cbd8d2a08ac182839b03a60edc06f813f0362034c065806503321b5c36d87e90fb61c0c38f874103ce07845ae8dc905320b34142827f1b8d2d760c981d1036203dc0ca8197028610546b391fb1b1d105634b86950a7a150495e899083a708ac18281d101be04fc0d880cf00ca223c6e58e9d011603dc0e98e13007e07b40cc86d70fd21af4381801902860ee426a84151d21074e09f8dcb0116037c0d880cb00ca4c646a88e5903c248bc14f872101821f0423a84790dd24a4474a419980ca32f209ec1fb01be04fc0d88065033204f444581d31b9a39c407b92fb25ce1c0c0c981970fd239246aa86d700f20b2401f8e1683a706c40cc813d01be4cea09ec199027a04fc0e981fb1b8a38ec07b8ead25ce351c0c9819523f635e21bdc35f0709066609e813f03a607ec1bd8dc51c7606645ae5265956e1d025aec13f1b8a037c0d880d301962d72756c13f1b8a037c0d880d30196065c5aec38906be09fc717438981ee022c5ae817c86f704fc06f81b101a6033c032869b061237347458abf011603dc1bd819303560e240f083b50e3e1c8498787db0f82396c36286db0e0e1bd414f814301823ab403c8019080a0ee49324ead807e093c70b437b86123ab20fdc695074a07ec182839b06f60c241c48ead957e3ab2932c4151d4d3ab6724813f1b9a03dc045813d03a6037c06580650d2e1a5493280790dae1fa435e80190772111c2ac8ea90ac63ab2932c0c7019600e401d80411aaa49c47524ead827e373404580df0362019403c86d70db61fa43ed86bd0e3e00640f183bd25023a9255fc0d3019607ac0fa8abe9c9304f409f81d30d2e1a547248ea508463ab42b785589c9304fc6e680f7011604f40e980df0362031c0328e4902861c0c3f486e30e364a040f185630912112423492651aa94a0606380cb032a065c6c38d5500ae49c623480a89c93033c34b86950ab215bc75684cb24e23a9a1c4c13f0d2a0c141cd83091b9a03dc09e81d301be06c406780650d2e064c1c481e30e3e1f6c36d87071c92050c2ac856f1d5a132c2118ea71d4a49c61e28414871304fc34a8305073604f40e986970711392606f807f80ca01fa5aec6970d2a1c443f5871d03c60e262b1855886f70e9434a81fb060a0e6c06f813f0362019434d8dc51c76022c07b8379070238dc4ab837b0326) (ReplayFast.packedGroup 6 0x3abc6aa850b24a108ae7338d490a1609a2043c2d101c2037c0438de90456493c6f6422b85a2037c06c8d3f245237ec04393051bca47f470285db0d2e37bc115835f077a2edc6f9842d08d22e72115c2d101be036469f92291bf6021c9828de523fa38142ed80e11bd202c409f92491bde08ac1af8e01039e365c07b924b0476377a925c065007e07bc93082789bef37dc36d819724954a3635393448df31be4060427786be176c13b52859b7a142c6db5259983a49628fbc69723ed4a0634b8ea71d5e46cc2858ea8a4e34a5c2858e66a4b3396c1518eb09c93030437787e90dae01ea70bc4490885382e032814285a3021c12382d084ef0dd413b4dad810e4c1409f8d7585864b3c6ed4d518bb610ea6a1c37903c1284634b86950d4e142c5084c1d85424d0a60dc6ef0fd21b5c0328c198082107c03d4c15a49e3a725e1c19713a12cee34a934695770a841af8015002e060c219827885a30b44043824b1cd90b46043932505a127ae03292a285a30b44043800b1bde2aec0439305001648bc168813f249206c403286951c0a354406086f31b8237941da87db06be2e0c5be87630bb627aa55dc08705a2002c1d38dee93d7354406580650d2e17fc6fd91b3088e37dc1dc83c7081a107c6f94389a3663b5a168c08701a61a541c4861700160b441d592c085a30e24043869501a6185c00583b505a227ac982922f027e2cec55d8ddb244a39a255dc13f010e4c1492481b100ca2aea59dc13f010e4c1492481b100ca3ac455dd2030bf71a542f885fb183527ae043930513d6396c1428bc293d70b1c34a80d30c2e021c982813f13d62df45239315046a30524f5c2c70d2a034c30b8087260a27ac5c185ef1cd20a149a049eb810e4c14135925885a3021c34a80d30712185c00583b5260a04fc34b82d113d630746028b7f183209ac7348dc71cb61a9c0bd81770706399c0e792e71b4127ae98283ab25d2396a168c087260a1a5406983890c2e002c91783b5027e06c4032869b05a20eac4f58dcd0132065c0d589b685a3492434a82d1183a2dfc60c8603262a3ac24f5c3ab1d6227ac23b847b25c927ae09f8087260a49240d8806515510e260439305167647f400583b5245e0e2236dd2ab1da211cc76d43898c3a04fc0439305249206c4032869b0db649c46a181cf013200ec0d58389051227ac6e68dad1c92065c97f49eb8d2a0eac9128abb05a229dc3018dda87131a6c09f80990356073c043930503621a546e38e5b1b42065c1d580f707124b9c1c189ea8db7019401f80770db61f6c3a082cf1c360a1472d4d43810e4c1409f81b1018e49c40e792811b36385c6e18d431aea382c1af8388a5030904043527f8dde0302938ce29047a3a72928d2291d5148961d5835f14952cee04392510c3a04fc0439305249206c403291fd001648bc06092250dde1fa439e8e1b167548be999829b1cb548960608aa90dde1fa439e8e1b1cb60a1470b51fda64a021a8fdc1f51b1d35e634b847508f249fa5aec0d3019607ac0fa8b5c914f16ac73c40878d2a034c956808685971a5c23a84791d5246cc7534087810e073416583a987520a9c1548e3a875339441528eb0859735e404381cd0596034c06583a91c0a3ac477188a723f309fc734517d85ba0ed2453c13f1bb6022c0d8806523f2030437887eb0e22031c065869706be47f40be81810006142c76d844308924adc447d2291ad50ea66bc8087039a0b2c09f8697075239347578dd9111e399c1af88a708ee11ec6aed2851dad229e4478e6703ea04fc6ec808b0362032c032869701821bc437987eb0fb61cd43b182790bb63b5c8d984471d9a0ee41e3859b26523afa447c13f1bb2022c0d880d3019e032c0328697050600d40f584471dae11dc6c785970b36105c76643a99af2021c0e681b100ca1a5c34a847d22fa0ed41d488a70116030437987db0ec635744478de31c76391471986a723f52afe1d58c06911f223c0e683b501a6032c34b869503d607b455f828326361a9c6f28e6123f70eac2858c06911f11f40d880650116030437987db0e5607341da8d8f044e166c18292250d4e47ec4478dfb0a1607ea912c59701a6033c0658ea71cb60a0c01a841aa3f71a9c44783ab23f607ea447c08b08fa1a5c34a8c07111e47ee2858e7a914f021c0e683b508fa04fc0d880d301961a546e28dcd1b8237246e386a707560a0c45381eb111d0ea604381cd22fa0ed423e813f036202341d48dc51b9a37046e481f50756223a8bec47d1af204fc0d880cb00ca1a5c8be82c31b8a47ec9248dc7259e03042ed91b3088e1bcc9088dd307720f1c3ed8dcf0ec64ca28fdc13f0362034c06780cb00ca0a0c987803503d634ec0448d8f0b2e166c20b8dd2a2fb11f46bc81b100ca022c06086f30fb61d8c1d48d5d0dea1f043c98087039a034c06591fb0d4e45f4285921584fe39828fdc0d3019609fc72d517d8362031c2a685631d5b18d42464dd786b62ee26aec0d30196019434b842b088e00d41dc83c7050639747178da9252d0ea623e8d790362019404580c10dea1f043a786f30fb61cac3b186ef0fd21b8c04381cd01961a5c1d491b30886111c22483b9078e48a46eb917d1d5a35740cb9290a2fb022c71f8d470082065c04f4ead80ca384e2cd92529baf01946f18df71be636a62cd9328875306c434b822b0752)) (q (ReplayFast.packedGroup 6 0x1a5c8d9932d010e019434a80c10dea1f043a78247111e1a9c1c39197231e2f4c53182c71cea2e6420f8e78911f092c75044458512385c8c642d78e7e151c0bd844505ae223c06c823b055e3b0a447c17b0a8e1cfc22282d7012e1a5c22383c707720a5499681bf0116019406086f30fb61d8c969817b177601949408e3b1b523a9216bc697236609941bb835f057e192c32885c10d2a224c3538bc9179e17b416b8bd2888b151c04384450dca3b0a222c73f02f6111434b85472366223c5d7932d011606fc5dd82a300ca030437987db0e56384c05c8e3a975f02e4753488f8a8e021c372c0970d2e1b92222c17b0c961a5c2a391b30ca2170439f81bf0116021c34a835f088a1a9c5e48bcf0bda463c5e94445888a036444744459ca207d415086972366025c996806501821bbc37887e90fd61b5c39a827311263a1c60d8289078e35ac22f84448dcb03bc372844691270974750473f8a8e05ec99681bf0116021c34a873f1776224c98292711cb60ae41d1839f23460c1419083a51b42379407b84d525ce1afc0bb8baf0c0a2eca449c17b0e7e2eec2a38097265a06fc04586971126392414a82b50556111c9408e3b1ce20f1c2cd80e1244a3a92724c8930a8e1a5c04b92b897770794758489382f639a471782a70a8e025c34b8447078e493a39fc547012e05ec99681bf0116019434b873f052a111c1e38893260a0ab49388e5d1caa010420f80e11c91224e2a3873f052a224c1558bbb1d8748a49284bbb82f6192c34b8547236619442e08097088e0f1c221932d037e022c032869501821bbc3f486d718361a9c1ad8bcf179217b45e9847f177614f45d94c1b80ca3b4460c8ec2912705ec4498e688e7f151c0bd932d037e022c032869723461cfc9829271183a03048cb8c1b1cb9468e04b808701ae03641158283004e035239fc17b0d2e151c04b873f2572224a8c6c03b0141224e353817b0c961a5c2a391b30ca2170434a92711c5e166c1ad8bc88e7f025c8fc45478a16151c948850b0e7e39842a3829502f63b6c99681bf011601941af86a711260ab473d80e101821bd43e0874f112b0e9c1c3489382f6142c76d873f1cc2151c14a932d037e022c03292ab0a1639140fa86a706be06fc04586f10dea1fac3e087350e9e468a39fc547052a05ec2858edb265a06fc0458065056a0aac7548e7b0d4e038406086f50f821d3c39f92a3070d1cfe2a3850b056a0d6c754454782f6142c76d932d037e022c04380650d2a1cfc73082a311263aa41d18305254e030437886f30dea1fac3ed87c10e6a1c1c395874f250a151a449ce610d2a0d7c353889511260354077918ca5570304953c0df1bf54a8e1d58dfa8e7f05ec2858edb265a06fc045873f01b24c3c6b05291a5aa3aa2942c32125f64a122a3c2a3010e1a5472292911d520e8c1828546a52339140fa82a3037e022c1af86a7234709cc1b683868e7f019404a91c505063914013803503d60a9c6c78597082e05d22a3c065241105ee045808700ca1a5c0bd85470e7e025c8d98dad088e3b3473383c71d7e010420f92291ace0364168829505620aec7418e4d051207d4139807b156e1cda168c0970d2e111c014869505a2185a39fc54702f6022c03286951dae4abc14a82b105760af415b8e831c9a3abc73380e103ea06f494884310e7e468a948c0650d2a498692a8d8e9553184430e8287155146be16991af241138fe1d68e9c8a8f022c34b8695037e142c95780cd052a0ac415d82bd056e151c72d92811d5239c42218455088e03841dc8e3f24ab165c3a6c6290c21151e95782b705760ac414a80cd0a1606fc0bd808b0d2e1d348d984432452115422383b9249e494431480650d2a18442cb8e3f1c86151c73c4e3f80ca11e49538e3ea4a3038406c8d4c9c7f01943b1872b081a107c9298e3ea49f142c0df808b00ca08ac94b8e5d01b200ec23c924e8e9b0adc15d82b1052a01947308e7b1c8a0384314854783ea1a5430885970452363c39585470fb62f4c39b874d04e60b1c1c3524f883e3922912c41f13d5463e34b918ea41f021c34a83a3060a39ec2d68297241e39128c7c097088e00a4168518d9cf639841bb80e91bf60ed46b082df85124892168c697012e493c221426d812a09fa0bdc17702f609b4168918d057a0b7c757518d9b7a021c34a82df1d5e0e8c1cf8305074a4b9c70042d182ee05e4045806505a24abc14a82b1057a0adc11d8e5b059639c406c803b05124ad404e46e580520352136c26d05be3abc15e92c91d390b7e1af918d1ccd09b603782d104da4a0415e80870d2a0e7c964850b231e025c06a861705be4952136c2d10a1605ec0bb81790116019434b847924a24aec11d8ea901b200ec04b8443088e11241dc809f0dce1b943ed87eb0d8a1bc400c826d0181463e75482bd231d494603780870d2e1a5409f8e611cb6025c22182bd0c2e493e24180d4a31f4b2474a42d186be0b44938918d812a463a6d6c095056e0a0c01a8697088d26be2cb8d8e85a30d7c23c850b0116019434b8695027e39846f2822b012e110c06f803b08924adc14a829b135d04fe34a82b72559021e34a80d3027e0b4407080d9010e372469d9229231a36b2925c5b1083147f634a8617167618b473c4df39dc613546df442d8d2e1a5472d8da11cce39a426a86a7196509a69148d668477) (q (ReplayFast.packedGroup 6 0x3b423afc6970d2a39a472d86a701de23ac06a46058d2e1a541af86a7177110561c482ad260a05ec04386970d2a10541d183051d6207943af86050ac2223a3afc4150712021c34a82ad07460c84982817b011601946d086e5054636dc0608a0f24da1bc2302c08b0d2e1a5407b84d5195e32cc30286be882b0e24156930502f6022c0438065082a496406086f10fd61dc46eb8df7011601941c49305055a105492c80c100e205ec04386970ebe3b461af88851575375e72d8bbb0dca283c754475f82f61a5c34a8dd70ebd3b360de91a29d9323a47544eb5a60a3ab60bd80871d231a5c34a85611b631a5c7668e671dc646cc1af8db11dad37de37887eb0ee20e2498280870d2e1a5459ac5610dd705ec0458ee31cce1bac76b8a0f877e3542447c88f1ccd23865078ea887130e2415780870d2a0e7c1d691f502f61a5c47080ef0dca3ac406a8e4503ca025447285db1c5d23861c4817b1d62079415780870d2a0e7c1d691f50d2e238474891b301de3a5406a809511ca176c72c48e187120abc0438695073e0eb48fa817b0d2e194432583ff1d6207942e0859b11c22aee07780d49547021c34a82af073e0eb46f648e391c6030246fc29f24110e261c480ef02f6021c34b8eb11776237c753807323663aa447480d50556283c72d48e98d2e025459a88e491bf2eec71d86970ca2192c1ff859b0b82237c4708ccd176a03541558e5b04d62a8a1c4c17b010e1a5c34a88e90ac20e224f9c6970d2a021c2ae817b02e61a6c36d9229232e15bc0d58eb51bee3b2421189f287131a5c758932d1dc611ec23b83891da123a613b817b010e1a5c34a8eb11576393472886a701de2ee447488eb01aa0d7c9894abb837a022c0328eb10752030437a87c10f2605ec34b869525020ffc8d98abb1d5a0d7c5db928d17713ab603980871d5a399c942c0ef24cd3ab60de817b0d4e15342b180ef1d5947de0cb8a10957706f4045806501821bc43f587710e6a1c440bd86970ebe47dc077835f03ea2aec21a8885030209cc224809b032602b46b55281875205ec34b86510c961a542e08ed12502166c5da8cd106be1a9c16b8e66a5031bc43f587350e2206f40bd808b2501493e353924f19a2102462e52818ebe0d7c71fc1f51c7e0602938c76124db1fac3b85267812a0aac06a4443812e110a768c6970d2a3b3476886a717720d7c16b8e5ea4a3019406086ef0fd21b5c03d80051b1d375e3538dd6a49f1a9c2a85225837a05ec0458015077e060c1af8268a3f72eec8edc695057a021c8ed48a7818249b40a14703810e019434a82bd073e0e8c30b861b074a0c1430e85970b56229c3818e42800f030437786f30fd21f6c36b876300f2001c20551f98d2a0a5495651a382e61a540d98ec51bde0c841d14bcf8d2e488a5e2c61d0d2a2f3c2fa92b11789463e1848b298bb62ca2761c071055a035275dcde50e7e34fa5e1c0970d2e111c1e38695010e1574221835f06ee3ac4914856f08fe0ed45e18ebb172a29341638b709d77108420f8eba97871a6c0b981ab1cea35346f4841f17852cee15d8b3a9d7f0eac5be4eb18d2a4c32724c6951a7126be03289ae9c7f0dd41394e1f82ea47ea69cc2bb1a710b4604b8697088e0f1c043842b06ee05cc34d92971cba11ec20f8e6924520b446a481ab056237941da81971caa0eac4f1417b84ee05ea70bc0950dde1fa436b828103fa066470f4da984260dac1664c158ade15723afc6ef0fd21b5c0cc875e97a70c2499a49eb912a04fc72f489588e609a2449c29b054a38ca2a3c695056e4b321d3c0651c86397c04a82b7252909de34b8695010e1582134c13f1cc108ee18486be82f71a5c0bd823b04ee46cc766854704d21bac75783a7111f3b8c44782a308f6022c03281f50b36363a375c269011606f4375426981b209a2375cee305461a5c8d98ecd08f6025c03280c10dde1fa437186eb1d0648a42228d668dd71a5c8d986eb1dc63b3423d82a300ca030437787e90dae1bcc3ed8763048e3b8c766847b00ca39342cd92668a8f05ec11d8ee30d2e09dc8d98ecd08f6025c0458e67238a3934153859b112a151c75781bd1125225611d8e6704ee03848d182ab1d05224e3758697236627ac76646eb8d2e46cc766841f232e3afa13bc23b04ee03843758e828e7f0aac987427784763b5c13b873f1d5d223e7268c1500151cfe0bd823b0172021c34a82af1c7e0e7a2a3c08b010e019434a8095238a0ad4726828307460a9c0f58305044e1cbc3ca86f701820e9e0d98e0084ef05ec11d8ee308ee022c03281bd0552030437887eb0e221cd41d393051cce176c1af827704f2004c0be43a782f608ec7718477011606f403282a901821bc43f587351c9a0e9c73385db06be07d413c43a7847639340bd8ee308ee022c0de80650552030437a87c10e9e0b5c74183a70c3a09b4064848b08920d6c44a847701821bc43f587710bde17d421b80171b1d0e9e15480c10dde1fa439e83a705a50b5e04a82ab04fd08ee0bd80870a8e1cfc16b888f1126036411d82b90dca002a449c73f02f6151c16b888f17760a8c04b932d037e022c032869701821bbc3f486e31126002c73884450475224e2a382d7010e0ab4372488f837e022c1af8893055a099444786a724521a5453182410496347c736489380e2025c0438893175f035c06a48938542) (ReplayFast.packedGroup 6 0x5ec0c0835f110607ec0f280871c9a10b459181d306120ec46de834f02a510b61af817b0d2e1954325832706722ddc1d58e0084e306041af817b0d2e1a545dc80ad0a922eaa0fdc1e51ce20604056808704e2239423a929883a707ec0e94271815a079423984791cf62f0c7414181815a07940bd808703024cb4132827108f611dc918828085a30eac0e942818d2e3572138c6970caa192c5dd8e69012a47141da8e050756074c4af8269867e0c9a132d28b1d0d060605681811cb6099494b847504ee399a132c2d1112906066d6854713d502b60f280ad017202b40f291da815b09940f2817b0116021c032869711d609a4982922f01821bc43f587110e6a1dc41388281088a06045dd8ea723663aa447485db1aa210e400a8017089205fc13a81930512355407480ac830348bc475808b0d2e0d7c44281830302004c07a819304e60a24142842d0c0a3a42222c28104e223ac045806504ca07941349305245e030437887eb0ee21bbc3f486e302f61a5c3a68bbb141e3aa404b9229088a35523a6c28104e223ac045806504ca07941349305245e030437887eb0ee21cd4388817b010e1a5c34a835f110a060c0c0801301ea064c1398289050a10b43028b34885b36446b58e2d00ba1d7a140c269260a39641408e5f00e2492a140c269260a396c13881e502f6021c14081fb076a074a140d3050d2e1a5418c8561085909c6724826991d605ec04580650d2e09a41d480c10dde1bc437987e90fd61f6c36b87110ee21cac13882810e9a3a9c71d8bbb23663aa49298d510b2e0ef48cd8ea48e9b23ac045817b06be060c375c0030a9b019403b428184e223ac045806504d20ea41408ea71c76396c0398419012a165c3a6428184e223ac045806504d20ea406086f70f2a1f0c37a87c10f2605ec1408e511c8638bc13b80731c9a09b435386eb0a990a0613888eb0116019413483a90182285c04a826d111e03442cb8e17082e00d41404a1784e209a413281e502f61a5c34a8e6904ee36c435383b5157e3792447c0950e9909c6475808b00ca09a41d480c10de61f6c39586f10fd61cd438886ef0fd21b5c13283ff04e2223c1af8e3b1c262eea447c64b0ca217040bd808b0d2e1a545db8bb9110a060c0c08bb5002603d40c985ff04e6364460d828900be35ac3afc0e9014d09c613483a911d6022c03282711c76396c5dd80950b361d366c783a783d60a02138c17b04d2192c32883ff0b8223ac04580650752030437a87c10f261a5c34a82711ca209dc9278e4c84e305ec134864b0ca20ffc2e088eb011601941d480c10de61f6c39586ef0fd21cf413283a7012a09b406482710c3a0b4c0fd8281060a07ac11342718c9619441ff85c102f61a5c34a874d0b3609c43af474d82f60ffc045806501821bc43f587710dde1fa436b86971836465c76d83bf111d0e9e1ff86970d2a39a4921859b176a0e0c668426991d60794045869504d24ccc1d38e3b03ea26bc3a643a78116019406086f10fd61cd4388826502f61a5c34a835f177222140c181810026064c1398289050a285c03280c10de61f6c39586ef0fd21cf434a9209135e0e04978426991d609a41d38ea70a8e396a1d3c8eb04d2099404580650536030437987db0e560e9c94b8e2f0c52022c03280c10de21fac3b8817b0d2a185c30880c9135e122c00b8a9c91d706f40d98dee84d309a40f2933304ca05ec04580650d2e030437887eb0e221cd44758e3b06be22140c181810026064c1398289050a285e6a38a171c1123ae37987db0e56019434a8839a4aa494a134c26502f6022c03286970d2a04fc8fc8e5b037a030441c86f1083e1fac72e87110ee218a48cb92250c2e09a4064888f886a1056224848a84cb079413280b9257609960f2808b00ca39c40de88eb1d0e0aa406086f50dee1f043ca87930f86099473c80731ce23a1c15481bd02f609dc74184150d4e39542a6826d0dd7158c064848d0c3a18242cb841884cb079473881bd011601944758e870552030437887eb0ee205ec04386970d2a223c9828e5504ca105421086eb182a39fa447c277111d23ae34a8d3903ca39c40de817b011601944498e3301821bc43f587110e6a23ac73c85471caa4c1c71f48eb83ca39c40de817b011604fc72a930704ca060c0c08421083e03c407a80f7032639fc73a8d7f1b4a056c02f84b90265239634b9288874f1a5415b85470c36165c1d3427184e23332447c3ff0c9619442e086970d2a39c47198e871d061a9c2cd8cd084cb022c03281e52666030437887eb0e221bbc3f486d704ca05ec9838183000601e241cc08b00ca030437987db0e561bc43f587110dde1fa439e86d702f61a547178e5b24a201ec2cb8003000a18440c182270c3a0de4169475f8d2e1a5466b8cd30bfe333a20ace710c0a3a1a1c4d2cb053e38ca0f2c17b010e1a5c34a82c1071201c498282ad03ca10548fe875f177603bc06a88eb0c0623923afd32d1d59105615683ff0dca3ac436d41e587120ab40438ecd07120ab49828071058205ec0b980870d361a5c34a84150ebe0e7c1d183a5060a0c848fe81e5111e03bc37280d5012223940d585db107237ec0cb8d60911f021c6f28da101de03dc06a92e70122065c6a4475f882a0e24156930500e20b040bd808723fa32bc75a888f0ebd32be5dd80ef0dca3b2406a488f8d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x30437987db0ec62f3c1dc83c71b9e107c20584d50ac2376213bc0ad00ca496c6e492491bb6038423d80c10dde1fa436b8bcf078e30646e7417b8d2e02b404386950dca0794449869702ea46cc21580ad02f623946e98e4301c2496c47d417b83ca05d434b8097010e486c449807b085602b40328ddb1b923714908847b01c22f3c1e38dcf083e4944367800f045101ee34b91b3015a021c03286951b5a2f3c01983c723d6373c6e48dd31b8a371c020841f01c201ec36b87e90e4e20e20bac0ad058605ec0ba9305111e496c3b8817b02ea4c1444786970126021c0c880ff03ca060460e80650d2a09dc6c68e61007a023490680c1265a158476b427782f605d4982888f0d2e024c043819101fe07940c08c1d00ca1a540478277018211d423b920684ef02b4161930500ca1bbc3f486d704ee176c66a8d7a84ef1bbc3f486d700ca33546c84175815a021c34b86950dca07940bd8175075209dc0c0925b11f205ec1d481e502ea09dc96d86970126021c0c880f124b61c243a64277815a021c6ed888f1b9237546e98dc5011e11dc47080e1012a02b403280c10dde1bcc3f487db0dae1cac13b8d9306120e9c113427781c202b413b80fd11ea35c213bc073012a02b4032819900ee370c01c804103fa00dc1e28dce82eb05ec0f280ad058605d4982888f24b606043b88c1d04ee1112223c3ab03c1111644786970126021c0c880f124b60ffc36d80ad05860194223808f01821bcc3ed87070a8e11142ed8df30285111603284451ccd151e3af8dbe888f01947308db71dae023426a88a683af39ec72a85db1d0d05d64748697010e1a542b0817b07520794223809324b6060434b8087032203c41ff86db00ca05d406086f30fb61c1c0eb817b03ca0ea4223925b0caa192c19792db0a8d05d632583ff0ca217040478edb1b6e3b5c0ba84d511a9151e223925b03020ffc36d80650c06152444a808d1c3d111e1ff86db015a376c6ea8dc5088e06dc6e044478b36023c0568dc901c201946c781ed1b86095c6e5417b9c9223a404386970d2a15840f2844702f6496c0c0895f056e224c03285471c5e4cfc726808d0d8649722a3c1e5088e05ec049925b010e060434b8191004a257c15b80331126151c47d841711d607d404680650b2e26bc92984750e5e36f43ca830924f9257e44986950c3616ac72188e911f72f4c6da454797a636820bdc893015a021c34b86951baa37142b080ad1ba6151c6e381f5011e372407080650d2a05ec6ec8d79135e2aa2223ce49088e496c47481e50302224c95782b70c0623e672288eb97a636da474c0ad010e238634b86950dcb15840bd4603877e11cc04788930d2e024c043819101e2496c03280c10dde1bc437987e90fd61f6c36b86c10e0e1cac30186e503af367c0eb81428dcb1a5c0498087032203fc078925b00ca07d400c803d1ade0c2490446038d2e024c043819101fe35ec47a8e2e888f02b46ea8e4903ca02b46e480870d2e1a542b080ad1b8a4abc15b8dc703ea11cc047829b01c2019434a817b24c10a06999922f1ca9079605682c3010e1a5c75882811b9a2eec0498191006607942ed92e083cb0a040f282ab1cb50a06758808705024c1415682cb0dc90a0605680870d2e180c140809723660b5e2238dd300660642140c6031d620ea404386970caa192c34a82d724b60b2c197856105011d360328dbf1cd239440e0830924421d32140c2ab24b602b4161869502f622543849297050239146db86a706122cb41358a488e131a5c0498087032203c492d80ad0586019404784770bb638bc6d0830902821c243e086f50182037c6f24895815a05ec34b8093010e0644078925b00ca39a4771874d011a4cb438487c10dea238406042d785ae223a301c0870d2e1a542b0864b1d6219441ff85c1075202b404380650d2e1a540bd86030856025c223803307720f1c8f58dcf1bb63764908841f08f61a9c20688fb0ec61f6c37980c101b248a469d46038c963ac432883ff0b820ea405682c3010e195434a86db112a496c165832f0556152404688e90bb605d476b8db70d4e180a474c6970126021c0c880f124b602b40bd8dbf1be6394418486bf11c3037c70248958c9619441ff85c1015a021c34a8ddb1b8a376444780ef0d4e166c04a82ab11f20352165c69b0d2e0b2a447c0ad1ae9220e04686be8f2736849738de48dcb02b416180871bb61b94967460389aa33022a4c64b0ca20ffc2e08e670c0615223a6c0651b7e1d347284771838236fc6db875f8bb636823a6c3090281180e734859b1c5d152634a8e691c5e3684353830916cd111626a81428597024c9168191004a03fc06a80e7035d099691e86d683cb02b404386971b9a396c049928f032105ee0e081c51b7a496c6ec40ad815a037c0708de902f602b406f8aa282f702b407080df1bd209940bd80ad01b2079434b82cb1aaa2eec91488e085971a5c04380ad01ae05ec132835f110a220c06a82d514aa0db45bb4265815a038494180ad01b2037c75d41e59d6202b40c0c0e1250502b60f280ad030202e20fdc065235d060695d80ad815a07940bd86970d2a06040fd826505960d7c5db8bb90c060ed4702842d87562dda165c0ad03f64cb434b92e317763abc8d9847b13e507ee72480ad010e1a5c34a81fb059609c62b08eae83f7021c91882710d2e) (ReplayFast.packedGroup 6 0x98467f417580aa4662043c08700f6479209ec35f05ad02b614880dd2405021e04380ad1126195432583b50506032c069813d1c8a39ec6fd80690756038c0bb8ed7039e0cbc6db830916360d7c90a413d8506034c06580ad010e04f40e7827f0caa192c19783b51126075c0ba8de31bca38146cb830904e105d60e981bd01160eac0718a470862151c03380c10dea1f043a7822b0bb605d4717422b837a3944734830906f5075e0eb9307263904f605683b5010e01ec09e8d131d0e08ac7414283815a0ed40438893037a022c34b86950506391473d8edb1bf601a41d580e302ee3b5c2ae81630e421f0437a8743018217ec70d41779bf63b6c0de808b0d2e1a5499686a70182301c5c186ef02ee1fa438d81e0850702b404386970d2a0b2c2b0813c82eb0c241ad8b1a82c7158c0f3413d815a0ed40438163050604f40ba8e510456393209ec13d1c0105d607283b502ea06f404580e300d2224c23b80c10dde1fa439e871b0756079c70d85630c3a12320bac0e300d2224c0de808b1dc64cb428580c102ea0b4437983050fb61cac12a822703da38b2141c07b0d2e1a546998d03233a34bc1d586a7180d058e1da869b03560a0c16f869b03560a0c1da86550c963814700850b142205d40e992c3065e01440b180fd066604c216fc3ab05be08ac6b3819706b6273a16fc6971dc635ac285819713cd0a0e03d8d331a060a0c69742cb876a01ec34b86951a263a1c1159292845301a4114422b8d2e195432586950a161a9c0ba81d3065e05744c8413f80f634cc6878d030bb60d7c75f4087827e021a09ec50b04c205d2043c0870d2a034c9564087815a021c09e408580da021209ece6106be39ec34b8695076a37ec1d585610d2e2ddc34a8b83027a3b5a043c0ad112606f404586970d2a0ed40438e2f1c66378c1af83ab01c621ec5be8b770862142c0608e4d0dde15743f485630e36079a043c6970d2a1584043417b8dea0302043c069015a0ed444981bd011605ec165822b06be0c8416f850b1c020eac0718b7d0862030437887eb0e221cd404382851c52095474e42df809e0ed432a864b05bd0c8602786550c963a0c28582df82ea074c197815d233108ae027809901da01b41da86550c9639546f2822b05a205d4197815d01090b2e34d81ab05960d7c19083890a16380416f8d6687131a5c5bb8a5507560a2469f43218d2e37a46a68e83032e142c4eb42cb8d2e39546a48de51cce065c1d5850b13cd05ee03d86971a1e344c681919d06be10b20bac6550c960c9c1d881d2815b05d406580d3015a3ac413f8d74815b02b40bd807b1a4e096c74a417b84e60ea434d86550c960b2c197817b26321cfc0d5825f011601ec34b8d0b19f634cc6818d0719e601a41848477008a065c06d89cb256e10bc4e3417b8caa192c165832f04e605ea16bc5db26390b2e1398175039e097c03d869b1a6646746978d030c0a343c39f81ab050747dc6794273997a05d2056c07b015905ee12f817a84e30d7c594417b80f6343c1af817a82eb05d404a82ab0506009c55d41e5a56a02820bdc07b1a1633ec8c78d3282eb05d4758817b1ae9060616a80d482f7097c03d86971a36349c699835f0bb62edc918919c82eb01ec687825b1cb102b612f8d1a810f09cc00981f5030639142858e4c80f71a540438175030201ec15c83a3064202b41658ec4815b01ec138817480f7021c34b80ad012e486c03d80ad815a05ec0ba81e5017107ee3e0870083cb05d404386970d2a0af41cf83a3074a0c142b086970126021c0c880f1245a064c92d818103ca4b9c0e18e0083cb365c0dc8dbc815b05ec0ba80ad1b8a372490980ad030202bc05d8175010e1a544478dc7057a0e7c1d183a5060a07ec30e8616830305d40c081e504e3392400541e583020b5c043817503ca06060c08097010e1a5c90d818100f705ec0ba80ad1b8a372414c807b017106060ba8181010e1a5415c83a3062a0e7c13883b705af021c0ba82b9059509c60ba8181010e079634a82b907460c540568dca830305d432a864b03ca09c492d818104ef4bcc98f83ad065509c606f80ad1b8107960ba80870d2e1954325869503ca0a541cf83a3074a0c14138809324b648b40c8832b032600c407883ad05060e243c9427182ea021c34a8295073e02b46e2829916d637220f2c175010e1a5c0f28093032200c413d817b02ea02e4138869703ca024c043819101e248b40c9817524b605ec34a82bd0c360e7c1d183a5060a1e4c3818473241e36da138c17503ca4b5434b8093010e06440788031245a064c92d817500ca1a541cf83a305060e941828793011a030437786f30fd21f6c38d870703c205046cb41e582f605d41bb80ad1baa37140f2847723f507960568dd5011e05d404380650d2a030490986f3111e371c3ed82bd0e5648ac1d1417b82ea02b404386550c961a54157839f07460eb4309832a82eb02b4043869702ea3734049819100664b840568175058605ec71d93051cb6176c7248bba82f702b40ba877f02f606d46f7417b83ca05d473880ad1b9a1a5c0498087032203fc6c3818111ea1b5c3f486ef0532023c0328695018211d4138417583ca02b404386970d2a05d40bd93050502392437286972366025c056808705ae1a5c04b808704ee486c056808700ca1a5c34a8dc91b2649246ed80e108f6)) (q (ReplayFast.packedGroup 6 0xd5a029c05301091f5e359839e8fab0af42fd47d188da02aa3e7c29724d609d23e2c6b3057a0e823e1c031020e0bf410f47c18b260fea3ddc7890a191ee607b81b30dce1ba493786c50282078418287b3874a0e623d8c0050f5b2adc2a647a981d211a405547a78b261e861e283fa8f3f027496882748f2f045427181428f2b248c2a643cb87960f2432e4793826e1e3e29b81aa8f0f0a643bfc0dd008a0a443bf432d86ca044a192c3250c9e0cb23c1d29b08191dfe0449278815b022405641e5811207923bdc0691b1d1de603488e28ee3036c95b476f80a20212367c06b0d9d1db60da925e8ed7023497c47638536386a3afc08f1aa11d760478a0e8eaf01ac926475388ea4812141c1b505051d460da8e0a8e9f06d4445474d8112463239fc29f13651cd603d919c80fb019403e407980ca01e20bec08b02f9089e0348226814302240504275811a09d20bfc08b02fd060e0458182881f01ac207440d80d6103204ec089013910de0478436881701ac205441380d6104a208c06b082108be034822e845b01a4116414780ce051a0a1c0670285051603381448283019c0a04435811e10d221cc08f0871027e044809e84f3023413c443b811e10ea397c7e30fa91cae3f187b08e4f1f8c3c347258fc61e9a391c7ed0ef51ae63ed86b88e431f6c39246ff8fb61bfa38bc7e924fd1ad63f486b48e231fa43dd470f8fd21dba384c7a10f3d1c1e3d0878e8e071e843c147018f421db237bc7cf0f711bd63e787b28de71f3c3b546f18f9e1ea235dc7f10d751bbe3f887ac8dcb1d4c3e246db8ea61e5a366c7530eb91b263ca87c28d8b1f0439046b78fd61ada361c7eb0ead1b063f587228c7f1f6431f46bd8fae18fa35dc7d10c7d006636480188d731b1400c46b78d82006235ac6bd003101de06f806500ed1a9e03488de8d2703dc033924685af06cc16b4601a5aa1802328c69523c109ee04a827a8c2703b424640ab812202aa17fc66505fd0c0633283008883025c220423980e208e213ec09504f9181634a86ba8c071a5435b45fb8d2a1ad22cac6950d7112fe33184be8a3f1a5c28f45218d2e1482291c6970a45147634b851c82ab01bc0aa40a9812202a2053c091014d053e037814e8a9319842ca44c58cc61312260c663098112f633184bc8987198c26142fd8cca0bf2181c66506050bee33282fa8a8f197c34945258126460a0c5c093031506260498188831f024c0c744458d2e149220cc0730831021e2158086886705649884431879a469a216c07b1a5d106e03d8d2a882f01ec69343ad80f6348a1d4c07b1a250e9e03d8d0a871301ec681437b80f633ea1adc07b19ed0d6603d8cf2865301ec68d4321857a035216fc5e70d4501de980807685af022c07a819502f90b4607e815180de0542165c46909150a0607088f482a701bc0a942778536038c1d582cc84e749d439a426d809e01b48f6425b8b260fe211fc0250066105a0e9c073083506463ca875082ef1c5c397408780921954325808724b609da09ec7530ef1021e12f822b04b6021c02482af0d2a0eb41cf81d100f61a5c8ce8c0306c62eda043c0492426021a060c7e90e1d021e12d807b1a1e176c7588d328093030474a80c11d16021c09e80c10456023c0b986550c96496c19482c30762074c2188049260a08fc1408177050239b46f681c100ce038c1d59263240505de047925b1b2e369416b83ab05a1012604380c1027a08ac12c8048827f022406e8291008a0272060c087027a030403d8d270492391412a8e2303da3aa4449925b1b6e019c18482270e4e1fa439e86550c960cbc73d817305860ed46fd80e307562c6c166826b25b63982060c261059501261da925b027e1954325832f0596023c0b982c31126074c2188433085e0b5c0e0804901a6031c0bb8de91bc6377c1848b5d26721cbc3ca86f70d9a030406e932301e609ca0bbc1c11126496c09f817725ae0b7c07183ab01821bbc3f48a190e36064c0f0417782ee09b40c883ab1a3e480a0c8cd4d1c1e3954146804503c9012692d813f11260b5c0498697032203c407f83211bc6377c6b9830903da0124113801923de1cba190c6970126064407f922d03260704449925b027e0b7c07183ab24650b7e09f8e331afe383c99081ed23ce0a0a16bd25b1b2e36946cd81b701c60eac901828525b63682165c07b1a36344c14d83b525b60b2a168d30500d6228c6da8b3b0a8d0b2e047925b00f6344c8f98cfb1a06019c0e083ab059633dc07982d1039634bc23a80c10dde1bcc3f487db0e361c1c0f3814102860c1429e81d285a301ec92d8cfb00ce023c34b8695245a064c0f087210f821bd406084750ac234ba165c07b1a1e344c96b8cf305120d64525428381e6050213fc09303962aea139c049003109c6019801f07f508ae03d8d16827b021c12f813c83af49ec750413f80ce01a46cf413d82e60b0c03d8d271d6234cc2ed92db1a1d021e03d8087027a33fc1248dca827b04f49608086827b04f41da8087260a1a5409f8e7b1bf639841d5835f17062df47248edb0bde17fc5bf85cb16f505de07180db1a9904fe043813d076a0934982807b1a26392409f413d810e01ec0eb808700f605dc1398087048a01ec699863500f64c14687835f0bb62f2c5e28243046a0ecc09e41d7848a346a0bbc2451a4d021e0438dcb00f6) (q (ReplayFast.packedGroup 6 0xcd48eb4d8d8d060e3c2ca487387be16123fcc53f0ff218ec31c85dd242e1aa23fcc53f0ff221ca6a6c3e11a7d221e3508885835606a402b80aa90ff15e46a685dc90eb0bbc08e830090e714fc286486989ee351a430c10f0605217e31183b0909345147c3841f229920c67ad90f5083e43da417d0e921f2176c87f47258e4a1f2a40bc3d90981204e4098817112221d4337868b109a0dd44188e05110e1f9c384887f109220bc44048499c0a159c44348179026205c2ea80c3091920be29d853d1c92221240bc82f09f2205a417ce1b1c02033406585470cf60e8c40b8d8d075d204e70d884910e620bc1b388130a8e217c430481389f2204a42fc0cd019619f433d885f0c360e8c43485ff070644f2417c82f1c2d21ce4178e2f1c2d19463408650908321cc08888409c9b043c2544e49812e024c29685209c5f38bc0658e4d0cf639442ad8e490bf5394604880930a5a06aa726ce1b019a032c1d183b29c93030c722c6290919390e317848c9c5f0d9c717484986ce2122417c367105d38fe2f586049c6718fc42cc703094d214e2f186a2905f2124417885310b238ba70fd01b202a065c7d7485b8a4e387a42cc66f1c0a216c277868d0fbe0b1442c482f902638cc048809306d220bc09181ac9c6714dc717c369105d386e7178e3306860d9442348598122024c0d581a70a5a043c70d88589c7719bc8c54e33909a38be1b3834306e221b2716c4771c531824364888c9c470e0c8c34e1f812e024c2a985209c37124c2544e1384d610bc70991189c2f0d9c4324e13a0ee0c248754793812200ac00e80930f26069a707c6a1035516962d2865c9c1715e42c34e09807601e497e874c9c0b024404985330355380601580cb02a9188e160862290ff13cc43f420b80b602aa104c2090416197221dc473077e104c938843a9bf701a40f686b49bef11dc1df859b082537ce07b88a69bdf023c23a87169bdb0a940e292a49bd303740718eea9bcb07240c44de38ce21aaa6efc63509151fbe3f787dc9bb715e48c54dd997ca0db454548bb8b1622c68c4868a915322c445483e1117522c61f183dd1161375e3108dd58da21f9260acc150815374e14c829d20691f3e2ed87ce9b9f142c21a4dcd80ba04da2dec5bd0471372e2ed84369b931c54374809e9b8f1eb437347eb80961faa6e2c095056a03526e1c0e10a991bf621184a50dfa01e26e0c0f301ee3e8a37ec6fd022936fe08591e89b7b1adc36c48a780ce229a6dbc061006d36d62bf86850cb909ce14b82cd04e64bba6d8c29703de0a1413a42cfa4ee0b3a6d6c1c7020a05526d2c1c9056a0e626d0c67f066e151a3fcc7070ff21e3437b85ef0bba18dc3544d9f81ce02aa6cdc26b0bde44726cbc38323b9364e15783a29b23013c0554d8fa5ba06a2573cae706e2298a6c6c25f02dd1f363e686aa934f36341b1836906ce269a6c6cd8d139e0db44d24d8d86de0dd45254d878aee161a6bfc6ef0f4535ee3f985770f4a161a6bcc7090ff135d629985729ae7048417e4d7182420d2417e4d6f8a5e12f209dc0ff031104d609d801f026935ae2f786aa9a3f1e2c68f4d67892e12f26b0c4f51a8d35761a985469aab0f340e94d51876e272c1d94d4d8b0a0ff639287b687eb0fd401183fc9a9303a405545498cb215226a3c529092e12fa69fc2c50f4a161431d84a69a77125c2614d39868a0c0a699c2dd075d34be10d83029a570fbc2a44d278cca1a8a691c7b50f92187a68fc7990acd346e16e83b69a2f1f7c34642df8cc20b7a689c7990f360b143f084a90c721a32687c4970a39342e3068cd09a0f183406a4d03825a0c0267fc123097d33ee10d82fa99ef11643514cf3869e0eda66bc16703512226047808d0bc1217642e8367111133561a1830299a71f843464cd1890a03522f0c5790bc11d9e0348767253e487c667d2a5199b003c1144cc1811e11dc38b4cbd8a72471c06a8cb3812206aa657c52b0a450e160ce809c83230a6c1d5888d03220e1260ec533035d306e020841f1833103460ac26500f1301e6019133084644aa601c41f084244b25e5c04f01512f161588bc38c5a18525ddc0930aa60354012818a9773071c0828188976f145c29248f5813a23d40f14bb5821606225d5c3ab036e01da5c1c33f02a92dde0e08309028106360c4818d021a14723e7c28503de1f3a5b5c1cd029d2d762b886a2967718b424645b98a0e156a2d9c5b30b72197259ac6630d452cb629b86a296530abc1704b238d0617ea1e8c3d1079e197255fc08d054248ea554c53d03c52a8e0f6819910ce089a54ec2eb05f5291e97e809e9433495c91c4a1788d61a8a508c6330d45283e06c89f3807615324f5c2a32549279e0e8839893af179435149cb855e074455d49c783a20c824d9c1330276040417d49af81fa05524c8c1cd00de0c824afc14f11f700cc8d348f983c6027c47ad2010e3923ae191831f0cb923a637f86e691cb073407e814e91c7228c24648e19826078a46fc6b30fe11e5e55b86ff24de1e5c03c479f81c60674021879e91ab14d425f479f85121e7a00cc14323520062451c62f0d45225607481a508d602a2449c3c5234d223e01a83f89117197c351487b89aa051a41cc71724711fc615e86188fdb0f6c08a47eb894a04523f4c1d10ab51f563ea83988fc71acc1d147db8a6a1a8a3ecc6650cbe) (ReplayFast.packedGroup 6 0x170e06280290036122c1fb83f90b8613dc7584dd381be11242348fbb199b065c8ee4599832e203a1e1c06d1e2a16641e18eaf1032140c78943c380da01bc78187bf0ade3c4a1e0c1b50ef507de0fc81f70d750c2e2cd82a7254a4a7c209801507860f0435f830b060e21c6344883f8d761f723dfc4cb103916660368f0500da3c54037816b0ade01b478a80fb019e3abc40288d10abe156c27d8409092e14a447784c30d4a01bc0368f03036a01c478380c500c61234244861d0c1611542348f171e223b9415380db1c5903ee06780c500e601c4037806d00c6158c3df8eaf0b3203ec7878f031e2a3c4c246848908923c140da84fb0ab614d42838497098611542348f111dca023c23983bf086a036c31a8ea9027a3c246e986f88fb701bc0368f03036a031424680711e0e01cc78780630c6a3aa47848f171ba6038c23d859b0fb6104c0088015114d1f6e3b2929f23524a94006814281f716642b191831d5e1efc039806d01f63e04721904d1f2916662b18ccc81f73abc43880fb018a12348c180c50912390c7cf40fb9d5e1efc062807100da03ec7ad848d1d5216647c340fb82ce03ec3df806d04ae3d4a3cdc68f105103ee3df8eaf01f621c42b4879b0fc201b43ed868f1052059c79c47db8f7e3abc4389183018a01b4694848d0912390c75487db107d41360b385050cc63afa07dc0c5091a460c757863501f641340b385050cc6471e25b88a2a09b083c038806d04c5409e14881e481f703142468e430912460c07d8f9f91ee3ad63318eb491ef009400d813702662296332919081f703143df848d1d523abc07d883f907e13cc27688c8907f01c40368f9f1ec616662cd85cb204d03ee037806d02de03142448eaf024614d41a780fb07b2166427987018d1e10a42cec7010fcd166641f81dd114903ee067806d097a125c2ad8f9d083a3e4207cc29900c64c2c74e86b70b3a166407c80fb0d761f74344882890c714648f447bf8f7e218c82688f6a33b022c3b8504d9d5e467247bd1c70842413447b51f7a4da1ca28fac2a517a523de76891c71d5e172c47b840911b545be754916ea38f218c75791c710e313cc27688c91052049c091887106e620fa8e3c7bf1d5e0314039848d1d5218d48ba9133209a435c039807122120384153806f212a034406781b50e9e20a45e98305069e0e648ad50539c861a8a813d04d11ed218e3df91831d5e0314829848d0912471c0398635207a409c82691f508d63ed41488862a3eb01cc6c588a2a3e7116c7da502780e6409a829d183083e40dc364504da37a1a3a81bc0290036198c33083fb1b111b260628489091a3aa475390530d9247bc82646c980e240bc2cd82a708f603142448449091a18740688027077e1b242ed827d206d47be22b88a2a3db00ec92e47bfa306031403987bf208636042468489083e4104753c4651145333675791c68f7f3abc062807300e201bc03680630f7e05bc41487fb09e6452484290fb2192107c0da848d0912037c8a0868f0c3a18a431a84550fba454c893914f230a11ec153859b077e38b45e98ea70d5a104a3dfceaf09f612e403680731d522124062848d0c6a187424480cf00e201bc03191e7227e450c87a9081218a11ec2cd855f054e037c0da86a50c121efc3728d59199a1be28f3c44900e601c40378063083e010487b9083218e449415380df036a153436b86d90dbe33049008745228e0b4c22d81dd013e3fe23e0c02900361f028f2cea70022104a8f0c115094613ea813c257204d477601d909f9b8e027a474c19d11d13f267e4909f03363f527e4c19d032a3f228edc5d107f1473e295850ea38f13cc27388daa38b3abc28151af83da3a728d1ceaf09f546760b38502a31f0efc21a47898b361822287c0cf004a46440c5432d8926129c3be87890a1e065419682d69db700a400d85d107f538a6038806d1ec6018c7cf8edb054e38a28c6c5290d45460e067806d0d2a1a5c2ae842ca25b44b4775819b1e5d44b60ce81951dd144ae014801b0bca163c1fc48e9813e23a408a51198bca1102315c2a705323e1c3158f70a1d736f403c4c19802e001460c5077808201e41f386c30db140d62bb8584a02b175446c4ee38052006c2c783fa844b066436b82250e2d306e1dd8c1a915f22bc27084ed115922be45784e311a13b6e039806d1f3e166c7ca481990422064273881c9daf01cc037806d1f3a3cb42658f969da303142464ecd80da3ce2764c22f1542051a762c697018a122472191ce9d7f12dc3514ebb818a12243ed8e43818a390a75ac5e50fb5205618488149d63209440c8409103915262a482fa9d5f0314756c5d509193aa60628e448a2b00a422b8515087d248e49181449d4f0a643b34e9d85321dea367c6cf04513a5632b865b04193a460e3815f029d3a2e1dd841d0815284e50484e914253a1e0f68e83854e08a2260c023005200bc01a917f098139fe34186028eef145c8f446c9886e181c36487769cf706ec07b814687ab0f5432e4e79818a030c1e3805f006d39d628c91b49ce30a7c1174e6d8356307407f91e897630f542204b578cda19bc5ab8bfd06c62ec23c6c6f70f192d5e5ab8e69871e399e19c83b29cc300a400d847f07f1397e03792869cbb1f7c3d285849cb7182c72ac6810bf5394625f84c51c9312641fc4e2f87c2386e2bc85849c2f)))) (q (q (ReplayFast.packedGroup 6 0x13cc80a88da8b333c9c79f84c90aca234216fd08309920b7a1e1c06f00da108484284d505bf05bc40e40fb8786166416f881101f6107c2108ee3118a107c2108ee311da01ec59a8f4b84ba4502771cee30ada45b2462c81101f60b7c46249f383ea1dea462c41f08422314476ced11d712316210841f00f60344062807100de018c01386a31cc2423c8818c0311460f04070829921a2122c8b581b5089211b4239827d1ffe23b489047c5853e23f207dc81105be01cc4f985990786231486b80df229203ec7a59165008215340378073212a435c0da80df00e2442406880cf018a018c01486d70dba1b140f181e703260e9412e913305321d3c1d5830522b60e843e28553177645d48528cc1032e45c48028f5788b610fa7a5c2df00e627cc2cc83c3102223147638f118ada01ec59a49f38b320b7c40880d100e601bc036842313e644fc0b78f1108fe209c40e84eb1052151c33e867b0c32209441585f52299398606284672256122a4f9c811084616641e182df118a27cc730856d00f601cc75988a29cc3174473049f39022108c2cc83c305be23142b680fb00e63d2c86789f304ba301a4f9c07300de422c0da80df1d6601c488080c5091601ec3a78305061245547ab83a503ce1a8c38f846d156e27cc7fe4f5780e601c488082991d660314245844900f603440678063004e1f148b486a3078211b48b1827d1ffa11dc88f88ed807623b27a5c0c5091616641e182df102223142b6807b1da2119c35148c989d6138c4644f1781c201cc03890db1fca00fc6e3c2911b8e1d32462c07b018a01cc8b98ecb0846459c71688c49e2b454412e913497a707045e94f078fde0e72771c029003612ec6e9c53107ed204616f807300de01b44088f811e463e0c0b787be902316641e182df1ba62044062848b1dc63c1c76880c5091644ac8cf4f11818a122c00d802923b53b8e2b68f071e2e228a416c01b1a9120462cc83c305be374c783806f00da3c4412b8f1710223cac7a18f531f1e06d4026825d1ef2038c416919e880f0a640f6829103ca028420386e71ab208a2416c07100da3d8c14c80731f2a11240688063004e0f042368f9904fa3bf42398f14902303ec1e1859905be374c7888f1704ae15b478380d100e601bc03680271e963c9c79f8f511f1606d4026825d1eea038c351846d04fa3be4771881111ea0d240c9882c9e9701bc036841d1e4a3cf40da825d1ee6038c8cf806d00e23d7414c8f4f089203440318027078211b47c6827d1dee11cc771804503c93c5e039806d1a52348420e8d1c9e2b3b8c0f24f118b320f0c16f8dd31e0e119c768919e9e0f033c918408780da021c1d4484380e201b414c82971ead20b6421837310593b8e14482911e953b46014801b0cc619841fd4dd380e601b47ce8f97083a3e446e98e2d8052006c23284bb07ed374e03680731f2e3e7420e8f91085a34b459ac0c5118b228c351846709150b7e2cc83c300da0b7c2b785711f0a3d1403688c504ba3dea462c06f00da3cb40da80e300da10b469680c50d92059c036842d1a5a23147c886a3089201b40388f65053201cc7cb80d100c6009c1e0846d1f3609f477f84731ede011c476c28903c9231625c88f709723b8a454c0250036199445448b79a4e009400d8b35026d22a63318136810f01c40368029179e021c20b481f8d22059c28042f9915222dc1ef88c485bf16641e182df083e0be433184f709ea14bc258807b09be15bc414881d0cda1a243ee878509b2125440f851d09a31a8c1e0c0c50c5e116424542f9883e01ec06280730ade15c48a58ecb02ce206c35188a307c2122c2f3882285bf16641e180fb0ade01ec014801b05be434c1e084b907f60be41fb43c182ce432a17cc5e711ed0b7e039806f004a006c06f82df22ce452c84b84b902ce06d409b813305f2064c47690e485bf037c26f807100de15c416f84f709ea12e440e87fb105242448a191050812101433684d10d121f740fb83c1053223be12e912e85bf01ec06880c5004a006c01382df1d7a450c0b3813711461a8c17c848b08da438c800881104fa0974148828d22210b7e03d802900360fec16f83f691db23840cc48c38bce464241dc56f228516662cc80fb107623bc437c5cb1da120ee20488d0902b107c0628071220645bc40a848c8b3303ec75788f1018a01cc41d8599118613c48d1916507c221bc476483b8052006c41d83fb018a21be2e8848c907712bc23280c5091a460c33188a28b3303ec1e188210246049c41d837310dd12be0628488878701b403983c31e1e362c82c806f06b60314257856f0ada415c0b584232096207427584e31052206c6b08f071c5a1662364c8a3091516660399017203a069c2cc8fb4895f03ec1e180c51d5e23c424684890ba2172c47688ef095e13ac46844af9d5e23c433586890fca1f743798785084a0f641f088c30a6a130c24791d911a10f0e1e1841f095e40dc036835b0d9120562cd85cb11dd12be1e1841f084212bc067807300e201bc036856d0ade413c819901302d63ac46e98d47097e158432686570cb617043599049065e2052783c0cf018a00940c58c1d1c5b228c1654dd38052006c3b9c5c707f512be81b806d06b6417c8288571203e037c2e1844908ce11546e9905d203211cc1df850f0a0e147421a84af0ee61f0455b81992051) (ReplayFast.packedGroup 6 0x2152454c06d00c6210c37c8de901b63bca421c2991085222623c87690826165c40245e3818a122c2f182f8903f03ec39a82df03ee12dc35147358a76033c037806d0052009434b837b179e47ac26a8735119912de0368025003619943318cf502ce04da07ccdd50c3d021e16f869101b6022416f834d03ee134c07d81b9080e11e426f806d010e3c340b3825704ba3d3c7b981ed008a3a7420180f8810f03ec16f834d03ee134c12b80db011206e420384d508f20344036802704ba207c7848d11010e3d340b384b703da1a8c402859704fa1dec421c29f1ed1207e1dd80db011211e40dc856301a201b403182990df21da436d84130a9e165c2cd86a510aa0a447aa86198c521862402c0c50d321a7435088a30916179c2eb4407818a01bc036806306f633e47928ee7008e036c2b888a30916095c12e84491e3a101c79044d383ee0d3416f80fb00e601c4037806d1ebe3d6c78f8f5d08f2070c2b88f35074f01b40388d09074e03440628063004e1a8c451848b04ae0974224846d1e923d6413e8eef009a038c421902683ef0b7c062807300e201ec0fb84d321ee40c472081670d2212dc35188a30916095c12e844908da3c5c87844d383ee01ec16f8073103e134c2b888051d1e1a8a402c57100f601cc4028d8b0d45201603d8167116d134e0fb807b05be134c4028073203a0c2e0b3830a900b07dc03990c689a70314246861d0912207c269804103ee0b7c07d807300c6037c0dc88891d5218d42a6914d23ce1b5c23e82a7100a1c5a444c1b901be0314244807300c6222445f8ea920b611f42a686d71bde1c5c82a808923e52226062848900f6059c45486ea90df0c243a7482591c2153225bc025003612dc09985330a09207e0fb8825103e07d40f680d100e6009c12b827d21b92096269804103ee03ec068807300de018c01390830782070c8a390c7011e11d406f827d222a0a7c92e481f85be1a44269804103ee137c07d80d1018a01cc037802704ba18bc1e0848b0bce09f42eb88030b2e207c83d90bf221a44c40e180df053e11d43bd481f81c20a64114880ba48a202636b854c900f0a4405048039016201c34787df0f6a222440446eb9d7e23da269c34d03ee01cc16f913f2096059c26f84250d2212d637988290fca1a3a1e1c2990ee10c2e06284b5091907de1e1841f01f611e41a682df018a01cc038806d00c607dc0e184d509a643d4185848d1d5218d442491230b3603848f28598861701c487a84d5038611e426f806308fe207486284f901be236440186eb11b60c2c6eb868e89a703ec16f834d083e0f0c0fb807109a6059c817825d0dd640ea269c0fb05be0d3420f83c303ee133626a881c896b22a434891c70a0907de23c84df00e201bc840901120e21a440b387fb105212d4413868f0fca1f7483386d101be06e47588597103a134c26681f71d3a189225ac16700de01c4838847f0c52424c2cd886f10490f0e07d82df069a107c1e1881f096a1a4428084b7115201ec450c0c50d91207e07d82df069a107c1e1816709690f0e037901109aa0f0a25ac41f069a03ec062807100de420487a848b0dd618d489143c388f20314038806f00c64044817848b038618d4416903b1f6602242cc435b8ae2228a1a6c01b00520d341fc858f05be01b41fb84b906b612d41e1434d869a0b7c45084b9103d2316037806d0372070c78d48a181f6228416f834d118a13541ec84df0d22232421486f30fca1a3c46d48c9869a03ec45088c509aa070c23c825d119211a403880631f523eb422a8fb7011e1662464c479089223140e1825d09aa01c4031808901b2115412b88d12056408c4648199044a248a468c0d90076022403880630b32153481086d90522480405048c980c640fc811875304ca0662462c44900de11a47d090090372231412e900e918b01bc0368f0301b200ec038900d00c6101c12b900a917f01c403990310532097481e48af8bea167a450c2df115e15c4039806d075a2282457c06d00e60eb4062848908ca22821a6ced1069a3984036822b0d45228673083c39da21a8a1a6c2df0052006c25a846507ed0b7e062802900360b7c1a683c3114211941fb852f09112286039806d106f106c7c08423227d106e210841d1efd0f0e1a682df00e601b48228f83229238b420f9140869b0b7c014802500360f0c29885330a5e0fdc1a6841b02720d24099434d804a006c41b813902660d3446488bf09e2236a41bc07300da20dc7878423209520de210841d1e190f0e16f80c500de01b424484650786106c0b58818883701cc0368f1320ae107c82743c385be1a6c35080c509121a7c762850f08d614e429a8465089203ec037806d004a006c47b8139069a0d1420d83c3106e1354795841f211d20de46888bf106e236c4508d1303ba15aa20dc8af119222fa1e1c07300da3e5486b9005214a037c66642df883603ec16f88c500f60314039848d07863dbc76388a29edf0f0c062848d00f6107c47688a28dd711e403181c309aa200c2ccc0e105321c5c45386d70dd50f0e40c881109ce13ac1aa88f085bf106c03980fb05be0f0c8a442df80e603ec037806d08420b7a20dc0fb1ede106c2cc84c710211666039806f00da166220dc06d1a52106c8294f6f918a03ea7b2c0731dc701b459ac3ad0d45231629d85729023031424688d10c3a)) (q (ReplayFast.packedGroup 6 0x1efc47142238086022407981b50fb6036c37386e324de1ae438b82230281225606284890f7f01b4037883b1e4603ec043810f02d21efc40e8f8309aa15bc7c248499cc203142348489096f12dc351483b9076037c07090bb1076037c06c80fb083e031431a848b1fa211a4862483b810e00f42a6883b0dae495c36c8087007a03ec210810f00e201bc036806302d21fec44a90c9210a43ec41e8283036a03cc8a78473077e212435b489580da021c087806f02d23b4436c920101f600f421080c51cc222fc2448821089211a446488950a763abc8de879a919341943ed8fbe917f01b41158b5c912b01b4043810f00de05a43fd86d724ae03ec0798895219622de0e184d50285225604380f30dae495c36c803d01f601c40318751050606d420084d5080a1adc87e884984461c5a41dc6d724ae03ec20f8421010e01bc8a0908101e6212441d90c509aa1d42424c0fb083e01c487a86d7248a0344062807300da009c2468ea90c6a2124891859b053a23f413e9112907b00a400d883588aa465c416cd4707ed1bae14c80e117a503ee03986eb218e03ec12e90be87b707048fa40fb810e01cc37590c701f6033c01283db032620b40c48fc8905b021c07d86eb00e6431c1ed819311290f6e039806f20d203cc03890b705021b5c36c826f2402038401e8115094620b486783dd07b6027c7ea8257215e37ec04787ff08b64352416c0730052006c1fb844908d2027c7ea4077836a01da0eac1d50599209614082990d951ee60da80df10491bae3dc81b500de01cc0dc90970366418c6d9808700da0eb4087882d233e15bc2b686eb02d6207c0d7880e905b01bc0398db300da0eb406284891c861234401d1cf11451ee607d808701be00f406780c500e6009440184891c861234224882d116e22fc7b285350a7214ac232818b1f9220d43dc83e10ba220f23dcc0d1019e01cc0378ffd2116428c3ed80f30f721b9c8aa926f16ed22fe087807300de198434f8ed11b663acc6ad81af01e6067447483e1107922de0628e43091201cc234846b1eca198c32f8eb3084613ec763482d818a123424480fb00e601b41d6808700e239044168fe510ab11ac451482d80de01cc038907301e60314244844901be00f40ce87db11d21b9c251879723464422401c0fb010e037c01e87ad100520162b888548f5b1eb438f48038ac603ec06f81e30dd7033c0c9802500e6021c07d86eb1f92062c293819d00de3f0c07980711fca3fe406f803d105a39847fe8423200a1a4440283c104ae171c801854d1fba200c1de8dfb0dad20b60398d5b1dc51bae0ca819300e601b41d680cf018a009400d80a90a6211a4375818b105a3acc42a482d818a006c054845b0a6201cc03683ad084620b43238ec70ade1472416c0c5003602a429888548dd701cc03683ad1ba2215207dc07300da0eb4043806f1a423c9c07980fb0dd63e5479f81b5028649bc38f882d0ae222fc06d88b6917f15c42b1806d00e601bc79381b51a420eb40f1819d116d20b6036807300de3c9c04380fb1e7e06d407981430e0a01b40398f3f018a1224246882d117e010c0258ef908d23e2a45fc449240201b403987db1df22256062801b014d1f6e0ce87da905b01b40398d21075a14e4451481b811a07d435b481980861f6e06d809e8dd701b403784df021e18660b5881c8a9f010c0cd811489a71bfc38944b78052006c2978dd2861714c44eb42df833a23e207dc08700da01cc0378f2701f63cfc079810f018a0b7c24584490a620c2c7ca816b09c6206c26284691df20d6e021834d81b623a2185c08700da01cc7c0806d00e615bc7cb80c5091614c40378f27036a01c47af8d21075a09747ba80e310aa1a8c77c804310590b7e043806d00e603ec69083ad021e0d6c23f806d00e601bc793801b1f2a05ac26484eb09c63e5c414881b0ada173c72840fb80da01cc7c081f71f2a03142448e4301f613ec29a8d21166903ee1aa80fa83ef139c2758eaf11e103ee039806d10323e5427e8d21075a3aea043c0c500e601b407d82df03ee021c2448e43069a12dc1858f0f00e601b40b383ad0dd50c2e39a806f00da0c2c7818f0509aa1f6a1a6c087018a12340fb834d01f601cc038806f00da018c00d822b1a2a3c2c7c08f5b1e463dfc23c81c309aa0eec754863510923dc42cd84130ed2186477a88951145021e0fb82df01f601cc03684d3010e153c79f806d117e097479b48bf8d221cd42b884b70d4618ae14c806d00de3c6c462847900c6207c40283c11bd2165c7a087670ea51866044829901ba1be22a7c08703ee3b32043c4d30ac607dc1a682df01f601cc03681b9010e08ac68a8f811efe11e41dd85710a9e186442a8ef48c331bb4062806d00c6009404480db008e1be431582a509163df4224809f0326065c6f28f308a9f01b40398f8100de3c8c26a847901a21da436d84130a9e165c2cd86a50c323e1a043c4d303ee0d3416f80fb096e15c4043807300da3e2c45f8ef9008e036c1d681b9114620b435148bf80da01cc1d68854916f3be442ac81f0d4520b606880c500e601b403180270916112422c827d1f263dac23a829f03ca0a241468f75049e3d4240fc46d1059021e16f80fb069a07dc2b8881f0e6a134c25b81b901a2031403680271146095c12e848b08da09f4203808709aa3bcc7788eed050a) (q (ReplayFast.packedGroup 6 0x116c22481b501e601b403183bb00963abc14080bf016611ec0f892010fb63aa47804281818a122422d806d050233c41e04281818a122422481b500e201b4031819d01b6088c1408f59053a3aa47b342f986b218240148bcf01e6158c2b784f70c560eec025861905f219842f18b5c8c3306d4036844908b61864059847905be3bfa30cc07100da018c30c8f5904463bca30cc1b501e601c403680e305be3bbc30c8efe8c5706d4038806d1eba3dcc7c8829901c6135423c88a68c1301b468083c1878200a45e780c516ba12248f7848c874f03ec0bd807b06b2225404380f301a201c40368063004e0e9c7a08f611f1a3ddc0da83bb0096038c14c81f1103609f47b64515836a038c45343a781f6106c20b817b00f60d6444a8087018a14541d384891c8611c429a8eaf09f605ea1d3c41706b201b42b8856f09ee13e41d381b503863d121d3c6090d460efc23980d100e201b401388a1089209f438683a71e6a3cdc3158f44874f11cc1d383bf08e601b4031822311523bfc26a88888e1b01c403680631eba3cf41118ef68c1301b434e86611a3a11c417c451588e603cc038806d0a2a18242b788051a5a34046848d110c33070c26a80e30532229a304c0c5091212347218eaf09f6198c40145158a2a01c4036856f100a34b46808d091a2233f40e184d501c60a646f94515818a1224721846b0d46134633184cd8cbe13ea20bc0d1019e4afc024435980da00a40478359179e105a1acc359011e01b4266846b08b611b469286a2899b031403684890ffe13dc402880107ba34721acc08b011e02240368cf106b23ba477d851509a107c638281f1261510161828da4850303cc38b86fb23c107c6202814281770344062834f05c101ee0bd841b01f6021c03d841f03e202ec284828104ba42f2140c07100f6142485a8df101e6031414086d724ae22dc869856f03e7122442a848c817707c407d841f010e00f40bd841b00e202ec85a8fcd04ae0fdc06c90a7089209746e390b08177106c12e81f102f6106c07d808703e602ec06c80e11f9d02ee1fb84550892133405d43f7818a00a400d848909ee0fda05dc03d01e6018c7e780bb04ae42a2266c03d01e60a0436b84031fae095c04783bf1bf63f2a201c0f305021b5c92b8b770db2480401e8063004a02ec04f81930336095c8558de5213507ce0f880fb083e021c01e841b01e6018c7e980d90176095c85641f181f6107c043803d02f6031403180df036a07c42b88489091a1124232846b0c32133431a86091fdd07c607d841f010e01ec0bd841b018a018c0f884cd03e612342018635018a14242468e731145100e062848d00c6133420f87510c6a100c7f74609833a47720f9c1b501be00f407980290036158c2b784f70e1a18241fb844905be07cc45b825d1fe518260da80f30c1249bc38f81e3033a09747f7470d81be01ec28487950c1322dc47745099da221220f8c0df01f6107c043803d00f605ec07980710c1215bc27b84f903e207cc45b8e4b109244120f9c0df0f2907c60bd856f0ac606d404380f301f601c40f88fe3220a067450c88b683e305ec2b78563036a137c04380f301f601c4031802900360fdc22484550e221f0416f8fe71fd23f6c23983bf09aa22dc46d87050e1a1a3c93686b70ed21f7c21a81f303e21d4c284866b0fa518260da80df007a18243a88618865b1f6c4748473077e1b9c37186ff24de030438788b7065a10d23a8c0c51da2123403d88a28e2302240478fe68c3303142448449091a01c40318fe31d5218d404487db220e43bc371847b053a1c5a304c0c5091a122403d807108d238f445145698a0e10d2266c1b501be03cc14082990dae2adc92b92450ea210242028cce8807037c01e854d033a06d406f803d0db21b7490086c5013a0db40f040bb811207b405d8199080236f205dc1ed011203640cc86d724ae49146fd8143080602ec114417b810e043c037806d02d62074043817b01f601b4087806f02d61fec20f842100e2018c20284cd22063d2c8688c0301be06d441244cd81f615a404380f302f601b4087806f02d613343048421083e23b4788460981f6108420f88ed00f6021c087916d107a212407d8087007a108420d80712216401c8bb8f1501120efc14086d71bf6095c87345698ad2021c087806f00da3abc0b588288ad303ec0bd8421083e23b403d80c5091212342b48ea7102915a6062848d0c3a021c0bd80fb083e108407980710c6a15a4601910322de0a0414c847b0b361b5c92b8711116e2ddc78386088ad303ec0bd84210d1e1f9c38480c509121124246841f11da021c03d810f019e01c403188491db6351c2ad861908021354202910b200e088c2b446198c32021a0bdc08702f603ec2658619821e01bc036861882f7021c07d810f00de01b40b5817b080a20720bdc06d010e043c037816b0ff63d0c0388f63083603ec3df830506123e240da807100da3d8c07980cf018a018c12e8f790532038c0bd88a70d8a135476b883b091a3aa42af861d0d4a38a241dc0d1019e0314036856303ce078c1d28193032a0e845dd8f328f7f1fec0da806d01e6018c41d926901c61efa44ac25d083520ee038806d1ec60a643dfc25d1ef11ae627b881c883701b441d80fb0d72106c7c1808700de043c0b487bf23891ae6036883b1a2a08ac062889508ca) (ReplayFast.packedGroup 6 0xd945b84825803622ca3f7c3650fdd208e0198023026d208656d836315d9207e0b981aa80c715f43358062903b1c0c3d5481b8d02170240cc1c7020a062a40ac37306d627a2408c9c306de2bc2407c7df0d15201e3ef868e900b19c42fa86a8900717bc2ff8c7090030d4c1d947ff8bde17fc64e47fb822224523fcc4e909e630ca3f7c36b17011f6e203816e8fa34bb457747c38fde1a323e0c4090b3d1efe2f786d48f1317d46f143fd87fa161a3b1c7890ec51ef633d85948f3f13b427784e118a11e563ca879b86ca0dcc4e94795937e0da456a478986d60dcc1b289ce8eef0adc30b47738cd219bc56647638ec61dc61b7836313711dae27684ef15f91d8e4dd8369159d1d7e574836315a11d762998e6c8eaf19d46cb425b80c2096a3a9c0db11e91d460de8abe8e9b03f43e140bb81b602ea39ac671115d1c460348dec8e1b037c0f14701852e1e7a367c0ed0edd0dee336837a86430244190454f81ea153a35cc045100d1ad62f787f88c5703bc6ef438580860e1230cc2a10ed5182e07187628bef11dc3af45e388e61d722e1c2a30ead16f602187da8b730414748457b857616f2287c3431a5d142607487d08507019c141442d81b21d321d6c0cf00da01cc1d686970d2a1cd42b0842c821b072c08644db8242385a26bc1cb176d12de2cd83f6896b0adc06a44a7894e0d941b8884a895f189416083b6894f21141b3886a88370e3c73f4007800e00040088c14882f196c19544158776103a203c153135e05c2201c28504ed100615b861487ef306436743c383ea39c21e0c36506c624c21c4ca0d06d22eca1bdc4e50922136a1acc52f097d0d363928620821b04343bb432180da0394190414595420512196c15f04d90a060f682a5044d088e0728bca83ef125c28f41f38b0200da0bdc5ab03a505361cf8b23073103ee082814c81a300f46e140c580b6029a043c055010901c633585771cba1a2a031c83f0d15009e2cd8e8280370314038806f00da021c07d841b00360dec0138063084200f420f9075211e142412e8fc520fa036406884891d52112484c859b04ae41b440385f71d0d0346013801b01f6021c03780630842107c847806d06f614247e2810f02d641ac0ce8c1d101d018e037806d06f633e4795841d1e4a398425b81f71021009e037806d003603ec11180271e360314244841f02f601bc2329066804f088c00d841b01f6021c013803d083e0a0425781f301a21124140806f00da0dec03880630d4214ac287846508ae41c47e09061211a09740448473078641e20f9c4af08d605ee20f828101a301bc036837b20a5009e11180c50912021c00d806f00da07cc7738043011201c478f8cf904460dec20d80fb01a2018c01384491c8605ec29584570a1e3ca478c84730ee2097413e884282f701b40378cf902f50b7e29c81ae83e7006c111806d00de33e41bd80c503e5088e00d80fb010e088c20f8281007a15c42b7856300de01b41bd80c50d462014730906721223f0406f81b90c5e105416f428180de3b446d7422380de01b400d837b083603ec67c8b5d0ade01bc0368f2d118a3c6c0388f1f1cc2207c203417b86f61a8a03dc5350985006e03d817b238a01ec0bd841b00361a44414401b80f6006c0bd84df01f6021c087807300e21a1c40e8eb10a02135426b852f09861a2432686570fca1f742e086d1230a17ac354882b0c16187c41340298bce198429891aa803701ec0bd84df08360f6434888290e0205ec20d869100f6140c00d80df010e00f40bd841b0d2201ec41487fb07b2137c07980fb00c600a435c8eb10802135c34487df0f4a15342e386d710461ad42bd8584805305ec20d869100f6140200dc02900360cb43b9817b08361a4403d83d909be088c25a8428844705ec04380fb0836088c038850904ba0a0435c856f0b86135422490b921823f6407084028503106c0bd807b0d22137c14091bb0f350cb603d8eb101f50be624984a68503137c2b58820844701b41c441f18c961a8a05dc04305bd01ee0bd8087083603ec03d828105f2105c05d802900360fec27b8223065a0fe422480f3019e01b403185091df63bac0478473077e0d640da8ef301c60a6428a81f109aa49b477f85b908690cb6038806d0a123bba111c01b00520fe422483fb094603cc038806d0086088c1a68f348447010c04c801b00520fe422480cf018a01b403182231e821234239861d065a097479b8de90bc6070c0dd81c11e8a3cbc79d855f0c321a9435987bd0f123d1a196c299054e3cdc3168f4681770f0420b8ed107b20fdc224846507de02ec02184df01e601c4036862b1e6a3d8406d832c8c570264036806304463cdc7a08de9053211cc2f181c31e8a15bc8d14619804a4804304c09f032637922f1c0630446010c04c808901e601b4012926903e20c249008f3b013e064c6f2912c8447010c04480f3036a036c11187da8783105c07980cf00e201b4031850907ee3bec7758eef0892023c23983bf036a0d6477980e3053214540f884d524da3bfc21a83a78ade16e21acc3f708ca3b4405dca1101750be614082f902f5088e373920124de07c40a180bf0802088a17cc45507ed0a0603d817b010e03cc07d80c500e201b4031889506b20e9c30481b505f21224224845b05023d747b98ef70532038c0ce8819240207c2140c0c50912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7de29481f69e3b43ec184913a99ff14dc67f48ad803622b226cc49109b13c6e1a7816e8c471b443114dd59baa1a2a78cc4d521f93c5e17186ba9e2b0b041d84209841209f2789c33505f93be634a88529a57179c695432183a20c823b8c36b0ee11ae606e86b8870b036c1c24dd38a5a374a6b3c5291acd0d0633f83411df108960348224832306dc0c847838b361e0c0134f11836a3a0a787c72d0dba3c362a6800504513c2633d85fb057a1ef2782cef107693c0e33185011d2d3c06340860f0c053bfe07783b69df72f143024ef989f2151a77bc2ef05f93bce1d98ef187260e4406a4eef89ee15ca776c53f23a13bae06986169967024c6594ee98122025c23840e581ca02aa771cee317e53b9e92086d89c2f13c44b54dcd89e2139462945bb8b7619725eec53302de15cc0e78cd0927f0df449f4a0d86d62f723fcc7f914190fce1f98e169993125c24d91e8996306bc0d580ff1b99307e02f813685e70bcc8f448c9919232c46644bd597aa307a59fc21d167d3b8e5f284e317fd3b360d781ab02323b3276dc2eb1b693b5e1b18a229a27344c27284f117b53b461f6849909853b3604980369d8b04840d74ebf9d7e443c7f8828d21c13afe75f828505223fb275fcfdf0512437a75dc38106fa28ea6e9c1871ba53ac62af85209d5f031c2444ea986ee461a753c1c7029d2f3e0e491e8875b0eb40d581af01262f3c07f92c500be01241e3803694af0dc41b28a5694730d9c1b28a389d0703cc0a14bcf806a00c49138bcf009139861958b6b064d1fe63fc84f31d052b167308ac497ab2f541bc8b6e9d23061428f4e8396862d1c2778b48967f46547268e8285e31a14178865c96572cac59f4e8382320bf2738c37d163923f648a88fc9cdb0cac084865c9cc333b41358bd49cbb046401b4e4d85da0bbc01b4e1787da385a178c2f11c991ea602d87a8955b2a2c55684ed153139460e7816e9c9b0bcc01b4e4392d213bc4b6459980d2166270bc12d1c2d38b687e8f852252421c3a790ca967f2e041c18b3e996315046584e1790ea0c0417680369bf706140d44a199c2e37ec50c4e2982420c0a606c54517112d3e1be8381164128365068b4e97bb26fc5f28bf309da30324dfc9bf09e213bc5ee4e1798f632ac2768cde9bf713c42778c669be744ec89383ab2191255e1bc8956800f01ac0034ded96e60e0c5984b2b87020df45954de98a66222a080c1010206197233ac6690ce9378e296851c9bbf03fc0d54dd3893e147a6e8c5330d45371e4c2897909c626326e1c95b09ca25726dec49d0881334e66989829b6713c44bd4d97924213ac48e4d2f923e13944904d1f9a3e13c42728a7c9a3f2a4c2758a7a9917322c27884e51899322e61e84eb1915344e5ec84eb17dd321664284f109ca3112642cc8509d630d266dcdad02d5334e4bb84e31315333e2bc8872999b36b40d44cb78af21772656c3431a3532765d982fa992b17bc6eb91d4986f0f8c61b47c18bda1f025acc2c51c9919d6339867516b1321e1a883b698cb2aac6c34c3787c230c260cc3e307c2309260acd0b0bf50a2e2f6828a9807120406a4bd38a6e12fa0f9c57f03e52f2e1f584c2977717bc1454bb78bd617ea3e1c6690f8520a635688290fe92ece10a8219006d2dde1a78d1a87fb1c3c371428b87fa1f243d287b51c160a2c5844a4386e2290a438c66f10e12d8634491891c152cd63d282c51c162cd42544b4d86da24a23ddc7bb0f4523862ad87bc814b029416f482191c22082561cac31c15234629c88d0966b043c591c20f06012c4610782fa87fb15e43108287051e0ff4584458987b21622584c5790bbd22a61f0849311511e363c685dc894300d42504ab186da2ac2578c36d124d2bbe1e881d295db0f8c4544ae980ae04da566c5eb0a761c82565c10902a12afe1a28d728f8f09bc3b046ef8dde1f1a535c5ef0c3d222627784f112d91fbe3f788889433325c2798c42941b2d842768b48939f17bc8c349bf937e2fc23b5c76b15fa2c442768b088ed7273c3b584f315e9273e57c84f1160926fe2798bd88ff32d342788b468f3f273c3cf87f9137d27a64e7879f122a260a4e7ca0d13d2273a506cc87192a13ac61b49e989ca13c462349cf98ca138c65b49bf991e139c62049bb8cd219bc3358b66935f13a457b4987a5ee14f468f49378afa17b42ef49358cde19b45654923926e13a449a491589d213cc4b548fd92da13ac4c341ad812602440d648f78cde19b459948c58a6e231425e48f5855609f2478c3d7006d215e08a885703c5214e330885291df14f468f9178908b1a1442248ed9bae0e72474c5f50c3d23861b8836b14d5236633986aa91a3179444548278a7e209a466c3810d5922264448af09193151429f8cb6918b130c0918502917f13cc62448b38a8a32d22c0d1890d1108361188581041922c607191ae915f22c470d48a990b2386a450c3e11c5e216642c87aa8d5317fc33886a890e30b94438489587c634fa444c36d146d21ae2be85ff0f81212e2a0856690931a141954845846a09a2390c67b0bf50f5627289ac87a70f4c1ea42138e42084a421c059015120fe66d84e1197120f61f191b890770f34220482b8a6a115425e8499092e488a3e8d2eb0fa1205632986a29023205440848278a8232b23afc8270ebd20a63348cd2864b0ce4192482786d6) (ReplayFast.packedGroup 6 0x122a0fcc07d0cc625ea068caab0b0901f603e834f09be043c7a281708103097c1db407d80fa020406888cb0cc619841fd83c704c20ee4134865f0bae0964126825f0b2e384471a8e6b1d1e3a4c0f6829908e608a494d841281a301f4130807d04b2384474686610cc619942528c8916060844549407d90820e7c37082690cc2197c207807d0846175c2d885ab04ae09742cb8e3d1d8238647398e8710ce034203ec84104d21e0c03e86d7248a103c1cf86e10cc2197c33185d70b6216ac12b825d0b2e07e471e8e31094a30fc5ec82c714f507e6330865f0cc6202c114822d03f207b470c84a5188238ec61c480b854e0a64742440f90820e7c37082690f06198432f8fc700fa1b5c91e92450bae092c12b825d0b2e103c7208e1d1cee10560f68411853208a2207c4150822103c71e80bf002e08a2370c7830cc619841fa846908920f6437084211126202c6fa8d5b0db2220690085bc8dc3198c33083f508d21154224807d0dae1b6491e9201112622042de86e09103356c7938d5e873f2104134878311020e7a405c6610cc601f42a6842101b23acc3b88d5a873f198432f86631d1a175c1fa880b1d1e108403e86d708aa0e7a405c597119616ac2d8805b00c23a7c71a8d4f1c223a1c06c880a910321043318665094a108c57a836b17b1210644088411a2a34742528d0504d2198432f85d70b2e1e0c331833f049609746848d1100d20a640f682290e52480445688b919e20a4435c83df152d22e6074848b08b6349404783bd0d6e03cc07a8cf91b5a33f2456c663186521064408d0504d2198432f85d70b2e198c1fa84491a2a092c12e8d091a220a640f682290e521cc490087690d7233c402d88410f423482440c2571a2921063308663108210743b88d1c908319843318415081e34741dc83fa8f071984331803d0086012c68e8cf10ee311a41fa46e19bea3c9c6fc439fa47a3c9c749426996ee3f0c26f810f0d3e197c33286e104d2210458788db1f8a3e242b981cb19a109a61cf8fc3141a043c34f86410cc6199468988ad04d21e0c2ca86030aae341c0d6877084d322b43318d130dc20e7c7e186410c9222e419f82691f86137c744837d049a22045ee8ba09173198c6898b4f230e17ac45c46e1873e3f0c33186e1117217ac30687831182344c5a791869183197c33186651f7e3b8a45cc6610c82197c33186030b9611fc20c83f50f0622e47e38c50917322e425284f11d462d141c18b889173198c7e38c328f07197c3318cc51b9a3242370c6410c9208cc134439f9f86283433086630dc20cfc45685cb073e0ad415c82bd083238d474f8e8f08fe0fd43c1439f89be3dbc3308663073e3f0429d855301aa11fc46988c1119e22e43dd88d69f83137c7b7862902991b8626f8fc31ede1b8406683989edf1a7c0e885728dc3137c0878fc1141a190437089910bf60e6a370cfc31ede172c20c86e09edf11fc7b746e19f86198c7e48fc71866129475b8eb31d1a3c9c130825d0ed2347473986e101a13f26330866308fe0fd27e3cfc71d663a3421082611a393f1e20e84231d1e09846904fc58cbe198c647811114153f0e32f86630f3d3f060b5826102d91e0e72b87831d1928362428a0c907f199432f86630ed619845568211107e3262506c6650cbe198c3b58b771419232e33086630f412106087869f0cbe198c33281ad1082232a7dfc36b161d2e86331866515ae27540888ba095872b0c6b54f9f8bda187a596c663165939b6193832b039a39b40a74f9d9a7e345a447c021111d3e6e07081989f3314d41f784bc8eff0eac14d877e9ebf3d7c0cc4f978cc61a5c8c64f958e42272c8e54f938cda14f48df485781e606d442b4f918a4e14cc0c540e5809e03927c2c0591a911eee249857907c6161421787ba9ee738bc27885809edb017c25e4da99f0a3db47b946c18e52356436087411b51040e07f81030a3d3e3e29b84c29f1b0ccc54e4f8b8bea19c48e14f898d3e06a27c2c19d1ee53dfe152822c982f305c5bd8383167112de23d84b69ef7132c7884f779de216527bac53509893dce7e881951f8d3dbe0e78441006605523c1c41d077607d423d87829edb066c84e4dd59baa18927b5c03b01391eb601d87ac9ed303dc0a14f6781ee05fa0f4c7ad03d13d9601d87b89ec309741da4f5fa4ca0b327aec7ad03cd3d66077848a9eab00ec03c4f05890a3c127a8c66f0cda2d127a7c0c709153d1e00f8f469e9b28d47a5c36514bd3d260e581889e6b490438e458d8b1a3cd2139c1ef050a09ca7a3c03307f13d1612f8cf28ddb43dc18491388d9b1b343764ea7820a3a9a7a1c051026d3d0600f80849e7f1d9c20680118022005c3bd4f3d88fa159a79dc5270aa6147a79bc365149d3cd6030821e905313a44144335866a0e3c1d94f33825a475a76dc6651db53cc62a5817f24821e4242fc5f510bd1c9630f87250b093cbe6bd8d6a8fef1bd43fb47898f1235ec3104f158436348a6bdc3771e29217e6c38d7b0f4a0ddc3e4885e9af735ec3c44ea98662475a691c331153923b62f78ea9076a0b0447645dd9a461772796c50b21413cae01e80f5032a037c0bf8ee700f13a2e23c8e8a9e5303b403681d101a93c9e23983bf08153c9607a81b302fd3c8e2b281b90e191bf601e86fc90f7070c43d4f2181da15bc2444f1f81d2116c0548023087d)) (q (ReplayFast.packedGroup 6 0xeac7d2423d9d1209cc11e40eb9d12166c8d780ea802f00cc18a8e89048601a40828fa30116052c95280330b32469c7da859b002e1de41828c16848704141218fa2845f00cc12482d91f7a00ac012859901aa035c2da8fb1045e3ea40828fa30296166c23d839885b30b642da8fb10212041c69b8d350b4a478a1ccc24301161de479f830519f90b6601580250b32035406b85b51f6208bc7d48069020a3e8c0458109029600cc01886b31f7606fc28f8fb708ea37bc446873d243e09f47d588090d4e165c1828615073218741d282d905a63eb230cc3171f5d16d639687150b6a16dc0828fa3045e3ea40848107006234dc69a86190b2e16cc7da85bf0f6706f40a580f100660d7c4048751830611cc3a1c5070e73488c7db4619806616d42db81051f46022c0a581bd045e3ea4034802b004a166406a8743111a1ce4078803104fa3eac0fa875106ea186228fd223088214ac28f474383a63ed43a184731f6d1d0e30a848308811cb62da814b045e3ea42db802b004a16643a1872d00622aec7d28fad07560b4c30e86150b2e1f142dfc27d1f5516de012802b0b322eba2dac025005616645d78fbd0b6e08bc7d480330b6a166c2ddc1d31f6916de2cb8fbd0b6b04147d181bd045e3ea40a5803104fa3eac4048033062b11ec124d1a71f6908be4f98109020e00c469b8d35047208bc7da85b70b7e1972117c22f005600942cc80d501ae34d469b8109020e00c411c85b51f7a11ec03581051f46022c0a582431c2e4972121c1b31f49052e14a82491f7a00c40a582430b5a08e2121c14b04863eb414d8314849309240a545b58b6a16ea0a5c0251f5216640a542a7854e13542cd87b290cf037c03c4145861205147bf460ba43e0f0a2ccce7b1a0e3ea403481b10c163ec40e481d11f4a3e8c7dd80df011616647da88671f5e09744498fad1f660a64020925c90cf11f423a88668b33182c7d881c91f46022c7d280df03a23eec0e68fa11b82341c7d481b108f2135445b859923523eb436e81991d75182e0098eb11f423e9406f81c71f46022c0e78fbb0362031c1d58e9103ce158c2468d071f520a9403481b10c3a18a43058fbd17521cf2748ceb11f423e9406f81c71f46022c0e78fbb1a0e3ea4152806903621c6c36287171e1e11e42cb8e911f693ac66838fa906120a947d280df10de2a8c7584ebb84a63e9a758cfa704a63eb2748c4751aaa3eda744c0e11cf72d9c7724315862a3ec2738c24b1f51390e29784c2816711ec23b80b2845f08bc7724249853a0922121c2431f5d38ee70b93489c3f07340aa4e17807e08f2704c3bd086d09261238fac848b09141d7422f84923eba009cfad001f09747d7400d8382019c184800d254a1afc6ac8013045d0036006800f1d91350e14a82ad055e3ea47d881f506121ece1178aa11cf5095614b82850f663d7a11ecfaf047a3e9a075c2551f4d01b603680eb01a92d960db829b0e2d01be0b5806e90cf3edc7de85ab1aa905ae0b08fae82970a6414f8fad250a3eaa0a4c6b30ade157a059cd431f6901be0a4814b00de03b40b5406f829601bc1828fb91a6e34d45b28ee502e20c6418d83131f5202cc7da80bf87a2469a059c0b3017e1084239847b1f6e3ef404b80d5056e3eac0fa822710ce01fa6fccfaf06323ea26dbc3cb1b6d37d60aa8fa09b8711e46e18fba9b9b0adc2208bc9806a09f24f9c3191f5d0c5618a8fae901302344f946b180c234dc69a81b1037206dc0da81b31f763ec47d08fa30ade01bc04981050abe156c6d686b10a2e0c7c0ff8bc8800308b43bc92450002202200bc59b08f64a7c6ac840d002e009a39fc2850e7d370e2398fb7012e3ca26d4cee504ab09547d74d5f88623ed26a1c4311f6d341e1258fae99fb073460bc15317ab3ebc0aec15d02c23b942108fb897930f2c01b4bc1804e3ed25b3c2611f5d2d960ae8fae8b53166c1dd847b082516962d485a492fb12fc67f813a9113390c44484f312f92c9e17d91d700ba04ca53aca7506c62982567cbdd06ce0db45674b259b52387a53bcc1717920de45b34a4996ca30441bc8bc086fb0df459b838316f10df61c0837d1649259e60b838106fa2c9a4abc957147a292c1c18a7692af3aec524837914c5252649e895712cd24f649e894896572cac5ea4caf81be078261fc36314a11fee3fd898497eb14b47484bdd86d60dc41b28a4a87830f044a5836b125d2ea623e8716974303647044aa980be04e249fc1bb23521c543628143155205fa465c05b1195005600a840a927b24fc4a047fb8ff624f25c1c0e908d612225a7c3811ce12c3e5a88ba906f22fd2555c36d06de26a217fcbb305fd05f607b86e70dc61ba493780c10d8a1a4c6a1817c952f13e42ac4a0d806a0fea4bdc12d12f505ae0b88b8302d525ee29b81ac91b7124427284a890db0ccc8eb478f8122024c3c7484d8a6646aa423c84d108e0d9c436484d86ca0dc442648d99a5e0db46e1478d885e1e3428640cb8196025c0498eb091af461446c48d3819a032c4098398919f065c0f148c1806a00cc17a4589891e18ec2c48f8e917300cc24e8caf1e921472456c5811c35039e07380a890830f8c70d47838cc21914320865f0bae091c2e046e1a5fa10b2207c6610cbe08d42eb41f98b82175a03ec1f900fa385c207426584ca3c9a207c65f13150e7e22d826981d2) (q (ReplayFast.packedGroup 6 0x11ec11784210036202426a8fb91f563eec2b7848d0abe3714328415d8026341c7d4829916ce3b94744806500fe3ef42cd847b10ba0016002877a829711542454147853a4a92057c5ab0c2901fe7d78e71001e3eb47d78fa51d1218a42cc829904c2095c7728fa7007e07b45518199060a1b5c36f92450e8a08a403f80af0b2e3ec412a84011f5503ae04581931bca3e8a057c27706ea2eaa03fc2bd056e3ec47d5828704ed009e1e2817a804b47a47d14017837237ba006c3ab03cd001e01988fb1f6a009c7d1800708f211cc1218fba800f009c7d180171f42052c078802501d63eec03f8007047e09fc7d285151f59001e03f80071f5223ec7da80171f42052c0ae80af02c63ef42cd800d1f620ad47d587c50e621da46fb85a91f6e465c7d940af80fe001c7d480eb1f7623ec7da80171f4203c40578e891f5a05dc15882ab028e3ef47d5870b0b36182a0b1c07f000e3ea400b8fa1029603c415e82b71f623eac0e083091105057603f80071f5203ac7dd80271f46005c7d0814b01e214647db808f02ba058c7de82bd1f62070411d416382ba009c7d180eb1f7614647db850700fe001c7d488fb1f6a005c7d0814b0b36003421d8fb10bb60ad47d5415d80fe03ac7dd80171f4203c40578e891f5a05dc15882ab028e3ef47d5870524da064203fc0071f5203ac7dd88fb1f6a005c7d0859909963ee403f8e890b6e3eb42b7817705620aac2ad8fbd1f56166c1e191f7032101fe00b8fa10306092400b8fa102ba3ec447d8fb500ce052c9528ab700fe001c7d4814b0062202413d8faa80ff102403f8e7a82bb23ec7da80171f42001c7d4806702960c240b1823f254a2adc6ac824f08120a040ae8da91f4d093e0a580070ef23ea2124c0eb1f76009c7d180330491058e0758fbb004e3e8c01981630493023c121cfb70a32488a0b1c0071f52005c7d0806702964a946ac81631f7a0adc3538faa82c723ec7da814b0b3608b2003c0eb1f76001c1598fab05763ef4046814b055a3eb474480171f42019c15c8fb103821be409e81910e2e1c6c2cc8fa5075607040b1855a8323009c7d188fb1f6a141c28c85e31f6d060e0da8fa4800f03ac7dd85b7004e3e8c47d8fb5002e3e84033814b0066009401585991f4a03540da80ed1dca001c2658fb90ade156c28385191f6e023c1df930b269249b4020803f086a3ecc7d3844904b5001e0758fbb004e3e8c47d8fb5002e3e840a580f1114e001c047841f1f6e3ecc28c919681d703ac0a9cd071f5103ae0c88fad11f63ed40758fbd0b36054c2db818282a723ec7da80171f4203c415582af1f563ec4184815310f503ae0c88fad056203ac11fc031011a16fa075c1911f5a0ac42db80ea845f166c00841919d12060e00b8fa1038623ec7da84d5029600c4008859b1f7a03ac0468fab056e09f2075c0171f42052c0e188fb1f6a135407888a680231d9c0088412804f03ac0138fbd004a00ac2cc810985622aea075cfad1d12005c7d081bb0296022c03381830df21b6c6838fa902120c247d8830501d6009c7de85990fc63eec1d188fb1f6a005c7d084d5037600cc35285510a0e142c39c4183802e3e846838fa902120c247d883051f5a03ac0138fbd11f63ed42cc84790fc63eea084cfad01d6341c7d488fb1f6a005c7d081091f62060c6e18ee50e9e3e920c1cfad02123ec474480271f7a005c7d081bb011623ec7da814b01e2166435f84d509963eec0a48fb8821303ac6838fa9002e3e84012802b0b3203540768ee510de3e92075ce89004e3ef46838fa9002e3e840dd88fb1f6a052c0788033057a0adc7d88fab06120d7c08487510321009e6838fa9002e3e840dd88fb1f6a052c2cd847b004e03ac7d68e89047e0c241178fb081d7009c47d8fb51a0e3ea42cd80171f4206ec078859905560abc7d58fb103ea350c1af8309054e132c2e18fbb1f721ca492083a70305009e2db88fb1f6a11ec6838fa9002e3e840dd808b00ce052c446921f04863eb407580271dca0016002925c8487005c7d08d071f523ebc47d8fb508f606ec0a5808b00ce223490f859b049e3a1c7d3423f91f63ed423d80171f4206ec0a5808b1a0e3ea42cd8778847b15bc2ad4191802e3e84045806706be06447d2422f855e0ad47d68fab1d1220220bbc0171f4200940158599139603bc7d88ec306123ea20aec079000a089a0a9caa1078504263898d5903ea0c241134017806604242dd822f002e3ef41588fad05763ea403481051f460af47d882b71f560d7c0fa8e890486022c0a580f11f5e0984772815302ba01fc7d286d70dba1b7c1d587330e96030438b86c50e8a0b4c1c381e704f2060c23986b482a708bc00b8fbd05763ea40bb82b71f561a9c182859902a505de11780171f7a0aec7d48069020a3e8c15e8fb1056e3eac1af82b11f5a3a24121808b029603c401987291ab249043a892a4821308bc00b8fbd05763ea415b8fab03ea0ac47d68e89057a3ec40828fa30212041c0a58d371a6a165c2d98fb50f6605dc1144017845e005c7d682ab055a3eac7d4823d0e5208fc2cb87c4847f08f4394822f002e3eb41568fa905563eac0fa823f178108f60828fa3045e005c7d682af1f620aac7d5835f055a3ea40fa8243029603c401988f3248209e40c185db0e85005e00b8fa9020a3e8c11782b91f620acc7d5835f047a) (ReplayFast.packedGroup 6 0x32424548b39166337245cc53f0a7a314a45acaad064b0c94441c4f109de2a0243dc5531ca921be21885c090bb244c088893a904b0da41ba8a508e670dd4486410b834e06bc2968bce819f2ed408580cf0a561ccc726481d807a037c2a64809811a0a5c952455591fa25da192c325152915462aa85508fc70e3c19883b28faf196c24c849b1766340a3eac57710e5020e04182628f8b0e5478047b3817e17023d3cf990cae34aa3cbc6b924ee4aca3c3cb4f173104e601980230271070603087a6828b07040a242a583920a7a150c2a5054243a23b7cbb10a390df61be8a488ecf193c32486550cb608223a8c1071c3d063e16985228217042c0c746ad87061ab23a6c36517591d2e3a58ad706d227023a5c37306ca27523a1c66f0cd22d6a33ac6750cf22dba39ec8c919b11a960d986a48e7306cc795428180820a020a4c1d102911cce21e88b88e5b11cc8c745b58a5e16d2392c0ef16751c560b2876e8adb15b45c1400f81de003a385c53517951636100858c8dfb03647aa46f9898e3a2a372c1951e491b6e2948d0e8d9b071c90540c581d20312363c0f30f2d1b0600f874c887310e466946bf8a5a37ea35ac3c5079e130a358cc4518ba150462a41918a320642353c05d23a51a9606d88ce8ca304c409a805f1acd06ee0dd8f6887f30a247b5405b80b60f1c22f83f88c5b3d8c7a98efd0f0e3de230cc1c91b890ade15b923e859f0374167809c882f193420b460b8256046c0f945a58aee13942d246079646162a2f1c3e309de3e722e1c695165916962d291b88b7f19b427791be8b7717947cb45b7818e12322dac4f5097d16ce27b8cfe846708cc11a86148b53375c34540f981f21a222d2c81d0b09168e2978eee8b3328cc1b38ae08b03154c390455d80c2283410f45558aaa339c2ff8cea8aab17bc2fa8ce48aa333a467785ed19d9152e044806501b247b228fc1ed0522037402286c08a2b063429044b78aee20143fb873482f317d40bc4439887213ac6d9443992d213944b544058a6a12f2200c365144d0d7e874835f21e508e613182b904710cde19b8a9c87ef0da44d443f1868e0f0e17d864f0a8d0e66072816883e30e3c0f8438786ca2982192c32507320e1a1d3c2e90fa50e662708a7c870f29ec192c4ed09ce2a4a18dc04707ca1b3404f4315840a0bd217fc31505fe0c6c35981d1057a0e8c19c8efe863304ac25c88f0862b1acc18a83770bd60c6218ac5cd06290c6e15e81d10fad0c6600d8825230e22d218ac6b323c50c260da81e285ff1acc0e889c7012606ac702852d0ab90b661ba836914c10b4e0c4818f03961472003c477000d0aee010803102650ace15c89e6855b24444bf811112710a9e3408594853f1f542ca428786f20e0c5f3428388ea15942a5428188463c8c609886684ff03d437e427988ea373a13bc1ab00ae06a2139c0650532497212dc26b126d0916122832484ab0d242978127097e196c24c849b05fd093e02b80a88493232466f42438aaa2fd211fc5810b1508ee01a9302845f011c06d81971b9205fa113c1650d9d08961a48e28840715640e8865083eb0fc403d41f185d6348c19886c7076106660198023026106460e5855a830710242d141798aee1c920bbc29f101105ae077848c82c70f64456415d87f2016c0d7415389ca20f2059c64f0c9a02ca0a3c64103e103ae1b38ada816b33340b440b3825a0c041078f8f07b2162a03fc0e3028d01ce49e894907020e0c4a5406f833a1dfa012c30905062a847bf40138392069a007c2b10c5a0b82003c3bd1b95001622f820a8003054c7d78001053209747d64001816600047d081830026001c7d4800f000a035c5b38e3b1dc9003e0468fab040609ea003c01300023e845b38ee5000e01bc7d380730dba1b1400783a51f4a06d465780eb0ed9003e5b38ee50b3201bc7d381ed000a035c064801300e61b5c9228227060a003c7d682551f5608a40008fa1004a369411281bb1f4501ce0378fa716ce3b9401f800501ae1532037c2571f5d00960008fa1000a035c5b38ee5011a022c05a8fab1f46101499a401382a600047d08fb10382001406b8b6723ea3b92000c0070b3205546fc80011f6a05dc0098fad05322d9c77280011f6a001c2cc8155029e01bc00280d717aa0fda009c0070b32055400986191f61004e00280070b32055418280d716ce3b940098fa9054a2a8c75d4013800e16644f981548003001c2cc814f02d6001c2cc8155029e01bc182800501ae2d9c7728d371a6a03bc7d281711f5a0c6418b831b06263ea47d88aef053206dc2cb8000800b01fc0ae8fb50332058c7db8fbd02ba3ed42cc8073000a06446e28fab0bb6341c7d481f50166004c14c80070f8a1ca439888f324da1b9413c86070c3a122c22484390a0e05e4012400582c63edc047800502ba3ed40ccc5970831001605980131a0e3ea414c8b671dca3a24032800483233ec40db8fa482c705746af40b38166058a0bdc5ab08310576003859902f602f40ae814f00de05520bdc0070b3206441828df5030605ea0c8cd071f5205dc5b38ee500260a640bd8e8907ee107c7d984211f722a8c7d386b11f4905ee6838fa902ee004c14c8b671dca3a24003859902ba0554182800082ef166c0b1415d82ba058e03f8fbc82bb05742cb8b671dca004c6838fa91f420a647448599096e)))) (q (q (ReplayFast.packedGroup 6 0xf8c2578c4f107a1e0437890350b9a31c2257c8950f320f8c29d878d0b4a1e0437890350b9a3182250cc6918be312425084e106a6159c3ce86d1095d1cbe40787bb08361ef41c98d8d0e421f8433d82f901a2289c6ae835309be1cbc6178a8106d227b2540cc23092217ac6e98155076e0b0431087c9058a0d942548af3021e2a0c714472f8e5e313c3c68c468e5f1244576872f0f1a318a513c4fd19cd203e52482f8894313f425091a48fc31eec20d867b01a2154c2ca839310b616041a887cb803604241db472f95da31ca2d2c83d0ace311a20dc2f90b4a0be46748c3705f21f2c3dd87e10a761e7c1b383651502203c1c7841b0bd61cbc33687e315ed203e7a891be8fc31e7c6c6836718aa1f843378a3e8fc30d9c34487df147e2a1c2bc83a7092229f23e5c01b186e0344407852b0aa6216c3dd8481144e3ddc77887c90f96193433386050f6a1f8428e85eb0d1210ac65b8c8a944f006c240861f1de238fa407c80f10ff315417c480f890e30dc068886109be203c6178c7916ae125463c48618a4e2f52407c0d10f7630dc17c836706ca0da44078a8a90b314741cf8c1c901f154c40784df09ca35d44f8480f8aa636346698b4113da19bc6ba86890fca1b442578501068a2bca3ddccdf05f1178600d86811eed0be62f085d505f1178617c8b8f0bc22e523dbc01b0aa63c243de839318051e361f18d3f0f321f242b38acd0c3d178e1f185e30c6e18e442c858485f32e5c5c782f919b91cbe34486238fca188c1da42f986ba2e1c17c84911711125644a8d1681a303442ea84948e0f2ddc4f446f796ee253235ec36913f518fe1b28afc81a30344200cce91729034624a86bd01a207c61b3840081a3034424a8ce50d7a0d1c1d9839303e20fdc29c863e83e30d1c33d81f110260ecc1c88393234a13f4369c01b18051af62f08b8e8c7f2afc0908dbf035117865c98a4d051617345c84495892a3172286c5a5172d12566728c37092a14342d2c367151514366728c37092a0d9c53f836506ce289c3f1849306ce28fc174866f150e0fdc2bc83a70d761f7c3d186891c1634bc1078224892b2e5c5c5849305f20d76568837114990be63f18b1d0cde2e4c5e5834316c2218436942e780363342068c0d10baa1782068c5e101a230945c28c2105f22f5c2e582e7092630a46188c2b0aee19ac616835d0bd6106c31f8b4085cf0ba41738b410fc62bca1aec72f0f6e2c241358a7885f30d8c5c240d18bc20be428685cb1492306452480d1187a310461d866b092a106c5a182e906b9125661e8579085e17ac65b87b7092a1c1c3c640d181a231d42bc849307c6386c5d487a30cce1a0c35d82e91691034624985a515da2ea4272868301a2312a2d2c3e318de169462640d187c615dc33585a501a20ba45a2450d85f2305c2f085cb0a1a0f8c35e8be517c216945ed46bd86c60be2286cbdf05f317845c78b8717162e5c1f18493172610bc62b8b911cb62f2c29d82f9239214322f0ccaf0bc21bdc35e8c6a8e0f1cbc29d82e91b1a2d0a35ec5e10e0e1eec35e8c550ded1eee2f086f706ce2a1a383c5e114921bde5c98b8f170e2e2c35ec3e3085e1eec566887e8bc317846128c31170a30b46108c29092615e41b1836517ae2bcc3f18b410cde0e9c407463f85d2018a2f0cafb170e30d461e8c3918820d8c5ec836515ea1f8c5a182e90cde0d761ae8495892a30ca1aec579085e1af431f86f70e0e17841ae8510975310bc1f18ba895f72bec52483e319d6316c62c8e1b0f561c0c0a98c4499d7175c57d8a4906ce0f8c3408a87085e2ea63dd8ba910fd2bee5c98b8f17162e5c2498bcb15d912861a38afa806300c42504cd3912a201a62bc3e319a5306661a8c5b18ae30642d28c4495f70d9457d4ce986ce2a22673c67b2399339666e8cdf86ce0d8c5324cdd949a0db45b84cd980363bfc7794cd38b4a2e22666cbdf171d32be5c28c9d86ce29e2635c36714fd31765c38c5586ce29ea61bca49171d305e1b18bd897bf0d8c5ef49f5988230dc63549bd937a08444fa4c138a5213d45ea4bff83ba25b25fac5530bf52fce00d8c9c97ab154c2b94bcb971213945c34bc18082037c8754bb792da154c4bc484f803604a472e401b8036213a3e0c57d0f812ed601f807690fb367c0d7484f909e0d9c43e4bb1868a0eca5d7c5e70a62349a5d6c53b1ae92ea629d8bb6970712441d34b6789d23e4a59dc12d1a06196c7c74b23825a340c32d84be95c32b841804861841e2182570c65b06b12b6e2948d3a95773c748424aad825a3e3c32d82fc95470f840684aa18aee10242c28d7f0e6916a633785a88a4b125c2924a95869e3bfa541c25102d12986093834523fe34e2528c24103f10fde1b383f694930d9c5414767856a1d9a519c9d1141b0dd452649d994b20dd44ec4399835206bc6d683988be317c430f46a78a6e1312259c663020212cc35349f386ca2942441c8831559279e2fd83a293ab344c5ff84e317e5270e93680068e8719b43a149c18a5e13124bfd17f09852526035847b2541127e24f894892ef14cc0d44949893a00da49ec6030ac124de1a283ae8bbf17bc8b042858d161f7c3da85a9050a177a489c36906ca270a488c0c70192154c0a68604921b1b94773881c91f74c149098326896b025425a48f383922ed2478c0e100ca0a7423d925c919f) (ReplayFast.packedGroup 6 0x194c75a4213971a0fdc530896c82c7084c3c3835d1492133c0f8838323aa1f748c28eed0eae14ec3ef87230a6e04b40b18697092e0d9c36d8eb5098629e421583d90899058e3348c590af2058c1d344cfa3aa19a43ef8c630af20e9c0b183f786ca2be20b1c48f0a6e04b40b184c286bb27bc1ae421381a22e646368b4b18ee19bc2bc868d0fbe1e941d38575025a1fe42c44153861e02cc67287070166339418783f70b16084c5bb875701a225bc0a9852d06f1054e3ab91d50fba46143ef83790d2e054c4b686ad0c0d054e1628d270bca0d9c0a98a7a842702cc672830f0b1645f41bb8212861f339405985fd07ee162c286830f09be124a187d1d50fba1d1c3378a650f862534174830f12de32b44b9896b126615e426788708c0f0d9457b45fd99ca02cc1fb858b0dee2ddc21c87570a7614046ba458b81a22e64656857586ca2bfa1fbcce501660fdc58e450d86ee45f21fbc365195a2b22185cc1d06163e121bcc6b10a7e1514623436192f61f5a13ac121069205b2109cb8d10522e22102c5e5114902ce28680b307ee28cc059c1f106f214dc3c3866f025a220c47080b306ce081426f8792840b2a241c182e912f604b417b91d50daa1f0c3df87df0bfa14ec3d28749040a29fc24b81f70db63e3c0b983c707b20d842c5860703de09d43de87370072084a102c54514f902ce1bc878711062384096866f01a227dc26f91d512861f7c5c587a5092e02cc7c783d9206a162c2c28b91041e15d431e830310de0d0c102486fa3aa1f743a3866f0daa1f0c18685eb0a76088443786da93ef04b429b879396461a9c1078792928703444a1820513df29844a64943981a1f0a470cccd14c225ba441c0d111c22e623fcc20f19a90de60f883790d7a03441bc89fd13de28cc1b489f9050e0e0c3df89f686f314341bc80d1141a0d8c1b38a2709be286468987f90706124c4418a7a8ff31fe41a289429433137c6218be7143213bc40d8d75068a2eda513c367144e0d9c51f8a8907060d9c3df8a86944f03445464a0d81a22e645ca8ce511da2e4a4fecb9906d227f24f7cafd163921de5ac87f29037381440d47f989be1fe443b881b944e35d21bcc50d01a230dc1bc878710360e0c470c3671519206e5ca8b99149a2eec5c94493975a3c1a1bcc0d106f21f748c28c370fbe1e1c337881b06ce29fc53d8493074e15e4543481b972a2e646b58b928f0f2c741b38a3e896714cc0d486cd02d90de6345839d0cde2d2a143c4b313dd08161028b2f040a0a1c5b842058f0e0de45a78b4a81a308142ea80d08d7b1af45cb40d1903607c45068ce5040a034453088e10fd12bf61b489c4941b28341fb8a33141b03441028ce5141a07c60f8835c941b14bc250812d15fa06a4326849b16ad095627b825493a30d9458e48e18cc61a5429b812d0d461794281815c917718543014205840a206e1b48a0c840b08143f4c3f713a11e4e1ec88ba8ca3196c6b741038206194222ec7e923961acc30a80d311c10816672820519ce081467280d109ea05ac643420581a214dc5a28b3f02362ea4102864d092e2d02102d1a10d2a03443318ce5168a2cfc095812d0a6e2ea40d581230f26046c5c286a3118a0fac22e8037040a2c240e591a71036180c1da82b117970b6c06a481b8d66175c0f9881a96132c242ca48d3871e234c41e4ba999ca2d1404880a317522ece7b083b2975320f46724b8f88de23125c2c6950a6e198c351846d03562e1c5e791e9170a155c1534b878aa6116436d4b85979e47a406985570c2a18125abcbcf23d22d262ab8594967f1a5429b86630d462d2429b864d092e126c59f81a8969314dc7c7846f035d2d160688b438d2a14dc33185e90d45057629b84bf098a12640ae4b4183562cfe5e7810d0b292c2636d8bce95fb30743d48f8e95f714dc0968b230d4e0d640308e4895e71c847848614935f26bc57c4013853e004c2ca4aed84b202d23d9c6570cb61eca566c0d5157f03a460e4a8383923d3c2368e0e950307240d44a658a6e16cc09184f70ae604340d441118222242a4f8caf506e627ba15dc2bb0601060616d8180896727ec27289f08037006c259497f803625fa25ac01b0969127e00d849e8faf006c3eb460b8036182a30cc01b0c31289e00d8d508633006c18c4255803609520f9c01b03e5278e00d92729397006c6db410980360422178c01b05e1060600d8180938f006c7bb487f80363e5241ec01b1de1203e00d8ecc8fc3006c59f47bd803639321f9c01b07e51eee00d8bb28f6f006c93347af803637123cec01b19791e6600d8d0a8f1b006c4e3472f8036272a35dc01b2329035600d80d4806f006c01b4633803645fa20dc7b50f5d0446088893287c72aac4f1837514c90be62a98f3b1b7a1482068c41b0baa03441f1852b0836179434a8d2703e20be21f1c2f918aa0f8c1fb82f887c7034420d87bb09420be43cf8a4906ce07c45458a79150e29f43f183e30af212443368a3f05d238ca250c01b0a5a216c25091ab0c663c120a9ca8b14f2054c53e44a18036216c2a986470c82090c60a441b85f2315417c83f70942106c3dd80d10b4a0be41b38a4903e22a1c1a387e3234a28fc1748a7d0af2124433c84fd0d7638a43d1820f1c15169642d87b6895f15dc33b8c64894321fc3f087bb08360be4397853b09420d448d284df193a)) (q (ReplayFast.packedGroup 6 0x2582031c07100c62fbc5fd88f70d121f7c3d28bdb1c5e2fe42e8875080c701c447b86890fba1e143f286f512b6258c4ac84910afa018c20485a1060e0dea15dc3750ba22cf2038c9a7057619ac038896514261a243ef87a506c204b43d58f8f07b2386c4b04071942601c44d382bb0cd61a243ef87a506c204b43d58f8f07b2386c5784071934e0aec3e88361025a3e3c1ec899900e21eae10d83f280e301c4558475197fa1a24385c7e50da23e7a0fac65b03e9178e27b821289df13bc2f146758cda19d21fcc0d907f10fce1f9821d92f60872363c97b13711a6e1b3894c8cef14dc59143ad8d360eb22c4c0d118d90c7e18f875089631264385431989620c6228fc2990a3d09ce070827283d303dc49f41bd81be07a20bec1bd02f912fe0df8f30867300f4363428383720a0a122c3390489126e0718b64871333244be43758cee1f02195c7e1121d0aee5098225946a0d0c0ae8a61044a1a1417582351e2a3e348eb84db066a0c9c107810f07ee26d44db83771a36382c15d87ab0e06236c1c48669158508961128a3502ba2984343832b06ea1e7a195c225146a204c0ae8a6116ee289c4f982ba844b057451a8a6106861a1c1958d71024208941ba84fb02e205b41288751126d0dd6090881319e62ec42998a271b1d0cae0ae8a3514c21efa0aeca3502ba137c1a18375103623f20aec15d14720caa0aec49b097e16240ae85c71449162648f8367129d12fe494836712a5126e1958a350d0e04b44bd8537093612fc281812d0a1e25ec1a18a2b195a28ba195ca3506860cac2e388250d0a0bac11a85891f19209619587bf8b8e26dc1fb89b502bb1a1c2c18a3b02b90fde41289d306ce26aa168c2d11dee05421bac90506ea0d9c483432b946a0cac4098a270f7d0cae1a1868505d608d48eb8327065604741fb47bf936a28d41a1890506ea0d9c2e589e10f7e0aea4dac9b506ea0d9c4ed4905920a0da448c49b594ba0da44da4a358d0e28cc51e84df134e269426d8d710cb633fc51a8a0c947b28cc4d3895d134a136c11286f71432083c3378b6094773dcc31c88a0941b28341b68c3e946b13c40a94a33934e257451c8a3309be23643ebc78f025a1f5c5e9494b8af228d2484c90906d2252a51cc68505d608d419991d7064e0cac08c8b6a946728cc2e386f687e725ec1f94a3394661a243ee87df1432269c4568b610af20f641078b3b147228ec1b38b73146a2dd251dc91f14d22e0c5254a39934e28cc45683d916c2083c59d85790d121f743ef836d06c6247c5298a3589223c5c59a495d92ba29c41b38b7c92bb0db41b18a5c87c728d44ae83e2946b0db41b78904946719b433788f706c62c823d9c64d0f65063e220818e94571f5c385884e93ef0f841ef8b9a92bb13ac4ae4381961e37b41c08363163d27ce4fb89f318a6139462149f791da322a4f9c4eb09e232423dfc7bf1af6325210cc21900be0c0a3ddc4cf0f760c0a0fac2ed099e07d43de46218bde1f243f98f2f0c41126e1a1865b093612645f949dd93b228ac1b38ad493b30dc44f949b793b20d9c8ef42bb857627741b389b685770da41ba8a5e816b0d3c05a4217842e0aea10ec12d16763e3c10e89f694630d0c40d4a2f8a660d0c1db83b3109e0b6c01980230bd202ac6939227035523864708d9e944f0d0c66c435982a20b4424d8358904f05bc4138e1e86930d245d887db039a3c6a4fecefb076927261b98a0892cf0dcc4e4482782e203f40b74523904e148a486c50b12191d264b38a768d1b1a343a4466b8cd627f2512c95106ce249a09dc8f3039204ec17e4a2194722b9a4a1c94306ce0d94510484f921e086410a884e94470db4192490f85f60c0c09487bc909f213c3de82fc874f243c1d34a1994320db41b18a3a94332c6c1b38a3c94272f745678ed714492836533836716e50aee17682ba93fb19b43378b548edf149c3b749f9905221ba4fbc2170c6527be1188632937314dc0968ed1164612fc24d86ba87330d3c1cc49b1831e351a4d2c21b0449268e1f682ed099d0e6629b812307311cce3998920853f2d5c0c28553053d26164c2836306da297a4c2ca7306ce2dfa1d1ceeb074525ce4b9836706d20d944d14973929a288c1b989a4929b0dd41b889b892872b1c1b88a3a926713ac2788c88922b1a1c0ae430b8cca35c409082250caa0c2a37bca6d06da1bda487c36506e229623b7c6570aa61dba080c1010265238602c805d035d18361ca860d1cfd22ce2d988c49107378c5dc486f94620d9c56f482986e20d9452d47e98fd21fe651a836715c51fa61b88f4a8f870bac0938f128f270ecc39785728f0f086c7c6476b890603523abc683072e2d223a4ca6f06ce2dea39bc36f06da26c2383c36f14251bde1b38b788dab136c4d346ad92a20da4487468d86c60db452d46538a4e1a8a291c8b3198d063e24b8529031e03fc291463f8cc61a5c24b865c829f0bac18b814f01fa0bf2267c12f099d181e2af81cb0a4517f662484e5187116fe7b684be8b17263427289848b130cac3608b268aeb074406a433186623cca286c5410b7d133e08e803687ef0e340a743a795ba0d9c517438386e21daa1aec5e91a4d0c3e1a7850484270d3c40d40b382ba02cc5cb8163195a18fa0b1cdd902bb054c3f483691466054e67280b3061e054c0b184df042624540918cff02ba) (q (ReplayFast.packedGroup 6 0x200c844914d099625aa09dc13b06c63e1a09dc5ef0ffe17fc2718cbe80db01b435e8343030e01b428082e30b8e04ec4c14187944e1f8c409409b858a4502036c5cd013601b42e98971123a0a2c4b7413b8e66124445086ac81371ccc2e985cd07ee01b424888a1030e249c4ca809b12a1039e29382f88137106c12d406d92ea26244c084910ba622844cb406386860c02014c307068200a435e8bb1068a0edc157806d0c2e0d041bb82c104aa018c13582e909c6331450585ef02763a840928baf01ce32047fd809b153d09ae1a283b717620d040368255055e185c8a985ef05b2287a031c37705820ba403184e31972331471785ef069909561a083c280db0d141db8bb1055e0cd41c98349102601b2014c30706822ec41bb8345076e137c1ea802904aa31ec62889fb188217bc3398491027621dc3554255860e00a41ea84df06822ec41a283b704d6171c031c37705820ba40318a0b143e285424885ef0ce61aac12a87f280c70ddc09d810f00c622842548cb919c61df42f788d680c718e42488cb9198a0f84031862085d3323c65585ef0ce61f32135c345076e158c2a886111d4243342eb8baf0a1e04940b2815b01ce3e1c195908880530d045d88345076e0ba406889fb172e00a409d8c311516484c092826b0136039c7f542e986820d141db84df066a0ba4014862a85d30ba446e8cd885d30da424883ed139a277c50a867905d215e455143ed91420fb21b4ca0506d22e9a1f7c26b15310fb61b48bbe87ab0d041ea43c395820d9c5e84341868a0edc1a084f9078609441a443d5943a0da45e84363884610848a2919b22990d86243846708ca222a195c0df036a3fec3d681e6860f0d14180c16b076d0bc630a85fa85c715442d042c998ea328c2718cc2842b085450d413b860604ec1648b24858b3e0c20f914884eb47fc181421d8b22163c32882fa842b0da45e6411d868e151c32782fd0c9a0fc419e852f1ade04746938593102608543dd83eb0bd107d63ab85270aa6145422082f903e700cc0c44187932e0dd44ca415383e60bc2093c0d115fd016e50c805b12b9018e3d282c50b0a18ec255405b80c6016c509818709be07d409382e3134a0c1a093c06300b6284c0c381f5024e0c1c031805b1426061c0fa821d0a62137c09081a91b5a09d2093c21d09be19bc0938f7507b222bc0a9421d89be1a1c10e879f05c7049c1f78f74843b288c26f866f0d161f748c2812706023dd20fac05b030e018c50984df03ea0874171430786de0db41ea830685c70dbc1b68aab09d626b20fac18700b6288c0fa818709be284c36389a683eb061c26f8a130cde016c34587df00c607d4195821d060e1e941b78360843b14cc0908c1d043a06a20faca2309be19bc34587df024e0b8c383857903ea462a171c4df0cde0b8c1b1867686c313941b089fe8657049c570832b06c7083c6ed436190822822171c66f0d161f748c282e2830f269c5098063134a016c50981870cde1a2c3ee87df141a1bdc4a5836082a7054c39b432b8e6e13dc57d421d81ca336a0c3c06300b6284c28889a7024e19bc34587e50da21f7c391897b0656087436383f30a6e335c1ec83ed07de1aec2e88187035e0d8c04c845308a20db42178a548a23150c4d3444f889e13942788af6891f26bc27984eb16190a1e3438a0109d60a1a229cb9f22f6293a227cb0309d62bd21f1c9330bf90c061ec88af05c70b8c45f8cb485c713ac62f88cd0b1109562bc87a50fa6382c1718b1080b7016c4d341f583ea083c171830083eb15e43d287d31c36123c40b41539c0a095202dc06303ea19bc34587df0f161e9402d806307c6113c689815314761bda227c06300b619bc34587df0f4a1e2c50683e38a6616cc09184f710d2123c0d781a90d4e05cc1ec8e1b180214442348bea80b7016c03181f5934a284a02dc66f00b626fc34487dd0fbe284c37b8a0d12962dd41b38a6880b72fdc02d40f983ea0bf202dc66f00b60f8c22985d1089e302c07c85ef181d114e1f7821d1041113e29b8ef9090d0f8e1f18c0880b714dc33180630d0e016c2e8844f07de179c40a88b280b7018c02d84528a870f8c37b41538d0e054a229c66f0d121f9c38483e317f2212c608405b8a6e016c77c844f07de0874509444f8cde1a243f387090fca1b443ef872303261c2c227889d17d2226c5f685f1040e187c312856b0a8617ca227c537024619bc34381af0132114c22783d9085e22cc10e8adb15d6123c60288710bb203e2385c89711322f8c2b5861f0ace18940dc8f3d0be717cc91b405b8cde14dc09180d107c62fe41038b670a7630040d78adb00b61b6a1f1c66f16c222bc10783d91676284a031c3e311b2018a1f1c06307c61c2c03184df0fae0db41b589168e17246c03184df06e224c43eb890886572ab44bd83ed06551bd664d8c7d0faa30f224acbbd092a2e72335c85d1301168630891528577140443040718a0a3a5a031c063169a2592031ca1900c601c45098a3323021f9437a836306da0aec1b0898506ea296a15dca8505762a22038c5d100e219bc48a8f730ded0dee7b9891480e301c4506436186da0d8c529430786de0db44d542bb8e164602031c8f700e21a243ef87a500c62cc45978e2f166e171c5978b3311ee1a243f286f505762ce2031c07111ee1a243ef87a500c6171c48a895b1c5e) (ReplayFast.packedGroup 6 0x140421c8163068a44ea0d6c095073623fc4328891120624045958d9a812f08a404b884f196614e40618488812f025c014839b045219941838539035a0f1c1a041ad812e0c1c1148539006a00a40d6930300b608142e885d502c6172c1cd8665155a085411d834707c23a9445143479946327c2ff8caa8477456488e83e104750c1e01a8229012e00a40d69303040a17442ea81630b960e6c3328307078e05741a0c04911450c1e02d839b155a08541a09159222e2b1434685ff12b90a2e0648488840b00a42ea805b1655061e2bb859f1afe161a04bc1ad012e061c014839b040a44f211dcca307de2e9a0c3c02900b62cac2e9809706fa1d244ab89850516257204bc5c7045200a40d6805b073617340b18b2b030e025c1e28aad0f3e13ec11d8215060e455c1f08ca2830f00a4114848700b61734595839b068e0f1c0248186868f17342bf8023005e00d4556834d07ae127c1a3434d8b9a10f41a34205930a25742f6868c80db196c03641ad80520e6c11481ad012e01241ae85391966213c1e28aad040a00a402d83cf073618442e6834c86bb08a40d6809700520e6c1b1884f005a0254700857b196614b402d835d0b9a23fc47388bd10ca2244709887886c706b41b185cd08310d8e11481ad078a2ab41e7809700520e6c02d834d96560d8c1a343358b56175a04bc097079a213a0d6c029073608a41a68369009208140d685cd0c2106b6014839b06d20124114834d0a72229402d8eeb165606b42378229069a0da429c8cb3109e06ac01983c906c647a20d6c229066a35cc090865b0cb206b41eb884e866b08a455684ff06690da61a68629045200a404b884f00b610f401986111dd60de42e6802907362cac1b488a486f347a42318e0e86d31954194825905f50d8e29686071bc50d7642780cd0c350d3631484868693329c2f78caa868f13ec3cf85590432457a1a2c37d16560e041a283e1095a1e0438186f10fce1a2431b858486870d041a18c98868b2cac278838086870f741f08c8286830f7c1f08c7e866b27a489d4307a2ba446c2ed916086031a5c32942ed9656154489e42e9883e431a162cbff12b109d63608150849337cc55d89408473034c06382e0845300a44d3421da5ea332a10dceff07660edc2998dd11b2607240d5846d110d086646482490e7a14f4662421595660d9c5df41f78b62098a094c695076a0ea416c929c805300a41a1827480c705b413640298686018c014812102523bfc042412f82160ed2031c02900c607dc1a3812f042a14e407c84fd076e0ecc10d8ea905fa08640d4421b8052018c0fb8215025e0d1c07c84fd025247fc1a383b3076e14e469182fb0caa37a410c8509035508660e48dbf0b4a364a07cc97b01f22ab210ac02903ee0d1c10a8219076e14cc18188e1183908660fb8347076e08641298d22843300a409481f7042a0d1c8ff834707660edc70282fb0caa37a46cf8e0f039236fc6c987cb0b01085601481f7025e018c27e8537068e04b4556821910fa0ba20fbc06300520d0c0fb8e050a660edc0978501025a2ab40d7821901f2367a0fbc4fb14c2140a0c3c66508ce4642031c029146232b4031415d8a6e14e41fa412f82420b12014c343005104767438229053244da02ec83d13f900a60148a6100ba3bfc10e40b38b5a098a02ec029023a14bc8ff8d2305f60c0c409865505da04bc693805d01660fac4d182390bd102ce49691ff04c60474014852f05f6195469386310cb635bc27a84df1a4629840c3841902ba171c05981f70429047668d8029023a0bec1768303025e348c409805d0caa086c4d184bb07d60d7210dc11d060200a417d865b02771014243411d995a04ec08e821a84ab106422c83d6827700a4530815d0b9a1af40148a610b9a04ec0ae8254827704ec2aa430180522984281811d823a00a202ec7bd00b904ee47e813a84ab0e9412a89b48437086c2eb409b906e026a174c347076d08e616e85cb04710b161a282c5076500a66568028859343647f0828d21d108961838f62842f4494891841f1ee1040664582c8805326d4332830100520d0c12c91b106061954327865900a20402014c0290d0e0c0428082e9042e08941a1821b0a1e3c5440989b300be152435085e704721e4c243432ba3e2122a183d103083e4422180c301068a0202180c02905d20d1418082fb0c9e195454e8307076e2ec41a48baf044a0abc2b78f4f178a279a183c345153a1a1c27d882707650c0610d82e900510b360708299059a1d0455b8d591e190be65ae86d30bd10ba634382250bad00a61d2802885c725541b3892a85b30af41d142d186f21ac445c8c66858b0bf418f816884d700f401d8000847308e41d84255805204741a181f6843b014c042812f060507de0408a6100c608ac0fb8419234e00bc24c8edb19b20ecc1bb899f1316268433a85ef238107de297822b1a4e061c10e8f83229217a420f84672281061e0c3856f076e0ecc129887505f62a7432d865905da23cc40987bb03ee0f5c22c8442830f12e42c791d70bd2204c07cc4b907d603e209dc99309ce262a099c1ed0a3e104208ec347023a137c8ff83f0823b04cc1a384f51d320472099c347060101b632c83d680bb133c17e4029805201b426f84391b420fc41a382d10a8e4694327867d1b8e0bf4308805d026600cc0e982590276))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c2c185d68147332403d407784762ecc03b839305a901de5d9812705da03e42c18cf300ee11b405140fb8f6a0dc42cc892f1276096c49c40a3a426179429c8cf3076e0e940c9868705be06ac658882301fe3d0c60f89150a0a222475f91a70496175c31682250b2e0b34603407785da03e411d8bb30a72049c1db80fb0d2a1a8c03b80a311a501de29c83a503261a1c16f81ab01fe3d0c09b80390a0a22246948db900ee37f211fc39d0d1e1a2c3378346847708fc14f87e904760ddc4e78a208477049c11d823f0fd20a7c34786230bde288211fc5cb01f2049c1768539074a064c34382dd16ee346c11d8505076a03ec8f180b904ae09844518db91a5238945da8dfc835b0cdc763412781f2049c176805d0aa606b202ece050902178402e41ad8aae0b541da88d301461d72093c127035a0dc41b28a5d068a298a0d6c583024e1dcc2cc837b04a9049e23f80f9847e0bb416d80f909be049c343837105de0e640d642ef89be049c192428f8bd60ca211fc2ed01f20b6c26f848f024f35d4430855705aa049c1da40f9847e0bbc07c858305da0b6c11f8b430d1e1f7c44a89d8847f09d407c82db0d1e1fe449a85830fba1d1c3f286f30fbe1e941d2894301a20f7c43987d5085208fc31e8dd505820ed41bb830d051e0b32177c3711e6d03ee21980fb03510b6e07c8f5901f20ed47a7832a81f3160c07c82db16ee03442e588fd128619bc34487df0f4a0bec1b882ef199e3cda17dc599199e09d216dc2ed05b603e2177cab50faa2a3a16dc2dd076a12841c9812785de1d7207cc0f916ee160c3a182fb0d121f7c2e5812681f30bb416e83b506ee03e48c385eb017218bc59640f996ee0c0c16d8583122a1a1c4f4839d12861f7c07c8e230b960d2a07cc6690b0603e44fb88ae86971e946a689f90bfe1bd2181cb770606172c4dd834a86070bb416e83b506ee2ddc343850109250b6e18182da8697160c093858b1a2d0d1e5b184f316950d161ce87e50da229ac52f4285873a1f7c3d283710b3215e470587f90cd217bc1424097812e0dc449142db96262c2c2778b0085ab0b6c16a881301a903ae52b80ea85cf024c173434180ca2f0218cc11b0631033e04980ce845f06cc11741038a52040c6a341278f4a049c1b88340824f2c0458b87d5024d0d0655c8a8d0faa2a420f9c1f308810cde20f8eb8866706ac0d780ff179d0ca64a185a90fd10bbe0748d4905de007c5e741639c0a058a185c36517450c0e1b88302860f1f54279856707be333c29f8541089a10ec2124303955e2a442778a9a84771a1c11d42fd9a3e0dc422742bf857e0baa17dc98d09d625e215fc2bf0ba23d620c7c9b11a8e359c1e3818e853f0a7c2cc42ef8a66221212ac2550b310bb6016897285c713dc2d189b10ac10afe90c82bf005a250a15fc66f005a17442e387e90d161f9436882e3057d0bae0168a12845308a468942e986e2365a14fc371053d0b8e1b2837114ba3e7c52d42bf8b323e7c437429f86ca297213aca2906ce2b4a12acb0711da2c2a075c0eb145908ee1c188b484530dac22742058dc2283a0eec1dd17ad06b604b892a829f15bc36983950b29048634a89d6822f045c092803682330e4478040f9892a2e9204bc92509d22482016c02d0b9a025a016c097069608a401682eb0cfe136c436833702320952016c02d0452025c1a581ad0baa469407c8af3029e04842b784fc829f00a404b81ad0baa00b411485390696469407c867b06060bf412c82ef047613f40a786bf02aa05a20a7c45d15e500b6114814f040a00b417584db10da3e3408c8275012d08161148665012e174c2ea85e9040909d633f8255848239820c3c409030d09261a189f484770a7c0d44205909a121a04bc029012d053e014834b012f025c0a78787040908d623f879e842b00bc1fd8ee8839b11fc27d4083810603520a7c205042a073411a814f0052236211ac20500521b520e6cf330451053e10282eb042a08a426d823b0d0a08d44248327039a053a11dc20505d6085417d820f0052201c3d286f71b0e1a3210ac333040b00a402d41ad805200b41a5805b012d058e12180d4825b2d742b784590a3903364ce899f0bde268204bc16314e901ce72887da805b025c114802d061600a42ea805b05c501b679c82e9218900b611480970a6601b4427802d003a0244407406d805203340d680970cca01b41808229093a090c01a839b2606174c2f4802f0c2201cc17d825304820afc36940738cb204b2036c1ad012e08a4036812109f212ca036c097035a174c06682290a6601cc17e81af0caa37a42f4846308de1064036412d88ce0952039c229012e06b4014839b00e600cc0a885d30d9e0ca46f485e90ac6064c236812c835b0334308802900b60e6c176416386ce0db45c0412d9efa430c83f8f651fe903361148029073603346b982fb19f609d412982410b9a0bf409684390a020922066c229012e00a42e6820502c6213c066805b0c2e06b2102c53302422bb471441638b9a0bbc014839b045205440b183c50b6216ac55684390a022aec1cd805b16562da45b685df16dd058e1778151005e17342e386590c9e00a41cd80970452058c181824114a2016c7758205042a28ac21c85011576251a10ac6650bd20c02102c22905de025c29991e90351058e11485cd0b8e00a4096810f0736) (ReplayFast.packedGroup 6 0x38dc0d188a306510cde00d844908963abc14589e321f10cae18c825509f50ca600d848c864b10d42248488862b0c5418cc25521f61e7c00d8eac862b0c54233846504010c5612a84fb07ea173c243431182ca021a0e9c05f0f420f142e381d2814343dc1de80a084ab0954186c01b09110bfe50890ec856f0a44102429382ae05d212ac535047f006c71a8e3711c500e6144829121d200e486c42019c6a38dc351405380363d04816801b21420654029826d21b23f8412f90ed0efe2dac87941ff805a04da0eac7392141052687c808f0935031e0bd90fe815f428428386cd20dd028621890f8807706cc0da90a10b7241ba018c15f20dd006e07480ed1fc23d6c507801b21fe03b47ad90b301d23f8407790ed01ae032436b86d9156e48040a48031004e43ec063902d0076028431480ae81433d6c03280891062083425c805f093608fc87990e90142436435c813f0892064c0cb91b71bca4282050c59304a900ee7ad802721f600ec2b7817b1062017c314848708921ae405090d90512164c12a90e8804f108c21090f5004e43da018c03121f6108c210819f21e9052600d90ff01d242cc0a481b9036e06cc0da90fd21e6428483782ff1771067e44990f6829303bc87680e91fc203b47ad801b21fe1b6490081490dba1b1485984490c52121c2b1819f0e1905265d086b90512436415b90e8818f1b649008293070900c60dc81b721fa0524879401b81da3d6c0748fe10076035c00d81d5106201e40ea90f708f6031c87e80ef21da0a740768f5b00ca03a47f080892166035c36b80310e2e06cc85041d5818e43f400d90f501de43b414e80ed1eb601940748fe1007642cc21890f908ee112c8ce90a10062283a063c0ef21da0a740768f5b01d23f8401d80892166035c23e81b9269100c636c92010dae006c87a80ef21da0a740768f5b00ca03a47f0803b011242cc06b803109361c5c87981b520de0414304844b21f2030e28c86cc8063031c06480c308f611dc87b90f91cea146436991ac803703bc876829d01da3d6c03280e91fc200ec04490b301ae38d471b889321ee11ec18690fb0842219c36b86d90dbe126c38b92010e8a43cc0dc81b3036a43f4850906f0036436409f829103a9006e076801b02e23a9a00dc10501da031c0618407063e0c8c4e583cb040207fc00d851700610c3644990f708f603bc876829d01da3d6c0748fe10076022406b9349216603a407780ed018e38d471b81b9036e06cc0da90fd21e64284837823d1b5a3a9c289851711d62ee4762858d04c50c0e0f1923504590446088896885f71ebc25a893c85df2f1c1b2802d16290b6e22a91970296121c44783f51e8e39e46b042d981be20e216ac519087d0b3e37483710709023604689ea8303097c7c3859b048e3d6a041c18101050b3607a850b097d0a7e107802d108d0a3e70282ec850b198434a88c284f709ec0168af684f70d945c4425b8eae1f1406a421d86220d5a108c365173107f6035808f08e64a92030c211035d016610e8523197500e60fe827b0ba2095402c80610ba2172c12a802303a6174412a803904ae090412c8253032618746998ce5106208c410b829905260b3a12ac1fd005a087a11fc0dd1011005692b923d09aa11e400a88b6843b148c10e423b88ae33da11bc3d3088108c67fc8ef5083e3fda112c47d08f6452a10dc979133610244c642158e4a21fa108cddf1e8503ee32680fa841f4864733838d07162f2a106d0f708f243f2056c2990159061e33587fb0bea0ab2095c5410ce604aa0a7c237093d04ae35487f710d504a62a085671af22012093c21110bd04861c683b2823708440c340fb8cae196c73640f992262b941b989de817302e451b836715c902e61b883868147028c7cf40a58862224c23840a38dde0dd204bc7570d06053a03bc3970ed5007600e821480bb0bac005c02d001500de90e83b2801701dc33182ed01f2002c23f803708ce11a41d68dd0806f01dc00582ed0cc603e453280970f1e017429c8127014a00dc2588e43014625fc8d3864d0cae3bac11840a59ba24664115825d025100de093805d00ee002c17680f9012e1e3c33186990436092c12e8257076a484c16c8a830f6635bc01b85a71182469a01bc60b02361704327820d006e0c64231843d0eb9025e09580a48017002c8be805d047e002c14f8a21050a3d342f7862280171a1c17680f900ee048405c805d0e86025c34487df0f4a002c14f85e51c36464c1ec88c4817314e40d48a811992140c46a400b80ba1a1c3a18121012e1a243ef87a5017201dc176878f053e2d8470d820f07b20954305812b02360b64909866301f6002c4f782248017091c0054225862a197207dc8c51d2a18ca05cc05d00ee03e48f180fb1d6a0b7405c40fb824201741128743012e03ec34440a38a72028c0d4412180ba0bb407c853900ee048c0d48a810e8633241c484c309be0f64456829e80bb01dc07c82ed0b860484236805d170e155c3ae423184621702090c2ed00ee198c07c823b076a0b0429c812104b61a04147860284b70bb403b866301f208ec40985390242170c343825b01a622ec30a864d0c0a072c5c781aa84b706041da42558c9a231211dc0f905da01dc34383930b8608ec6648467118908ee1c983910f3903ee3f286d1053e3e7c3ef80fb1e9908964148938824f)) (q (ReplayFast.packedGroup 6 0xc816815721ea112c05d85630619055e837800302ea224c0b690f71e423c620a4c003205a067406d801b0dce1c7c2de83090892055a089c003205a03cc0ce80431e221c148d4826f059e044a07bc4490856115422d814921ea3f8437386e92402022406d86ff24de1b140d190a1086203da0d1c0db000640b40ce819709be03d4352822f0a9e128c47781bb20de057c27e40f781ee072c28c823c83433c4483740f7a1ee01ac001902d003643f410681b901424c2c741829520de071c4f140bda1ee006c05e81a11eb63c8424490fd01ee36447f041a1817a43dc001902d00ea037c09186d70dba1b140cd8193033a3f8478f80c50a3220c487e8015177241ba0cdc01b0912065e2b1856f03c606e487e41238006207481640bda1ee000c81690a101ea06540d980bd1eb600f406f81970e3e1c7455b924100f205fc0918830832f43dc05e8f5b01be000c81690a10366065400d81e302af158c24440bda142000c00d8f21091243f42b880bd1fc2013c0d480a8824b000c816819501ea43ec09287eb1eb6054e02a90f48293000c816844908b6050e2de8fe08117006c4f18003205a1c4c16b808b21da1edc157835e8117000c81680f503661c4c0bf85070036278c0a190ff011646cc87b408b8366022c035847b00fd050e15882bd21da03ec8794055878e015441a4125800640b406f827f21ea224c8cb90f70a0e108439c410d8366000c81680f520de04347ad80df067209fc38990f502fe048e2839196821b000c26f816d20de40b407a817521ea1fac37d92571ef603f621890f681f7038c22340f78ac642cc044847900d6000c816801b0372036c0ce883903c60a5438f89e324de071c83784d51d0502f6001902d0086022423c806b0ac603d40df819b2166036c352875310721c7414a924102fe0b5c2838267087e2f2487440ab8df21f1c3f540a189aa00c4753906e80df006c04a878d21fa000c81690b30c32038c0dc90a1032a142c0f18f350dc90016001902d003601bc1d58fe103ce00140a4871a8063131c26a803121f502660af895e80af0104433400385da026487a80031fc242cc0d090a10366028429981930ac6006c71a8e3700ae3d6c02080df03c61c7c55b80790846228c87d848b08da2d7202bc0031fc2068485080570326028400d822721f602140ab906f015603dc2b18e351c6e116c23690f9233e43f428584c908ea12fa04cc003008f1ea47f040398a122d72001c047214242cc0018f5b007243d40508e351c6e026487d84b916ba119c2c783f48133024c06c81930ac6006c44990f708421bf436c86dd24021b140f18f23036e43f487986190e5e43a41fc90ec808f02640508533103d000e01c90f502ea048c00181d321ed000e01c90f5052641bc0c980a10ac6011c85983090e3a480438f926f036a05d4091801b062243ec2998e370996050c001809f08920fd4429848a80a343fc14e90ec807300e4023c0db216500e6050805120de011c0c98563003642cc0da83090ea61c74900809f0892122c315803921d9014602890fb008e028429981930ac6006c71a8e3701fa056c98b90fd216606e40f1871d2402027c22486c880a30f6405085331c6a38dc26f812520de02f40868f5b00a2055c1ac80fb0979043685080a10ac6108c37e86dd0d8a1a9485940bd824a41bc07e8193038e42cc05e90f7083a0eec086844b21f2054c7ad828110c643f20a9c1571d4d0436023811706363d6c2518050817b42cc049812520de03f402381930142158c71a8e37017a112404f86e90d8a078c0dc81b721fa43cc6d688e5063e0c8c08f8aef07a204340a940bda166024c02381930142158c00d81dd013e1b8c374870f0d8a078c05e81b9036e43f48798e750c321e3487c882f1c11049609284cb21ee028402381930ac607fc04f81970dd1049605084df1036011c0c981a30eca1ba4092809f21ee07fe22481dd889620ec87c41a3832602842b181978d8a0c24859412587761074023856308163c9c05e847b21f243fc85983090ea61c74900800f013e43b422482891b9a43a208bc6fd01b2291a065c29501a9014607e805102ae07fa050d0b300360c6438a832b062a068c06580a110620ca4067c5c90831032e18a90f50036112412783371fc1028618c81a3032e00a4065815b20de0cac13d801b0e2a3d6c06f831521ea033c0508c2703ba27b2067c0d10b06171483b8419077643da065c2c51215028618a90f501960eec05040cb832e095418c84fd024a006c38a8f5b062a43d402080df00f21b6436186d70e1e068c26f810f07ca1244254877d0f0a032c87b843121f2045c85080cf047e0b4423a8568847f43dc71a8e3721fa106426b85a6822f1c3c92b869304f219e426c40cb84aa0c6427e801b0e2a3d6c18a90f50082037c03c86d70e1e065c195801521fa2a5c283852b0e5a032c87c8191087a428408b808b01ee07ac1a041978346006c18c87151eb6037c18a90f500820cac12a8139026a056c83781b5234e43dc41883bb00f209ec36b86d909aa030438786c321fa122422483e70b0603442af8a970396141c8508f670e5a065c87c81a588b63f820d1c319044e3d6c06f81a3034a08fa0d1c1a3062a43d418c82271eb601040c9832b00363f847078337013e1b9c55b86fd10620ca42e484891aaa14e423841a39c6a) (q (ReplayFast.packedGroup 6 0x3a004c08721e606dc02a90f9011e000c81685eb0552002487a80af1fc2010c06d819d013a043444990f700d60efc4a48cc103021c6c07d90ec821b0194086409d801243d401d90fb022e02747ad4117815e3f84001902d033a036c00490f5010e43cc15481b700aa43e4047889321ee01ac98588392402158c12c81dd070904363658866815f002404fc7a921e9002604390f3055206dc01d90fb00aa43e40478003205a0f6425280571eb6027c033800900d641bc87b80f71fc202bc086844904461a9c455410d80aa43e41de8003205a012c1f287550eb61c3c0fd8435022a141c0c9819510324282057c3d9015d03de225835a813f015487c808f007643ec04390f3036e0aa402b8f5b07b2000c816809f083a43dc0578fe101b6112c05ec881261502be879803b21f643f4001856d04be131487683af08320eac2e689d4813f015487c808f007643ec04390f3036e0aa402b8f5b013e038c055409f80aa43e404781b70552015c7ad83bd000640b4252804b254a1d641f2808d8892112c0728fe080af019421180df0d96015a043c03b21f643f402a90f9000640b400d81d10f5e43a404390f5009612941de809f1eb6019421180df00ae1b5c36c8ab70e1e1b0c1f2844b1fc202443c690ff011a17dc0d981b5015d027e001902d007643ec04390f5094a43f402a90f90036027c87f83210f1a3f84049844b06b603d4850409f800640b404390f5009643f40e8801b0f5e43a402a90f90546027c3978093012242840d38b251fc21ff4225919c813f015487c90e90bb643d4001902d21da096486c81ef1b621c0439d8fe1027a001c22480e4810f43f40438f5b03a2006c3d790e904b2097c86c90ed013e43fc31482bd0d66185a04fc0e303de015487c8003205a006c2ed87cf0e0218741658fe0810f00ec87d8087013b10840cf408781be000c816803d21fa074400d87af21d2219c36c92010f523f840ce809d07f20b2412990ec8077021c87e805521f202f487b847300d6023c001902d003638d471b856f09121234224809f106200ec31a862921da43fc071829d261648042de88551fc1027e87e856f0629021e87e8003205a006c07b80871eb600f406f80790db248042b78489089211a40a14087803603dc043815f20de015487c80bd21ee11cc001902d0ade122422484691fc2036c0ce80cf013e05cc0d3883281ef015487c80bd21ee0efc23990f5021a10342b780f701be038c8768725030103de02a90f9017a43dc23983bf21ea15bc07b871d0e0a1b64001902d009601ac047801b00f23d6c01d930b052a045c83780f30282049404880d50aea072c87990a106fe2a92092c01b000640b487a804b00aa43e405e90f708e60efc2b780f70db201e47ad806b011e00ec9858295022e41bc244848d0bca11247f08471033a033c29c8833013d045e0e7815f1cbd043602a90f9017a43dc1df84730ec215bc07bc6c324da000c816804b00aa43e400d8489089210d41f385070b0603442ac40bd8036000c05e40d98c0e156205ec56f091212348d38419034614ac35a808b8b9213ea02ac43101b23f848598003205a067404590f50096015405e844901ee3d6c418811681fb019c032880d20de057c7ad40d981b203f2029c05320dd03f68598055003638d405e83cd236a074c1cf40c39eb602ae12f90ec81170154218815680ab000c02a8fe101fa013c055808b21ea117c0be408b821a064c05583cd0186428404590fd037e000c81680f500aa3f8487d87eb0df603040bf85071ead043602a8fe101fa013c00d810c815701547f080fd009e006c055810d88b602a2055c08b21fa43ec87b80fd000640b406190a101ea064c055815281fb022c87e842b1eb603f406f90b28117022c02a81a481b3118c23082008117000c81680d921ea030c85080551fc243ec0458023009e10fc7ad850708461ce4859408b81b243d402a8fe1003602a40c990b3000640b487d80c3214203d43f586ff0116073c08640d980aa3f8400d820a818701547f080c321fa116c21590b301ca3d6c06f80fc8187116c28c81cb05aa00cc8f44055a1f6000c81680432166036c0ce805521fa03648508519232e43d425280c320de215c2b1819081b342cc02a90fd000640b40ce90fb021a073c04586ff0249022e38f808a80ab10ac06c8003205a010c87d801b1c6a036c0dc819d0aca23e40f1844900aa1c7c87a929f0df2075487b40d99eb6036407e41d5879a46d424581d38912446418040fd81fa43e20a5c003205a071c0ea90b281fb006c07e84891c6a38dc11d40fda1f6000c8168f5b007a153436b923d029643d437c80fc8297074c00d814a83cf099403c41d39eb6074c86c801b0c3a18d423f862921da43fc14e8f9b0dbe1d14959820b1fc1074e00d8e351c6e164c0f3862f03a61a8a0f3c01b0916000c816844908d23f840f3819d2165079e06c8003205a00f484f41dda1b20a448768003205a010c31a825f090e3d6c22480d9213d074e2328489037714bc1fa417d878e20b48da409f80ce000c81680430036027c8ce817d052a15d487941a38832080c2ad4197832e42ca0abc455017a42ca0a4c2df1031033e001902d033a010c83780f3036a044c0a486ff022a128c0ab84490b7a02ec371856309c21c3c87d84fb130e1cb487b80cf0c25055e8378113036a) (ReplayFast.packedGroup 6 0xf600d8e351c6e00f2021c3bd089616f41fe8434807b469c0118509142e14242448dd1015100e600a805521f2002423a81b9011e01ac013930a803f006402a90f9000a43d41de8009000640b4850850b0dca1c6409e82790892112c1ee8fe10e723d6c111897706190066001902d000a43d4025800900aa43e400f90a101ea065428580190229007e017800521ea00240dc805521f2000c8168e351c6e007c2b180471fc200f406f8f5b009e00e201ec003205a015487c80090372001487a801f0ac6011c7f0802f007a41bc1968042808f112c05d4043805e15c42b18015000640b400290f50096015487c800908ea06e429d808f1eb6019416c92a503262adc40c80790a3a20c424e91a6807b00bc00f85710ac60054001902d000a43d4025805521f2002423a81b9011e03cc42b88a70326135487b91a700660f3c169401f8036007c246403b865a02840d0402781be038c061401f800a43d402a90f9000640b471a8e37003e071c757906f01e603dc7f0846b004e038c17f4027800640b407980670892005402a90f9000a43d41de800908ea06e429d808f114e4c2c26a926d21ee10d48d384190a7a15142588e5b192d007e0178015000640b400290f50096015487c800908ea06e4047803b003e00f402180271eb601949528ab700f220c40458418804f009c9638fe08087038c0ec81db21da0b745f8403d8076001400f8a03007a038c0ef90ed05ba279201ec005005e03f400a805521f243d41de8003205a012c00484750372023c00d92a526161bfc936811501e2062c2838324804f00bc00a800521ea015487c800908ea06e40478003205a036c0ce844b01fa02f200fd0f500aa43e4001902d00362b6c292818b00f6007c07880a9004d00ee0028003007633247c7403b805e006c71b848911a213ea017c01500aa43e400290f5001211d40dc808f000640b400d8e351c6e43ec02b8f5b005e4284049803d0a0e00ec0e380d500860a2c30988550291010e87d800521ea015487c8003205a1294004802f2142023c23a81b9002a015c7ad803b038e041401e850710321a9c0c985651c6a38dc7c8881b1146097c87680e31072231c44f82c710a100f687d8003205a015487c8009000a43d401790a1011e11d40dc801500ae3d6c1de803b00860a0c3c8926d0079010e0e3853b00aa38d471b84c71b5a43dc8d38419079e36d444182f2807b023421a402f81ea065428587eb0033134c3724015800a43d4004853b00aa43e4001902d00360a5400c80151eb600c487b91a7083200bc1e780d5007a43ec01d84c10b9a12940e390a1088a142c6428c92807b00547ad8019003600c487b91a70046021414a802f01aa015487c8e351c6e057c01e90a1019e07247f090f305360aa487690ff00721c9201ec0151eb6002400c801b006243dc8d38023010a057c83780b100aa43e400290f5077a000c81681950a1607a43728775018209e438d8449033500c60048003014213540188052802b01d40028e351c6e005441884190b5616bc87f80bf05520a8c879876721d10056002807500a202c414a8003205a43d40258009003601e436e86c5002a43dc8d3802f079e03540238169007a065c7218193005a044201ec489096213f200ac003205a012c05880790dae0a5402a90f908ea306c00a859720de010c8768bc321fe17e401e8400808f015487c81c71e5a052a00cc0b1000640b400290f50096015487c801920de011c7ad806321ee20c40f34063852a006c8d38419005e4aa487985ab055243fa028cf5b21ea0024001902d21f605c42b284a5084625b44e08968808f006483780ab0087006c14d8297053a43cc87490ff012a264200cc0b7052a015487c800521ea0ef4001902d009600240dc808f01e63c4400c80431eb60144876803d008d01460f5825121b207bc13e90e8808f015487c801b05360a5c14e90f321d243fc03785630919010e8d486dd024500f631a862900a10016002906f001200f40898046807b13540cf4005800a3d6c02190a1038e024c06f8003205a00f402a90f9001211d40dc808f0036032c9a440439eb6000c816805521f2243400440058086015487c800908ea000c816817502be43ec2b28063000a0b3485040058126067c004817502be43ec2b2804300aa43e423a81b9011e006c035825904be436487680e3000a20e4879829d132243fa031c4c7033d010e001902d032606740628fe08013015487c800908e643dc23b80c68077000c81690fb094a015487c906f02da03cc136802781ee3f82004c00921fe00ec87d8043004e3d6c031808721e606dc87e805521f2023c001801b013a43d40ba816d039e224c25a90f721d20a84035888d0e8a096412f90d9080643b204ec00921fe00ec87d8043083a05ec87b4043801243fc04390f3036e00ec87d90fd00aa43e40478003205a006c04e8f5b007a037c433810d0dba0a8436284b50086072c7f090a1032a09fc04f409d801243fc04390f300c602bc04e829b015502be01d806b21ee43ec001902d1126469c87a84c1094a22aa031d0fd0076000c06d80e31fc243b40488109039e018a04ec00921fe021c87981b700aa43e4047801b0e2e1c6c0218fe1009e02740c980a6813b06dc02a90f9011e1c5c38d883901f6158c39290ec808706dc001902d033a03ec0f090ed074a)))) (q (q (ReplayFast.packedGroup 6 0x30dc0c1840904421cd431d84dd0dda453446f914a805f004c00483d900aa05e401c833d0ba62512015d0350f461e948c287c90f11004e30e80090026151c32583608027004c2e680092336469401c821b2291004e01c85470c9a0bdc40d91a51b8e14bc2da85bf026200ac0174009807a469419e800916b601542a3864d0b9a2744204801309ce138c5b18d6f16a1004e20c91488013174c01e833d14860cf402a803d0026011c0288b4710360022028c06300a9004e0098b5300a22d7c40d8966808f015420485f5007a151c333833d1542046c25b83e10a8a29146b38a40807b015402385d300c201b4028874d008e018402a85470c9a01b4028861d05ee469401e8f8b06e6014c29f84bd1ace14dc503406d84f6018e2a08f8a808f469410885d300c2187417b80550a8e19342e691a500c6028c02340638ac601542a3864d234a32ec01e813b00a500f6276803c808f102427385630832121c8b28405008e0f8467040618b9a020403085d305ca295c13d82f700aa151c326881b1ade27c461b82f709220dcc25789bd1351018620c809a80ab00b42e689f880a72c0c64885d3191a32240938a92808f011c65480a31949011e028812b194100f61f0914080730cf44008081104d00a602a8047069e0184275802900a6011c02a85a309be00e40e781d1075e05bc1288245007a245201cc02900a6011c02a85a309be00e403183af11a60e3c076807280c7015403084eb0cda0b0416e8dd5080100e62f185a30ac200e4415818e80c300a4029804700aa178c530874a80ab00a4029804700b61f0c02a8a650e950156023802900b61f0c275875e805300a40168228805300a41f1804700a600b402a84e509be017419d881b0f290156016822900a6011c3a584df042500a603084eb09ca01541438063005227c2030c05500c2280403180290f362c0a031c36f1a250186278827a80ab011c4d282fc80a700b402984e901d5014e01680eb09e609ea023c2e9008d01462738128806b00d447a404b9cd2002a021c02d009500f63d382be8077041c01d40398bc60b8a017c793076d00860f6811c803700fc9a4401385ee07c2004c37313890016004802d0aa60014009803d00b5004e010802d00120014408400980360024340885b10c200142a9802f0072025c22d80128073002400d887b0c1e154c153885b01ce0724566402f8012154c43d860f10b60a9c293852103922b3400dc0090b8e006c293855300120a9c3408005005e0a94290402f8012006c3408697005e191c32d823b046d00be0048553054e1a0400282a51e75006e004887b0c1e154c4308e5b0b2e216c2938563060a1d5c12d80d701de1b4c07681f501a2064c01783f50072059c0ad811f00861474218806d042e08cc00d8e2d053206e41814043829e105a01cc021057500be2a9800910f6183c3ab885b0da607d40c980d10ede096c07480ed10c203bc06b8305004200b415386810b2e001434b8663092e13dc36d84b90c7e00e41048431043a0c74036801b042e08c47168299011206e411687790e5211e49008f8107f24452010c5cd001300bc00480d30c2a149c004847f0042061402a864100850026176802f0aa6216c3cc80090a4e01442ca864d10b10146017885b00120af4566402f8aa61814004802f1ba6042c2a98bf50c9a149c28e864108b60142017c5530c0a00145fa864d1e7607240a681890066149c2a9864d0a3a19044308697025a051c88c88ce801321842938697005e11fc004864d0c8204b2004c0090c2a2fd2017c02f00a60154073405390c2154c293864d0a3a00b4029844080ab154c2ca800917ea0724173861480a7066427b8138805f21842938697005e1934320812d00a21934121885b0f32233c30a4051800a149c34b89110d9100be00485530b2a00bc0e482e705e100be004855305e2008623f80e6800b0bb42a98005076a165430282b101de00ba002c4a110c2154c42d86970726234c1c88acd090203bc3b78029076e059c002872110f62fd415d864105f2095c02882ef00420d944aa40219632014c2cc400580c2218442d83910aa60e4c56688d301de0edc0b3802909021dbc6c686af000a0aec02a863e800b149c46980e90356018428d80290aa612043b780ef1ba6363434b865f1826001432e802105e90186469886110b60e442a98393159a03bc1db81670db6015e1a8850080ab230422040538bda15f42a986db08561772028cd2b057d013e1b28046809700641b88918808f00b400c40438aa6039c02181c90c0a189c8d5404383e6063201ecd8d0ec500ee189815080731a542ca831f0cb900c60d582770a1100be3268162804f09b4030401f8c1a01dc73f4019922e0d9c4974017806a008c10f4015805a0c2c58240098aa62fd415e8594800b0edc0978353026d000e859802f002a001487a80090372015487c8003205a007c00c80271fc2036c22585bd008e1b9c37192010a7a49bc00b80391e22019487b906f1eb6071c04c4027803e00bc00a8005001206e402a90f9000640b401e90f7004e07f4018926f007620c2018c015000640b400290f5009600240dc805521f2009c0fe929f156e00c200cc019002a015487c800521ea0ef4001902d0096002423a81b900863f8401e90f7004e07f401c929f156e49b421a83dd006301e479380311eb5) (q (ReplayFast.packedGroup 6 0x14142b78e811bfe392c3a78dba8087003c330865f008601147138e810bae092c2cb8e4b00f3105492286d71f35011632f866303a215bc18783a08087003c1db8e9b03a20e82012cd0109a215bc69680250372198432f85d70b2e016c682800f1a223424099807719e211d41cf8d24801b0114006805b1a0a34640078d11013e165c68081b7004a3424099807719e203a41cf848d1a4a15bc23a8d2c804b092c68a400d814e011404f859700b601e402184d10ac615bc00681690079003600783b50c821924125832f0fb2026401280e11f361b5c36e92450d8a10547258de11c7207140064025801e39bc6f38e31004a368a039c00f1cee10547204043821e003c320864900e616c40fb832f0132010a039c00f011e00f40b380b300e6107c7474073801e01cc73b80a91d6501ce00780731cde379c7428da308f60aa4025407380ca3e6c36b80a91d4637c4760847b00e502a633086630cca0fd413884691552064c7cd86d9240200fc09f8d53175634f203cc65f008a198c280808f014e00fc022809f00b6003c0b0815b03ee02cc0548e8f083e3a8c7398ec11be206dc03c40a98cc2198c1fa846905be0bb2053c045013e016c00786610cc6383470a829b011e029c70e841f1c320fd422a84691c423504239854b036e3772053c00f1c1a03842d881f71c0e01741ed8d9880bb197c33181610a01011602e809f0b2e016c00786610cc6023c03480451a52028e73e8ec7083e3ae41fa84691ac63a5c099824b1c8d0116047800f0cc2198c04e8d111a32348414d806b083a34741fa845508d211246928cf108e6011406e829103ca06dc680409d811e003c3308663084610847598e7707ea11a422482b71ab501a66828e1d0842389202ec05b011e017468280619c4a108c4498e1880bb027c330808f0b6216ac2cb866300c2017424583f501d201a403ec00f1a22108c739405d811e027c2cb800f00ba34447428e3108463a1c739924508d21b5c5078d4a80bb112404f869f0d3a0174052406980d2108c684813319e101a671e81331aad0176007805b03ee023c1cf88cb013a017471e84231a11017632086030b2e1924331866500d207b42088729248a49b436186d71f36347468c8d311a4a0ef423b8055086e03c405184f109d60fa403e805d19ea211457440a38cbe198c1a484a509c633d4066814502b233e2030c00f013e19042d586030b62165c6948e7d1d563b7c723806501c20a6c74381330e5235646b1926d01d20e7c465848b1da63ae422483bd08ee10d403080510a0e3b740d885608143003c24680e9002a39f472381331ac500560478663002a20fa04fc6610cbe175a04ec0a11a3a01346824099801e059c0b08cf51afa35dc6c286eb1ad9016e12b805b1d1a198433186650ab9016e68a804100b63a7c0078e6b0cbe198c12080030132023c2118e97086213ec749856f08ee3a6c6f581b900e9026633086450c82197c528405b802e34547478033883e023a00bc6610cbe0cd2007c099001e469c3308665002e00ca007c25d1d1e023c20f825d001e027431a878302123d3c2248205006b3a342348d4e8047197c781400f84a6027c12f800f234e10c444984190046165c0198cf11a0a34746928d490892091c0bd8d091a6200d47438d0d13861ca2019c00f112602848d38023006603bc34f869d04ba091c31a817b0c5605ac05280a70326158c6f580ef0c82192432f81bd0f720e9417082391652016c1938603165605546d540a1808200fc70c400f813a097431a87830562003c66c8616813f027c05082ab1792469a050c2ab013a03bc12e863505c21e0c66c8776813f027c146825d1cad027e12e8e10813b1994423409b9d3613546d3409984ba097c68a405b8c821924157832700b5025e23b854a80bf017c3d040959a1234842cd8d30811f00b40f8401589e20052046c02d109a1d8a045c2eb010b00b44b98085050a0afa042ce690109022608c868109021b4c2ab89c6810f180c241883c810b002c040c02d074d007e314801e80ff00a4347401589e6005203dc6450cc207e201cc03905b1006e01c801a80f300e44784077807222c203ac03904e501ce01c849a80e300e403f406f80724d22036c039235d018e01c8e9c80c300e4388405580721ada029c0392615014601c92a4809f00e43bd404b80721db201dc1690075011e27a800880870ed43ec403d8cc6197c280401382c21f64009403b809e010a01cc02d094d00be016802f00722882017c03b05da00bc005833101d600f41ce87e70e121f9437987df0e461e941b8836704ea0c1c568403d805a1a6c017800b06e200ec19880eb007a0d9c56c853f066219a41038ad0807b00bc005837100760cc42dd87f91776166201dc02d00760dc4075836713ba143456b403b807200b45104039809600be0168ace8057198c3cf8070803336046c186a280272b2c01d865c80130d44016803900320dc400482f70baa3d32004c05500120f6400985f5005600e4004861d05ee4694017853b0ba600f4028804700b2206c4e440478ba6151c326804680a3469417b8009007200bc2e9803d0c3a14ec00985470c9a15144c7804785b6147201ec53b007a016429881ba807b0574081852b07e900be01785d30e9900be02a8013100a1fd43958727005e17d4004861d0a8e199c2e685d32336) (ReplayFast.packedGroup 6 0x1e5c01a400d800e03b40078e6b00223a7c04780130cc2197c331800d1d1a09641268e110006106421891a70f3e165c74983b90052040420a84770686176c39484491cae49b421a8507001e39ac00984df0d3e19046f5857300ee06c417d4013800e004c130801702be008a009c013002d0066008801c8027006c00382610046001c12c82610032004c7084019800e059474b4013800e0084009824d04c2023c1768193003e004434f869d1d3e369c74d8e8d0032000c6f5829d00ce070c23e804d01e607b4071807100a6015437f87ec80431a7c0d782ec803f003c735401d800e190432f824d00f5005e00382611d2d0046008801584c2001a009c6610cc61dc2008c011000e03b47224011800e03b4314800f1cd6198432f808f0916096400b85d71c223a3c1268597000604cc20a8d4f006a1cc4136839f077610743b48e931d2e11cc2b7815f0136104a003c01500260074003847f0021004e7e18012803b004c04780070cc2197c331801d1a3a1e7c23f80290685007600980070cc2197c331823507e9004e009801d1a51006e2b784d0802700540098011811e198433183f50022006a009c013011e006c00ec6630023004432f856f09f5004e224800f0cc2198c33280131cee11a46ad82050522157470e4013800e11fc33186610d3a1a7c00e84cd0022001c34f864708fe115406c80070c523b7c00886410cbe022c043801f0c060acc2e58e470b360bba008c0070d3e1984320865f0cc6191c008808f0042004c00a801b07b20fd422a8469089211fc28e879f1d8e3b4c6b18479077e18a42fd8059043200bc03f842d0fbe1b8c3d2870f1c3610da00dcfc70359005600a80068027198c33080130cbe001c0e683f48027004c0108011000e003c01584d1004a379c02e80e10c52365470181c3053a11f412b801b1bb900963148041011e107c23f803f0372037c242856300ca0094767803d053a11f40b3801b0072362c70e8193033a210c6ad40258082010c23e8475004a3b62021c1b900ea010c14e824b1c9d010e0dc80df00dd00fe0dc80df001e18a4742847d00de003c405824b1c6100ae32f8663039a00ac01f847510763ada01fcdf1007e18a4760403f8372003c73980e1053a006c12b8e18805737c40dc800f1ce60194759862908f23b04038926f00ba36bc01e84d502ce3a0c6c440218026004400380211b7600ac02e8edc8057003c740808f00221984331842308423af476583f508d207042248d65056e389a010cdff036a003c74086291dc20a74070808f00423af4020841f00de3b2c23b8ed5004b172c6aa4021801e3a0414e86610cc60fd422a84691daa025c6b240138022001c3308663011e004c268847f07ea3a3420f8e8f002b172c20c4013811e004434f86610cbe198c74b8573084610840158e8d1d1e017c0b840118d3e197c33180111a5a004c67c865f0cc613ec00a8d2109aa008468a40158cc6001c32f84fb08fe19841fa8d1d0492023c26f83ff00fe167421340138cbe198c00980150a0234a2010cd2108f201ac0078d11000e1984331847f07ea340468e81b9077618a46988071253e104c1258094802b197c33184388027345434f865f0cc60584008cd290ae61e7a006c6630cc20fd434f869d11960292003c00d00b6003c34f86610cbe023c00885d70b2e004c6888d291a0a005468e841d1a4216ac2d88d311a12105405081330e5233c4936809101d20e7c2458d250892001c68682b50aea15ca00acd051a52003c688869f0cc2198c34e83f508d2112400e8cf1002a1ae424086e71ede356406a841505723422009c6610cbe016c00885d70b2e023c00980610cc2197c02d80110bae165c0098893011e003400886610cbe016c2eb8597002616ac2d88021084601f403c8e3c804301940078e7d1dbe391c070829d004204cc3948d591ac649b4074839f1196122c7698eb90892001c23b8e6300a206c43d74013811e003c330866300d2027405140118cc2197c2eb8011008614ec012805b001e165c0098e111bd639ac0fb8e9f007e037c0dc829d044a01ba009c00f049601740098e0d1bce3a147188da308fa202c025401380ca03840098ddd1c56381c0dc847d00e21ec40314013802611f423a8e4f1db204cc1cf8d68802703840098de11b2a070c036401381c206e40368e4f1b3a0a7402540118022003402d800f0fe202cc009800f007a33cc1cd4011808614ec02d800f0cc2190432f85fb0022175c0598013867e00f2008c0430a7619042fd8025001a016c00786610cbe175c00b85ad0b2e02cc0088e771bce38c423c80df037205dc9098e528023190432f866309f60014147859709be023c33086450c8603840228ddd1c3a381c0dc841f08f20a6470c801107ea135404480131b310116070808b011e0114074848b08d23e6c36b924500e6105420f8e3c808b01141488d451a7a356c14c81ed037211e402740458cc2197c3318abd154e2a644548ab280870034012805b0cbe198c33280450132010c045809f0ade14142468a950fdd027e047800f0cc2190432f86631c4e17ec74085d7002e16b42cb8ecb1c96107c0998ebd0ee2359204cc00d00b6003c330865f01920af415a82b9091a15bc2eb8e271d02392c7708e650b2e04cc39f8d650bb60e7c76a404580b6003c32f8663060a103c131833f062e))) (q (ReplayFast.packedGroup 4 0xd4401680010a66381401383b7076608ac007820f1506364a000c009008e17341a8802d000e0e9409a800d208215bc20c90472036410c23c81b900d600cc78592c704be09641268001207240940568002801b011c1a88007005a04d400483a50ac615bc0ba80c5208e406c785800101b606e41358f5c800f001c00b800d06a217340028013005a1fec15686711a360edc1d981870cd60b041bb87cc801b001c006401389f20022003c10f183a14cc00a81a9002605cc34a864b058648a402481c925be0e2c30080070c2e075a009ce05041e043c60e85330032004c23680e50352005c6d680b50076015c6ba4019802215bc0044017805a011c005400d805a003200ac5d5002300b4005c00b0171003607c800b85d6002c040808500fe1f9436885d10b8e00b4006400b85d60a7c00540078caa23ec72c4005800e005427a84f90cf600b409a856f0ae21a5400280ff00620042002c02d026a16540028ae90665001e00a856f0e420bb434a80070c4e004a003c0150ade19ec1768017000e30742368268802f381455f89c6802b46941aa802d00120f02003c0070119004e0038dd08023001c5ae400f800e1a8a006ca210fd223a44fc4007802a023c0098011000e003c33086631d3e39ac14e800d1d1e1074746801904b20fd430e8e110892) (q (ReplayFast.packedGroup 2 0x424340038022000c0088007002600142db40078022004c0048813076e001c01b4009876e091c129812107660abc3ce8093010500165bb80048003000400840058022000e00280030011000600980008007000c27e4007842a0042002c01100121a4477f85d5008e1232001c02d001600062ea8047000a) (ReplayFast.packedGroup 0 0xb4509801106a200b44b980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36859 : (runProg 6 (evenMask 217) (s36859,get4 s36859 0) p36859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h80 h84 h86 h93 h100 h103 h104 h107 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s36859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,Z7013,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5012 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5626,Z1767,Z1767⟩,⟨Z2837,(R Z6340 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4388 u93 93) u107 107),(R Z7249 u28 28),(R u84 Z181 84)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z5251 u86 86) u100 100),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u104 Z2071 104),(R Z5723 u107 107),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3055 121),Z6522,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4724,Z7605,(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),Z5372,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5970 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3417,Z6730,Z3417,Z3417⟩⟩,⟨⟨Z623,(R Z4865 u12 12),Z623,Z623⟩,⟨Z1560,(R Z5519 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z6841 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4022 u12 12),Z7082,(R u65 Z22 65)⟩,⟨Z917,(R Z5193 u86 86),Z917,Z917⟩,⟨Z1827,(R Z5653 u100 100),Z1827,Z1827⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6378,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,(R Z4434 u107 107),(R Z7322 u28 28),Z270⟩,⟨(R u7 Z1143 7),(R (R Z5284 u86 86) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z5783 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3207 126),(R Z6568 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z478,(R (R (R Z4775 u12 12) u86 86) u107 107),Z7663,Z478⟩,⟨Z1384,(R (R Z5422 u93 93) u107 107),Z1384,Z1384⟩,⟨Z2345,Z6002,Z2345,Z2345⟩,⟨Z3472,Z6753,Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4903 u12 12),Z683,Z683⟩,⟨Z1604,(R (R Z5542 u93 93) u107 107),Z1604,Z1604⟩,⟨(R Z2637 u52 52),Z6188,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3763,Z6884,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R Z7129 u28 28),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5212 u86 86),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5670 u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2949 121),Z6422,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4556 u107 107),(R Z7441 u80 80),(R u7 Z317 7)⟩,⟨Z1182,(R Z5310 u86 86),Z1182,Z1182⟩,⟨Z2186,(R Z5810 u107 107),Z2186,Z2186⟩,⟨Z3319,Z6626,Z3319,Z3319⟩⟩,⟨⟨(R Z514 u12 12),(R Z4800 u12 12),(R Z7744 u28 28),(R Z514 u12 12)⟩,⟨Z1430,(R Z5443 u100 100),Z1430,Z1430⟩,⟨Z2407,Z6046,Z2407,Z2407⟩,⟨Z3547,(R Z6787 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R Z4943 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5576 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,(R Z6236 u80 80),Z2665,Z2665⟩,⟨Z3823,Z6909,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4240 u86 86) u117 117),Z7180,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5233 u86 86) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1959,(R Z5688 u100 100),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6472,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4632,Z7518,(R u7 Z340 7)⟩,⟨(R Z1232 u86 86),(R (R Z5336 u93 93) u117 117),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2243,(R Z5859 u117 117),Z2243,Z2243⟩,⟨Z3359,Z6706,Z3359,Z3359⟩⟩,⟨⟨Z582,(R Z4832 u12 12),Z7793,Z582⟩,⟨(R Z1473 u61 61),Z5492,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6080,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3644,Z6812,Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z4978 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,(R Z5593 u100 100),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6298 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3860,(R Z6961 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3959 u117 117),(R Z7038 u80 80),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5023 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨Z2850,Z6352,Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4403 u93 93),(R Z7256 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5255 u86 86) u100 100),Z1079,Z1079⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5755 u107 107),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6534 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4738 u12 12),Z7614,(R u65 Z428 65)⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨Z2306,Z5978,Z2306,Z2306⟩,⟨Z3427,Z6737,Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4873 u12 12) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1578,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),Z6138,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,Z6852,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4042 u12 12),Z7092,(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z5197 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5657 u100 100),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6392,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z295,(R Z4470 u100 100),(R Z7400 u80 80),Z295⟩,⟨(R u7 Z1149 7),(R Z5291 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5787,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6580,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R (R (R Z4780 u12 12) u86 86) u117 117),(R Z7694 u28 28),Z483⟩,⟨Z1390,(R (R Z5427 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6014,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z6758,Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4925 u86 86) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u30 Z1609 30),(R Z5550 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2644 116),(R Z6196 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3780,Z6888,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4196 u86 86),Z7141,(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R Z5221 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1924,(R (R Z5674 u100 100) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z6436,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4582,(R (R Z7449 u28 28) u80 80),(R u71 Z321 71)⟩,⟨Z1198,(R Z5315 u100 100),Z1198,Z1198⟩,⟨Z2196,Z5821,Z2196,Z2196⟩,⟨Z3323,Z6640,Z3323,Z3323⟩⟩,⟨⟨Z522,(R Z4812 u12 12),(R Z7750 u28 28),Z522⟩,⟨(R u84 Z1434 84),(R Z5452 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2418,Z6056,Z2418,Z2418⟩,⟨Z3591,Z6793,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),Z4960,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5580 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),Z6252,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3827,Z6925,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4252 u86 86),(R Z7195 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R (R Z5238 u86 86) u107 107),Z1027,Z1027⟩,⟨(R u104 Z1963 104),(R Z5695 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3019 57),Z6492,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4646,(R Z7568 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1248 57),(R Z5340 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z5868,Z2248,Z2248⟩,⟨Z3376,Z6715,Z3376,Z3376⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4839 u12 12) u100 100),Z7802,(R Z593 u80 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5504 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6098,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3651,Z6818,Z3651,Z3651⟩⟩,⟨⟨(R Z784 u12 12),Z4989,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1737,(R Z5599 u107 107),Z1737,Z1737⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6308 u80 80),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,⟨Z3866,Z6968,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3982 u12 12) u86 86),Z7045,(R u1 Z14 1)⟩,⟨Z882,Z5035,Z882,Z882⟩,⟨Z1790,Z5642,Z1790,Z1790⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z6362 u28 28),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),Z7269,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5267 u86 86),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z5760 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3117 116),(R Z6544 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z459,(R Z4746 u12 12),Z7640,Z459⟩,⟨Z1368,Z5401,Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),Z5986,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z6742,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R Z4882 u12 12),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1588,(R (R Z5527 u93 93) u100 100),Z1588,Z1588⟩,⟨(R u116 Z2599 116),Z6168,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3752,Z6860,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),Z7100,(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5203 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1885,(R Z5661 u100 100),Z1885,Z1885⟩,⟨(R u116 Z2917 116),Z6406,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4490 u100 100),(R Z7412 u80 80),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z5299 u86 86) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z5794 u107 107),Z2166,Z2166⟩,⟨Z3256,Z6600,Z3256,Z3256⟩⟩,⟨⟨Z487,(R Z4786 u12 12),Z7712,Z487⟩,⟨Z1421,Z5433,Z1421,Z1421⟩,⟨(R u126 Z2388 126),Z6026,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R Z6769 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z4931 u86 86),Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5556 u93 93) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2649 116),Z6204,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3787,Z6892,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4213 u86 86),Z7149,(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R (R Z5225 u86 86) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5678 u100 100) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6448,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R Z7464 u80 80),(R u71 Z328 71)⟩,⟨Z1206,(R (R Z5328 u93 93) u100 100),Z1206,Z1206⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨Z3335,Z6652,Z3335,Z3335⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4820 u12 12) u93 93),(R Z7763 u28 28),(R Z543 u107 107)⟩,⟨(R u84 Z1438 84),Z5472,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2427,(R Z6064 u28 28),Z2427,Z2427⟩,⟨Z3611,Z6799,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4967 u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5584 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6266,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3833,(R (R Z6936 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4306,Z7219,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R Z5243 u86 86) u117 117),Z1041,Z1041⟩,⟨Z1975,(R Z5699 u100 100),Z1975,Z1975⟩,⟨(R u57 Z3029 57),Z6500,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4666,Z7581,Z387⟩,⟨(R u121 Z1276 121),Z5350,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z5954,Z2256,Z2256⟩,⟨Z3384,Z6719,Z3384,Z3384⟩⟩,⟨⟨(R Z598 u80 80),(R (R Z4844 u12 12) u100 100),Z7819,(R Z598 u80 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5509 u93 93) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u104 Z2491 104),Z6108,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3663,(R Z6829 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4993 u100 100) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1756,Z5610,Z1756,Z1756⟩,⟨Z2828,(R Z6318 u80 80),Z2828,Z2828⟩,⟨Z3881,Z6988,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4002 u12 12) u100 100),Z7065,(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5050,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5647 u117 117),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2876 u103 103),Z6370,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨Z247,(R Z4423 u100 100),Z7289,Z247⟩,⟨(R u7 Z1135 7),(R Z5275 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6556 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z472,(R (R (R Z4770 u12 12) u86 86) u93 93),Z7654,Z472⟩,⟨Z1375,Z5415,Z1375,Z1375⟩,⟨Z2336,Z5994,Z2336,Z2336⟩,⟨Z3449,Z6748,Z3449,Z3449⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4894 u12 12) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1600 u93 93),(R (R Z5531 u93 93) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2629,Z6178,Z2629,Z2629⟩,⟨Z3759,Z6870,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,Z4092,(R Z7118 u28 28),Z35⟩,⟨Z969,(R Z5207 u86 86),Z969,Z969⟩,⟨Z1895,(R Z5666 u100 100),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6414,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4520 u107 107),(R Z7420 u80 80),(R u7 Z313 7)⟩,⟨(R u71 Z1172 71),(R Z5306 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z5805 u107 107),Z2177,Z2177⟩,⟨(R Z3260 u128 128),Z6614,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z491,(R Z4794 u12 12),(R Z7734 u28 28),Z491⟩,⟨(R u84 Z1425 84),Z5438,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2394 126),Z6036,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R (R Z6783 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R Z4938 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5565 u93 93),Z1659,Z1659⟩,⟨Z2656,Z6218,Z2656,Z2656⟩,⟨Z3806,Z6897,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u86 86),Z7155,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5229 u86 86) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 Z1953 104),(R (R Z5683 u100 100) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2962 121),(R Z6456 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4610 u107 107),(R Z7491 u28 28),(R u7 Z335 7)⟩,⟨Z1217,(R Z5332 u93 93),Z1217,Z1217⟩,⟨Z2210,Z5837,Z2210,Z2210⟩,⟨Z3352,Z6670,Z3352,Z3352⟩⟩,⟨⟨Z575,(R (R Z4826 u12 12) u100 100),Z7775,Z575⟩,⟨(R u30 Z1449 30),(R Z5479 u107 107),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2448 u103 103) u107 107),Z6072,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3635,Z6807,Z3635,Z3635⟩⟩,⟨⟨Z772,(R Z4973 u93 93),Z772,Z772⟩,⟨Z1712,(R Z5588 u100 100),Z1712,Z1712⟩,⟨Z2731,Z6284,Z2731,Z2731⟩,⟨Z3840,(R Z6943 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4364,Z7240,(R Z163 u12 12)⟩,⟨Z1049,(R (R Z5247 u86 86) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z5705 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6508,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4706,(R Z7591 u28 28),(R u1 Z401 1)⟩,⟨Z1328,(R Z5356 u100 100),Z1328,Z1328⟩,⟨Z2287,Z5962,Z2287,Z2287⟩,⟨Z3390,Z6724,Z3390,Z3390⟩⟩,⟨⟨Z615,(R (R Z4848 u12 12) u100 100),Z615,Z615⟩,⟨Z1554,(R Z5515 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,Z6835,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z827 1),(R Z4999 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u100 100),(R Z5619 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2832,(R Z6326 u80 80),Z2832,Z2832⟩,⟨Z3885,(R Z6994 u28 28),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),Z7016,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5628 u117 117),Z1768,Z1768⟩,⟨Z2839,(R Z6346 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u84 Z184 84),(R Z4390 u93 93),(R Z7250 u28 28),(R u84 Z184 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5252 u86 86) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2072 104),Z5741,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3057 121),Z6524,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4732,Z7608,(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R Z5373 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5972 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3422,Z6731,Z3422,Z3422⟩⟩,⟨⟨Z625,(R Z4866 u12 12),Z625,Z625⟩,⟨Z1566,(R Z5520 u93 93),Z1566,Z1566⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3713,(R Z6844 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4026 u12 12),Z7084,(R u65 Z23 65)⟩,⟨Z928,(R (R Z5194 u86 86) u93 93),Z928,Z928⟩,⟨Z1833,(R (R Z5654 u100 100) u107 107),Z1833,Z1833⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6380,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R Z4453 u117 117),Z7370,Z288⟩,⟨(R u7 Z1145 7),(R Z5287 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6570,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z479,(R (R Z4776 u12 12) u86 86),(R Z7689 u28 28),Z479⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨Z2346,Z6004,Z2346,Z2346⟩,⟨Z3489,(R Z6754 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z685,(R Z4921 u86 86),Z685,Z685⟩,⟨(R Z1605 u93 93),(R Z5544 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2638 u52 52),Z6190,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3775,Z6885,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4190 u86 86),(R Z7130 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R (R Z5213 u86 86) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5671 u100 100),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2950 121),Z6424,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R (R Z7444 u28 28) u80 80),(R u71 Z318 71)⟩,⟨Z1184,(R Z5311 u86 86),Z1184,Z1184⟩,⟨Z2187,(R (R Z5812 u107 107) u117 117),Z2187,Z2187⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4801 u12 12) u100 100),(R Z7745 u28 28),(R Z515 u12 12)⟩,⟨(R u84 Z1431 84),(R Z5444 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2408,Z6048,Z2408,Z2408⟩,⟨Z3548,(R Z6789 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),Z4950,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2693 116),Z6240,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3824,Z6910,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,(R Z4246 u86 86),Z7181,Z88⟩,⟨(R u84 Z1017 84),(R (R Z5234 u86 86) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R (R Z5689 u100 100) u117 117),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6478,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4633 u117 117),Z7543,(R u7 Z342 7)⟩,⟨Z1235,(R Z5337 u93 93),Z1235,Z1235⟩,⟨Z2244,Z5862,Z2244,Z2244⟩,⟨Z3372,Z6708,Z3372,Z3372⟩⟩,⟨⟨Z586,(R Z4833 u12 12),Z7797,Z586⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5493,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2454,Z6086,Z2454,Z2454⟩,⟨Z3645,Z6814,Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),(R Z4979 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,(R Z5595 u100 100),Z1729,Z1729⟩,⟨(R u126 Z2809 126),(R Z6300 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,Z6963,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3967,Z7039,(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R Z5027 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5635,Z1787,Z1787⟩,⟨Z2856,Z6356,Z2856,Z2856⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4405 u93 93) u117 117),Z7265,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1081 30),(R (R Z5256 u86 86) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5757 u107 107) u117 117),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6536 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4739 u12 12) u100 100),Z7627,(R u65 Z430 65)⟩,⟨Z1361,Z5381,Z1361,Z1361⟩,⟨Z2310,Z5980,Z2310,Z2310⟩,⟨Z3428,(R Z6738 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z647,(R (R Z4874 u12 12) u107 107),Z647,Z647⟩,⟨Z1584,(R (R Z5524 u93 93) u100 100),Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6142,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z6856,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u12 12),Z7096,(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z5198 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5658 u100 100),Z1871,Z1871⟩,⟨(R u116 Z2911 116),Z6398,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4473 u100 100),(R Z7402 u80 80),(R Z296 u86 86)⟩,⟨(R u71 Z1158 71),(R Z5293 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5788,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6586,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4782 u12 12) u86 86),Z7705,Z484⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6016,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,Z6760,Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4927 u86 86),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1614,(R (R Z5551 u93 93) u107 107),Z1614,Z1614⟩,⟨(R u116 Z2645 116),Z6198,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3782,Z6889,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4199 u86 86) u93 93),Z7145,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5222 u86 86) u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1931,(R (R Z5675 u100 100) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6438,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R (R Z7450 u28 28) u80 80),(R u71 Z324 71)⟩,⟨Z1202,(R Z5318 u107 107),Z1202,Z1202⟩,⟨Z2198,Z5827,Z2198,Z2198⟩,⟨Z3324,Z6642,Z3324,Z3324⟩⟩,⟨⟨Z525,(R (R Z4813 u12 12) u93 93),(R Z7751 u28 28),Z525⟩,⟨(R u84 Z1435 84),(R Z5453 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2423,Z6058,Z2423,Z2423⟩,⟨Z3606,Z6794,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z746 71),(R Z4962 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6256 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3828,(R Z6932 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u93 93),(R Z7198 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z5240 u86 86),Z1032,Z1032⟩,⟨(R u104 Z1965 104),(R Z5696 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3020 57),(R Z6494 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4648,Z7572,(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z5344,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,(R Z5869 u117 117),Z2250,Z2250⟩,⟨Z3378,(R Z6716 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z594 u80 80),(R (R (R Z4840 u12 12) u100 100) u107 107),Z7804,(R Z594 u80 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5505 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6100,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3656,Z6822,Z3656,Z3656⟩⟩,⟨⟨Z811,Z4990,Z811,Z811⟩,⟨Z1743,Z5602,Z1743,Z1743⟩,⟨Z2825,(R (R Z6310 u28 28) u80 80),Z2825,Z2825⟩,⟨Z3868,(R Z6972 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3984 u12 12) u86 86),Z7049,(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z5036,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,(R Z5643 u117 117),Z1791,Z1791⟩,⟨(R Z2873 u117 117),(R Z6364 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4418 u93 93),Z7271,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1090 30),(R (R Z5268 u86 86) u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),(R Z6546 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4748 u12 12),(R Z7644 u28 28),(R Z461 u12 12)⟩,⟨Z1370,Z5402,Z1370,Z1370⟩,⟨Z2325,Z5988,Z2325,Z2325⟩,⟨Z3445,Z6744,Z3445,Z3445⟩⟩,⟨⟨Z652,(R Z4887 u12 12),Z652,Z652⟩,⟨Z1589,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1589,Z1589⟩,⟨(R u116 Z2602 116),Z6172,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3754,Z6863,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4076 u100 100),Z7103,(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z5204 u86 86) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1888,(R (R Z5663 u100 100) u107 107),Z1888,Z1888⟩,⟨(R u104 Z2920 104),Z6408,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4506 u100 100),(R (R Z7413 u28 28) u80 80),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5301 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5795 u107 107),Z2171,Z2171⟩,⟨Z3257,Z6602,Z3257,Z3257⟩⟩,⟨⟨Z488,(R (R Z4787 u12 12) u100 100),Z7714,Z488⟩,⟨(R u84 Z1422 84),(R Z5434 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),Z6028,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,Z6775,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4932 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5558 u93 93) u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2651,Z6206,Z2651,Z2651⟩,⟨Z3789,Z6893,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u86 86),Z7151,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5226 u86 86) u93 93) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5679 u100 100) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6450,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4600 u107 107),(R Z7465 u80 80),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z5329 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2206,(R Z5832 u117 117),Z2206,Z2206⟩,⟨Z3337,Z6658,Z3337,Z3337⟩⟩,⟨⟨(R Z544 u107 107),(R (R (R Z4822 u12 12) u93 93) u117 117),(R Z7765 u28 28),(R Z544 u107 107)⟩,⟨Z1439,(R Z5475 u107 107),Z1439,Z1439⟩,⟨Z2430,Z6066,Z2430,Z2430⟩,⟨Z3613,Z6802,Z3613,Z3613⟩⟩,⟨⟨(R Z754 u80 80),(R Z4969 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5585 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6268,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3835,(R Z6938 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4308,Z7220,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5244 u86 86),Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R (R Z5702 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6502,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4693 u117 117),(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5352 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z5956,Z2259,Z2259⟩,⟨Z3385,Z6720,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R (R Z4845 u12 12) u100 100) u117 117),Z7827,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6112 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3665,Z6831,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z821 1),(R Z4994 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1758,Z5615,Z1758,Z1758⟩,⟨Z2829,(R Z6320 u80 80),Z2829,Z2829⟩,⟨Z3882,Z6989,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u12 12),(R (R Z7072 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R Z5052 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5649 u117 117),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R Z2877 u103 103) u117 117),Z6372,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨Z267,Z4425,(R Z7293 u80 80),Z267⟩,⟨(R u7 Z1137 7),(R Z5276 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5779 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z6558 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R (R Z4771 u12 12) u86 86),Z7656,Z473⟩,⟨Z1377,(R Z5418 u93 93),Z1377,Z1377⟩,⟨Z2339,Z5996,Z2339,Z2339⟩,⟨Z3469,(R Z6749 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4897 u12 12),Z657,Z657⟩,⟨(R Z1601 u93 93),(R Z5532 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2632,Z6180,Z2632,Z2632⟩,⟨Z3760,Z6871,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,Z7120,(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R (R Z5208 u86 86) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z5667 u100 100),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4530,(R (R Z7434 u28 28) u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5307 u86 86) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z5806 u107 107),Z2180,Z2180⟩,⟨(R Z3261 u128 128),Z6616,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z492,(R Z4796 u12 12),(R Z7737 u28 28),Z492⟩,⟨Z1426,(R Z5439 u117 117),Z1426,Z1426⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3525,(R Z6784 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z716 7),Z4939,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5571 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z6222,Z2657,Z2657⟩,⟨Z3818,Z6898,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4228 u86 86),Z7157,(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5230 u86 86) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1954 104),(R Z5685 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),Z6460,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),Z7494,(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z5333 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2213,Z5841,Z2213,Z2213⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨Z576,(R Z4828 u12 12),Z7778,Z576⟩,⟨(R u30 Z1450 30),(R Z5480 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6074,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3637,(R Z6808 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z773,(R (R Z4975 u93 93) u117 117),Z773,Z773⟩,⟨Z1714,(R (R Z5589 u100 100) u107 107),Z1714,Z1714⟩,⟨Z2735,Z6292,Z2735,Z2735⟩,⟨Z3854,Z6946,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4369 u93 93),Z7241,(R Z164 u20 20)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5248 u86 86) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1996 7),(R Z5707 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6512,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4707,(R Z7593 u28 28),(R u1 Z402 1)⟩,⟨(R Z1336 u94 94),(R Z5357 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5964,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3412,Z6725,Z3412,Z3412⟩⟩,⟨⟨Z618,(R (R Z4859 u12 12) u107 107),Z618,Z618⟩,⟨Z1555,(R Z5516 u93 93),Z1555,Z1555⟩,⟨(R u57 Z2516 57),Z6124,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3672,Z6836,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R Z5000 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),(R Z5620 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2833,(R Z6328 u80 80),Z2833,Z2833⟩,⟨(R Z3895 u12 12),(R Z7000 u28 28),(R Z3895 u12 12),(R Z3895 u12 12)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,Z7018,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,Z5629,Z1770,Z1770⟩,⟨Z2840,(R Z6348 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z189 u100 100),(R Z4392 u93 93),(R Z7253 u28 28),(R Z189 u100 100)⟩,⟨Z1077,(R (R Z5253 u86 86) u100 100),Z1077,Z1077⟩,⟨(R u104 Z2076 104),(R Z5753 u107 107),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3059 121),Z6530,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4734 u12 12) u86 86),Z7609,(R u65 Z424 65)⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨(R Z2294 u100 100),Z5974,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3424,(R Z6733 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z629,(R Z4867 u12 12),Z629,Z629⟩,⟨Z1574,(R (R Z5521 u93 93) u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6134,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z6845 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4030 u12 12),(R Z7085 u28 28),(R u65 Z25 65)⟩,⟨Z935,(R Z5195 u86 86),Z935,Z935⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5655 u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6386,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z291,Z4462,Z7379,Z291⟩,⟨(R u7 Z1146 7),(R (R Z5288 u86 86) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z5785 u117 117),Z2151,Z2151⟩,⟨Z3211,Z6572,Z3211,Z3211⟩⟩,⟨⟨Z480,(R (R Z4777 u12 12) u86 86),(R Z7690 u28 28),Z480⟩,⟨Z1388,(R Z5425 u93 93),Z1388,Z1388⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨Z3491,Z6756,Z3491,Z3491⟩⟩,⟨⟨Z696,(R (R Z4923 u86 86) u93 93),Z696,Z696⟩,⟨Z1606,(R (R Z5547 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u116 Z2640 116),Z6192,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3776,(R Z6886 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4191 u86 86),(R Z7133 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z5214 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u117 117),(R (R Z5672 u100 100) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4566,(R (R Z7445 u28 28) u80 80),(R u71 Z319 71)⟩,⟨Z1196,(R Z5312 u86 86),Z1196,Z1196⟩,⟨Z2188,(R Z5816 u107 107),Z2188,Z2188⟩,⟨Z3321,Z6632,Z3321,Z3321⟩⟩,⟨⟨(R Z518 u12 12),(R Z4807 u12 12),(R Z7747 u28 28),(R Z518 u12 12)⟩,⟨Z1432,(R (R Z5445 u100 100) u107 107),Z1432,Z1432⟩,⟨Z2413,Z6050,Z2413,Z2413⟩,⟨Z3550,(R Z6790 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R Z4954 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5578 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z6244,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3825,Z6913,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u86 86),(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5235 u86 86) u100 100),Z1023,Z1023⟩,⟨(R u104 Z1961 104),(R Z5691 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6482,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),Z7549,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5338 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5864 u117 117),Z2245,Z2245⟩,⟨Z3373,Z6713,Z3373,Z3373⟩⟩,⟨⟨Z587,(R (R Z4834 u12 12) u117 117),Z7799,Z587⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5498,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2461,Z6090,Z2461,Z2461⟩,⟨Z3647,Z6815,Z3647,Z3647⟩⟩,⟨⟨Z782,Z4981,Z782,Z782⟩,⟨Z1734,(R Z5596 u100 100),Z1734,Z1734⟩,⟨(R u126 Z2812 126),(R Z6304 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3862,Z6964,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3973 u12 12),Z7040,(R u1 Z12 1)⟩,⟨Z859,(R Z5028 u107 107),Z859,Z859⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨Z2860,Z6358,Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4407 u93 93) u117 117),Z7266,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5257 u86 86) u100 100),Z1082,Z1082⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5758 u107 107),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4742 u12 12) u107 107),Z7636,(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5383 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5982,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z6740,Z3430,Z3430⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4875 u12 12) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,(R (R Z5525 u93 93) u100 100),Z1585,Z1585⟩,⟨Z2596,Z6148,Z2596,Z2596⟩,⟨Z3738,Z6857,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4054 u86 86),(R Z7097 u28 28),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5201 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1876,(R (R Z5659 u100 100) u117 117),Z1876,Z1876⟩,⟨(R u104 Z2914 104),Z6400,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4478 u100 100) u107 107),(R Z7403 u80 80),(R Z297 u86 86)⟩,⟨(R u71 Z1161 71),(R Z5296 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5790 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6588,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4783 u12 12) u86 86),Z7708,Z485⟩,⟨Z1392,(R Z5430 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6018,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,Z6761,Z3503,Z3503⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4928 u86 86) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1637,(R (R Z5553 u93 93) u107 107),Z1637,Z1637⟩,⟨(R u116 Z2646 116),Z6200,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3784,Z6890,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4200 u86 86) u93 93),Z7146,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4590 u107 107),(R (R Z7452 u28 28) u80 80),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5326,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2200,(R Z5828 u117 117),Z2200,Z2200⟩,⟨Z3325,Z6644,Z3325,Z3325⟩⟩,⟨⟨Z540,(R (R (R Z4814 u12 12) u93 93) u100 100),(R Z7753 u28 28),Z540⟩,⟨Z1436,Z5466,Z1436,Z1436⟩,⟨Z2425,Z6060,Z2425,Z2425⟩,⟨Z3609,Z6795,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6260,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3829,(R Z6933 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4260 u93 93),Z7211,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R Z5241 u86 86),Z1034,Z1034⟩,⟨(R u104 Z1966 104),(R Z5697 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3021 57),(R Z6496 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4650,(R Z7578 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z5871 u117 117),Z2253,Z2253⟩,⟨Z3380,Z6717,Z3380,Z3380⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4842 u12 12) u100 100),Z7812,(R Z595 u80 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5506,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u104 Z2482 104),Z6102,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3658,Z6823,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),(R Z4991 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5605,Z1746,Z1746⟩,⟨Z2826,(R (R Z6312 u28 28) u80 80),Z2826,Z2826⟩,⟨Z3875,Z6978,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u12 12),(R Z7058 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z5045,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5644,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6366,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4420 u93 93),Z7274,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5270 u86 86),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4750 u12 12),(R Z7645 u28 28),(R Z462 u12 12)⟩,⟨Z1372,Z5410,Z1372,Z1372⟩,⟨Z2330,(R Z5990 u28 28),Z2330,Z2330⟩,⟨Z3446,Z6745,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4889 u12 12),Z653,Z653⟩,⟨Z1597,(R (R Z5529 u93 93) u100 100),Z1597,Z1597⟩,⟨Z2611,(R Z6174 u80 80),Z2611,Z2611⟩,⟨Z3756,Z6865,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,Z7106,(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R Z5205 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R Z5664 u100 100),Z1893,Z1893⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z6410 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4510 u100 100),(R Z7415 u80 80),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R Z5303 u86 86) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R Z5796 u107 107),Z2173,Z2173⟩,⟨(R Z3258 u128 128),Z6604,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z489,(R (R Z4790 u12 12) u107 107),Z7727,Z489⟩,⟨Z1423,Z5435,Z1423,Z1423⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z6780 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4933 u86 86) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5561 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2652,Z6208,Z2652,Z2652⟩,⟨Z3803,Z6894,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4218 u86 86) u107 107),Z7152,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R (R Z5227 u86 86) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1951 104),(R Z5680 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4603 u107 107),(R Z7468 u80 80),(R (R u71 Z333 71) u103 103)⟩,⟨(R u84 Z1213 84),(R Z5330 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R Z5834 u117 117),Z2207,Z2207⟩,⟨Z3341,Z6662,Z3341,Z3341⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4824 u12 12) u93 93),Z7769,(R Z545 u107 107)⟩,⟨(R u84 Z1440 84),(R Z5476 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2431,Z6068,Z2431,Z2431⟩,⟨Z3632,Z6805,Z3632,Z3632⟩⟩,⟨⟨Z761,(R (R Z4970 u93 93) u107 107),Z761,Z761⟩,⟨(R u65 Z1704 65),(R Z5586 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6272,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3837,(R Z6939 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),Z7223,Z141⟩,⟨Z1046,(R Z5245 u86 86),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R (R Z5703 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6504,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4695 u117 117),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5353 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2280,Z5958,Z2280,Z2280⟩,⟨Z3386,(R Z6721 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z602,(R (R Z4846 u12 12) u100 100),Z7829,Z602⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5512 u93 93) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2507,Z6116,Z2507,Z2507⟩,⟨Z3666,Z6832,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z823 1),(R Z4996 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z5616,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2830,(R Z6322 u80 80),Z2830,Z2830⟩,⟨Z3883,(R Z6992 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4014 u12 12) u107 107),(R Z7075 u80 80),(R u65 Z20 65)⟩,⟨Z910,Z5054,Z910,Z910⟩,⟨Z1820,Z5651,Z1820,Z1820⟩,⟨Z2878,Z6374,Z2878,Z2878⟩⟩,⟨⟨Z268,Z4427,(R (R Z7297 u28 28) u80 80),Z268⟩,⟨(R u7 Z1139 7),(R (R Z5277 u86 86) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6560 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z476,(R (R (R Z4772 u12 12) u86 86) u100 100),Z7659,Z476⟩,⟨Z1378,(R (R Z5419 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2342,Z5998,Z2342,Z2342⟩,⟨Z3470,Z6750,Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R Z4899 u12 12) u117 117),Z663,Z663⟩,⟨(R Z1602 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2633,Z6182,Z2633,Z2633⟩,⟨Z3761,Z6878,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,Z7121,(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5209 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R (R Z5668 u100 100) u117 117),Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R Z7436 u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5308 u86 86) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2183,(R (R Z5807 u107 107) u117 117),Z2183,Z2183⟩,⟨Z3317,Z6618,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4798 u12 12),(R Z7740 u28 28),Z493⟩,⟨Z1427,Z5440,Z1427,Z1427⟩,⟨Z2402,(R Z6042 u80 80),Z2402,Z2402⟩,⟨Z3545,(R Z6785 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z4940 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6224,Z2658,Z2658⟩,⟨Z3820,Z6900,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4235 u86 86),Z7160,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1956,(R Z5686 u100 100),Z1956,Z1956⟩,⟨(R u121 Z2964 121),Z6464,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4616 u107 107),Z7505,(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z5334 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2215,Z5842,Z2215,Z2215⟩,⟨Z3355,Z6690,Z3355,Z3355⟩⟩,⟨⟨Z580,(R (R Z4829 u12 12) u107 107),Z7783,Z580⟩,⟨(R u30 Z1455 30),Z5487,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2451 u103 103),Z6076,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3641,Z6810,Z3641,Z3641⟩⟩,⟨⟨Z774,(R Z4976 u93 93),Z774,Z774⟩,⟨Z1723,(R Z5591 u100 100),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6294 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3858,Z6952,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4374 u93 93) u100 100),Z7244,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R (R Z5249 u86 86) u100 100) u107 107),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5713 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6518,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4709 u117 117),(R Z7594 u28 28),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),(R Z5361 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5966,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3413,Z6727,Z3413,Z3413⟩⟩,⟨⟨Z620,(R Z4861 u12 12),Z620,Z620⟩,⟨Z1557,(R (R Z5517 u93 93) u117 117),Z1557,Z1557⟩,⟨(R u57 Z2518 57),Z6126,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z6839 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R Z5001 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),(R Z5622 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2834,(R Z6334 u80 80),Z2834,Z2834⟩,⟨Z3898,Z7009,Z3898,Z3898⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3951,Z7031,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5021 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5631,Z1771,Z1771⟩,⟨Z2848,Z6350,Z2848,Z2848⟩⟩,⟨⟨Z194,(R Z4396 u93 93),(R Z7254 u28 28),Z194⟩,⟨(R u30 Z1078 30),(R (R (R Z5254 u86 86) u100 100) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5754 u107 107),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4737 u12 12) u93 93),Z7611,(R u65 Z427 65)⟩,⟨Z1355,Z5379,Z1355,Z1355⟩,⟨Z2295,Z5976,Z2295,Z2295⟩,⟨Z3425,Z6735,Z3425,Z3425⟩⟩,⟨⟨Z632,(R (R Z4869 u12 12) u107 107),Z632,Z632⟩,⟨Z1577,(R (R Z5522 u93 93) u100 100),Z1577,Z1577⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6136,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3719,(R Z6847 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4038 u12 12),Z7088,(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R (R Z5196 u86 86) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5656 u100 100),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u104 Z2907 104),Z6390,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4467,(R Z7398 u80 80),(R Z294 u86 86)⟩,⟨(R u7 Z1148 7),(R Z5290 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5786,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6576,Z3231,Z3231⟩⟩,⟨⟨Z482,(R (R Z4778 u12 12) u86 86),(R Z7693 u28 28),Z482⟩,⟨Z1389,(R Z5426 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6008,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,Z6757,Z3498,Z3498⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4924 u86 86),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u30 Z1608 30),(R Z5549 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 Z2642 116),(R Z6194 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3778,Z6887,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4192 u86 86),(R Z7134 u28 28),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5218 u86 86) u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5673 u100 100) u107 107),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2952 121),Z6434,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4577,(R (R Z7446 u28 28) u80 80),(R u71 Z320 71)⟩,⟨Z1197,(R Z5313 u93 93),Z1197,Z1197⟩,⟨Z2194,Z5817,Z2194,Z2194⟩,⟨Z3322,Z6638,Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z4811 u12 12),(R Z7748 u28 28),Z519⟩,⟨Z1433,(R Z5447 u100 100),Z1433,Z1433⟩,⟨Z2415,Z6052,Z2415,Z2415⟩,⟨Z3572,(R Z6792 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z4958,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5579 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6248,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3826,(R Z6922 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4249 u86 86),(R Z7194 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R Z5237 u86 86),Z1025,Z1025⟩,⟨(R u104 Z1962 104),(R Z5692 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4644,Z7561,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5339 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2247,Z5866,Z2247,Z2247⟩,⟨Z3375,Z6714,Z3375,Z3375⟩⟩,⟨⟨Z588,(R Z4837 u12 12),Z7800,Z588⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5502,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6092,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3649,Z6817,Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),Z4983,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1735,(R Z5597 u100 100),Z1735,Z1735⟩,⟨(R u126 Z2815 126),(R Z6306 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,Z6965,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u12 12),Z7042,(R u1 Z13 1)⟩,⟨Z864,Z5031,Z864,Z864⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨Z2869,Z6360,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4408 u93 93) u117 117),Z7268,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1087 30),(R (R Z5264 u86 86) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2083,(R Z5759 u107 107),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4745 u12 12),Z7639,Z440⟩,⟨(R Z1364 u28 28),(R Z5388 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5984,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,Z6741,Z3441,Z3441⟩⟩,⟨⟨(R Z650 u93 93),(R Z4877 u12 12),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1586,(R (R Z5526 u93 93) u100 100),Z1586,Z1586⟩,⟨(R u116 Z2598 116),Z6160,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3739,Z6859,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u86 86),Z7099,(R u65 Z30 65)⟩,⟨Z943,(R Z5202 u86 86),Z943,Z943⟩,⟨Z1879,(R Z5660 u100 100),Z1879,Z1879⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6404,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4486 u100 100),(R Z7404 u80 80),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5297 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,(R (R Z5792 u107 107) u117 117),Z2164,Z2164⟩,⟨Z3255,Z6592,Z3255,Z3255⟩⟩,⟨⟨Z486,(R (R Z4785 u12 12) u93 93),Z7709,Z486⟩,⟨Z1393,(R Z5431 u100 100),Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6020,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R Z6764 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4929 u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2647 116),Z6202,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3786,(R Z6891 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4206 u86 86) u100 100),Z7148,(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R (R Z5224 u86 86) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5677 u100 100) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6446,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4592 u107 107),(R Z7461 u80 80),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),(R Z5327 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2202,Z5829,Z2202,Z2202⟩,⟨Z3326,Z6650,Z3326,Z3326⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4816 u12 12) u93 93),(R Z7755 u28 28),(R Z541 u107 107)⟩,⟨(R u84 Z1437 84),Z5471,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2426,(R Z6062 u28 28),Z2426,Z2426⟩,⟨Z3610,Z6798,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R Z4966 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2703 116),Z6264,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3830,(R Z6935 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4286,(R Z7217 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5242 u86 86),Z1038,Z1038⟩,⟨Z1969,(R (R Z5698 u100 100) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3022 57),Z6498,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4654,Z7580,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5348 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,Z5872,Z2254,Z2254⟩,⟨Z3382,Z6718,Z3382,Z3382⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4843 u12 12) u100 100),Z7814,(R Z597 u80 80)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5508,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2485 104),Z6104,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3661,Z6826,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z4992 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z5608 u107 107),Z1755,Z1755⟩,⟨Z2827,(R Z6316 u80 80),Z2827,Z2827⟩,⟨Z3880,Z6984,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u12 12) u93 93),Z7061,(R u1 Z17 1)⟩,⟨Z899,(R Z5047 u117 117),Z899,Z899⟩,⟨(R (R Z1814 u100 100) u103 103),Z5646,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2875 u103 103) u117 117),Z6368,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4421 u100 100),Z7275,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5271 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z469,(R (R Z4768 u12 12) u86 86),Z7652,Z469⟩,⟨Z1373,Z5411,Z1373,Z1373⟩,⟨Z2334,(R Z5992 u28 28),Z2334,Z2334⟩,⟨Z3447,Z6747,Z3447,Z3447⟩⟩,⟨⟨Z654,(R Z4891 u12 12),Z654,Z654⟩,⟨Z1598,(R (R Z5530 u93 93) u100 100),Z1598,Z1598⟩,⟨Z2613,(R Z6176 u80 80),Z2613,Z2613⟩,⟨Z3757,Z6866,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),Z7110,(R u65 Z34 65)⟩,⟨Z958,(R Z5206 u86 86),Z958,Z958⟩,⟨Z1894,(R Z5665 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6412 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4514,(R Z7416 u80 80),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R Z5304 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,(R Z5800 u107 107),Z2175,Z2175⟩,⟨(R Z3259 u128 128),Z6606,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z490,(R Z4792 u12 12),Z7729,Z490⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨(R u126 Z2393 126),Z6032,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6782 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z4934 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5562 u93 93) u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2655,Z6212,Z2655,Z2655⟩,⟨Z3805,Z6895,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4221 u86 86),Z7154,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5228 u86 86) u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u104 Z1952 104),(R Z5682 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2961 121),(R Z6454 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R (R Z4608 u107 107) u117 117),(R Z7470 u80 80),Z334⟩,⟨(R u84 Z1215 84),(R (R Z5331 u93 93) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2209,Z5836,Z2209,Z2209⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨Z574,(R (R Z4825 u12 12) u93 93),Z7772,Z574⟩,⟨Z1443,(R Z5478 u107 107),Z1443,Z1443⟩,⟨Z2437,Z6070,Z2437,Z2437⟩,⟨Z3633,Z6806,Z3633,Z3633⟩⟩,⟨⟨Z762,(R Z4971 u93 93),Z762,Z762⟩,⟨Z1706,(R Z5587 u100 100),Z1706,Z1706⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6280,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3839,(R Z6940 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4324 u100 100),Z7232,(R (R Z162 u12 12) u20 20)⟩,⟨Z1047,(R Z5246 u86 86),Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R (R Z5704 u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6506,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4702,(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5354 u100 100) u107 107),Z1288,Z1288⟩,⟨Z2281,Z5960,Z2281,Z2281⟩,⟨Z3388,Z6723,Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R Z4847 u12 12) u100 100),Z7837,Z609⟩,⟨Z1553,(R Z5513 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6118,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z6833,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4998 u100 100) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),(R Z5618 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2831,(R Z6324 u80 80),Z2831,Z2831⟩,⟨Z3884,(R Z6993 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u12 12),(R Z7079 u80 80),(R u65 Z21 65)⟩,⟨(R Z915 u86 86),Z5056,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6376,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4429,(R Z7300 u80 80),Z269⟩,⟨(R u7 Z1141 7),(R (R Z5283 u86 86) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z6566 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z477,(R (R Z4774 u12 12) u86 86),Z7660,Z477⟩,⟨Z1379,(R Z5421 u93 93),Z1379,Z1379⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨Z3471,Z6751,Z3471,Z3471⟩⟩,⟨⟨(R u30 Z666 30),(R Z4901 u12 12),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1603 u93 93),(R Z5539 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2634 u52 52),Z6184,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,Z6880,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,Z7122,(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5210 u86 86) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u103 103),(R Z5669 u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6420,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4554 u107 107),(R Z7437 u80 80),(R u7 Z316 7)⟩,⟨Z1177,(R (R Z5309 u86 86) u117 117),Z1177,Z1177⟩,⟨Z2185,(R Z5808 u107 107),Z2185,Z2185⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨Z509,(R (R Z4799 u12 12) u93 93),(R Z7741 u28 28),Z509⟩,⟨(R u84 Z1428 84),Z5441,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2404,(R Z6044 u80 80),Z2404,Z2404⟩,⟨Z3546,(R Z6786 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),Z4942,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5575 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6232,Z2659,Z2659⟩,⟨Z3821,(R Z6907 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4236 u86 86),Z7167,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5232 u86 86) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1957,(R Z5687 u100 100),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6468,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4630,Z7508,(R u7 Z339 7)⟩,⟨Z1228,(R Z5335 u93 93),Z1228,Z1228⟩,⟨Z2242,Z5852,Z2242,Z2242⟩,⟨Z3357,Z6698,Z3357,Z3357⟩⟩,⟨⟨Z581,(R Z4830 u12 12),Z7791,Z581⟩,⟨Z1461,Z5488,Z1461,Z1461⟩,⟨(R (R Z2452 u103 103) u107 107),Z6078,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3642,Z6811,Z3642,Z3642⟩⟩,⟨⟨Z778,(R Z4977 u93 93),Z778,Z778⟩,⟨Z1724,(R Z5592 u100 100),Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6296 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3859,Z6955,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4376 u93 93) u100 100),(R Z7248 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R Z5250 u86 86) u100 100),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u104 Z2070 104),Z5715,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3048 121),Z6520,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4716 u117 117),(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨Z1338,(R Z5362 u100 100),Z1338,Z1338⟩,⟨(R Z2291 u107 107),Z5968,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3415,Z6728,Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4863 u12 12),Z621,Z621⟩,⟨Z1558,(R Z5518 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R Z6840 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R Z5003 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5623 u107 107),Z1765,Z1765⟩,⟨Z2836,(R Z6338 u80 80),Z2836,Z2836⟩,⟨Z3931,Z7012,Z3931,Z3931⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36859 ok36859)
