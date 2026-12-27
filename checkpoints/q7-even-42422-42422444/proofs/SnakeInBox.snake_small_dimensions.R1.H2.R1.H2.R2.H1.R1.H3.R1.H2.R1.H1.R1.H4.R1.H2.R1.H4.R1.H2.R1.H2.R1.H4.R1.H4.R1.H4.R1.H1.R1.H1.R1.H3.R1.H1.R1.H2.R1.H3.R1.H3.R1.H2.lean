import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s22535 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702706307989528) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 14630551624) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852101) (lf 828755799320117260) (lf 48933703852101) (lf 48933703852101)) (node (lf 3211535) (lf 7969930297422576746566) (lf 3211535) (lf 3211535))) (node (node (lf 106507) (lf 1053941279320604700) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 15704391766) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 7305604289999667413014) (lf 16040714443) (lf 16040714443)) (lf 3293511)) (node (node (lf 1812111379) (lf 94565516886060) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 12349472816) (lf 1466531) (lf 1466531)) (node (lf 140202699612367) (lf 8781397864592202580000) (lf 140202699612367) (lf 140202699612367)) (lf 810731504870522904)) (node (node (lf 6789122479188201341064) (lf 128655074951222) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325175) (lf 7231889363602151653384) (lf 17114325175) (lf 17114325175)) (node (lf 139654017663182) (lf 8191147095726255112234) (lf 139654017663182) (lf 139654017663182)) (lf 9060515912))) (node (node (node (lf 1204363) (lf 864774698050256920) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 1008918473160179788) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206509461699) (lf 7305793435686459179020) (lf 129206509461699) (lf 129206509461699)) (lf 3391773)) (node (node (lf 95118293049477) (lf 85769423749148) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 128657893654624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 7969741119849947774998) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3473749)) (node (node (lf 46732801187861) (lf 1008905279020531764) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 6124949611188743929864) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025179345) (lf 7969876233336327274528) (lf 123710025179345) (lf 123710025179345)) (lf 85770967351324)) (node (node (lf 14698111123) (lf 105560633049152) (lf 14698111123) (lf 14698111123)) (node (lf 869299194036617376) (lf 999900281473581064) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2023607) (lf 7305793455477668479024) (lf 2023607) (lf 2023607)) (lf 123154362794068))) (node (node (node (lf 4630814725) (lf 119856968663064) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 14630551636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 828752501322055700) (lf 114912724082885) (lf 114912724082885)) (lf 3195179)) (node (node (lf 1695889) (lf 810742496564248620) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 108860778528776) (lf 4228259887) (lf 4228259887)) (node (lf 1540282755513507910) (lf 7969876227838769135638) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 128654940733492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 7231799291609604079624) (lf 12416639129) (lf 12416639129)) (node (lf 15772442787) (lf 882806693040783396) (lf 15772442787) (lf 15772442787)) (lf 98960878764043)) (node (node (lf 87971467575436) (lf 128657491755072) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 8191264170624869285896) (lf 14161633475) (lf 14161633475)) (node (lf 1153061708850118878) (lf 1071964475802632260) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 14630871140))) (node (node (node (lf 1122439) (lf 1144037460855750680) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 17047568468) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 999900282278887444) (lf 5436465227) (lf 5436465227)) (lf 3522869)) (node (node (lf 2214731785) (lf 128654403764268) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 12349259798) (lf 1450033) (lf 1450033)) (node (lf 15034163352) (lf 7674611231267590848538) (lf 15034163352) (lf 15034163352)) (lf 3506545)) (node (node (lf 18143619751945) (lf 98963563511860) (lf 18143619751945) (lf 18143619751945)) (node (lf 12013887643) (lf 6125057697579801018376) (lf 12013887643) (lf 12013887643)) (node (lf 131407411765419) (lf 891813892429758502) (lf 131407411765419) (lf 131407411765419)) (lf 105562176651328)) (node (node (lf 12819112095) (lf 112157031759944) (lf 12819112095) (lf 12819112095)) (node (lf 56630151028807) (lf 6272586616372495335436) (lf 56630151028807) (lf 56630151028807)) (node (lf 3293443) (lf 7674737351848366751806) (lf 3293443) (lf 3293443)) (lf 17047568395)))) (node (node (node (node (lf 286739) (lf 810731501582188568) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 123152013983816) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101460473106039095364) (lf 7969759128750899150860) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 3326223) (lf 8191291228506517274698) (lf 3326223) (lf 3326223))) (node (node (lf 1155211) (lf 819740900799725596) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 128657894621280) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 7231844335302459260950) (lf 1712209) (lf 1712209)) (lf 3490121)) (node (node (lf 12013707411) (lf 1144037462197927980) (lf 12013707411) (lf 12013707411)) (node (lf 20669964308) (lf 13289062470) (lf 20669964308) (lf 20669964308)) (node (lf 1144037465621479582) (lf 891813892027105312) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 83571944095768)) (node (node (lf 7969822190145161576584) (lf 119858982060086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9371810785588483047582) (lf 828759097586614280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 62129856716849) (lf 7305793452179133595690) (lf 62129856716849) (lf 62129856716849)) (lf 15704064011))) (node (node (node (lf 1597587) (lf 83568655663128) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 112157703045196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8634004080183119200394) (lf 7969885229540465754124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 85769423847452) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 128657893752928) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 855785094336987158) (lf 14698569875) (lf 14698569875)) (lf 3408215)) (node (node (lf 99516339658901) (lf 139650056912948) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 7305541231908302716936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 8191246169420499304480) (lf 123710025113761) (lf 123710025113761)) (lf 94567060275244)) (node (node (lf 18143888236557) (lf 105558888316992) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027619828400288) (lf 7969849198544423469064) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2023609) (lf 7969885249331675054128) (lf 2023609) (lf 2023609)) (lf 9060614228))) (node (node (node (lf 13221568645) (lf 83570400591896) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 17047437396) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 7674593213570546450452) (lf 112713566560397) (lf 112713566560397)) (lf 3457325)) (node (node (lf 1302663) (lf 810742498443296812) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 84671790792716) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 7969885235038023893014) (lf 53332287348821) (lf 53332287348821)) (lf 3424613)) (node (node (lf 6715326495144419672198) (lf 1008905279020646452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 8191029983444245594120) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848296484) (lf 1071957877390688292) (lf 195719848296484) (lf 195719848296484)) (lf 98961818288139)) (node (node (lf 2214846491) (lf 105559962189888) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 8781623031379431981064) (lf 55530236715075) (lf 55530236715075)) (node (lf 1148553160883421374) (lf 999907981276201030) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 123154362826848))) (node (node (node (lf 1122313) (lf 128653061914648) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 14630568022) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 7674728321559367811092) (lf 5302214727) (lf 5302214727)) (lf 3309887)) (node (node (lf 5436088337) (lf 918828888829296684) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 114359544709146) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060489244874) (lf 936849887898239002) (lf 122060489244874) (lf 122060489244874)) (lf 3187075)) (node (node (lf 88520954929301) (lf 139650057158708) (lf 88520954929301) (lf 88520954929301)) (node (lf 11946770586) (lf 7305649318299359805448) (lf 11946770586) (lf 11946770586)) (node (lf 1071986469458493610) (lf 7305793449980110340134) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 128655745875979)) (node (node (lf 14966579355) (lf 5772050504) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 8191048000041778364428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023)) (lf 7084252369413516525592)))) (node (node (node (node (lf 1106053) (lf 1053941279052169240) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 15704293448) (lf 106113677893785) (lf 106113677893785)) (node (lf 12175202411205714526218) (lf 7969786150348663422988) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3277079)) (node (node (lf 1155085) (lf 1053947876390469660) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 15705260132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 7969714098252183502870) (lf 62127843418185) (lf 62127843418185)) (lf 3342667)) (node (node (lf 14161207443) (lf 864790089333997620) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 15973417070) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 999900283084193824) (lf 1843297) (lf 1843297)) (lf 83571944243224)) (node (node (lf 1270031589404983306) (lf 139653681692726) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 175926223028256) (lf 7969786148149640167432) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023651) (lf 7674737340853250474026) (lf 2023651) (lf 2023651)) (lf 17046790216))) (node (node (node (lf 872488965) (lf 128653061586968) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 139651667853388) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 828744804740546580) (lf 1679437) (lf 1679437)) (lf 3277089)) (node (node (lf 7527046286980775231620) (lf 1008892085149630492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 15704391780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922882998292) (lf 936849887629803542) (lf 186922882998292) (lf 186922882998292)) (lf 3244383)) (node (node (lf 702645114753925252) (lf 918833286741590068) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 828743704423596040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345441441) (lf 8781587015776552484896) (lf 141302345441441) (lf 141302345441441)) (lf 119858310512651)) (node (node (lf 1279039888305635340) (lf 128655746039872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 7969876220142187741192) (lf 5033746499) (lf 5033746499)) (node (lf 1777849) (lf 882809992917844030) (lf 1777849) (lf 1777849)) (lf 123154362794070))) (node (node (node (lf 11074183301) (lf 139648177979416) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 6845923412) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323533) (lf 7674638249566820237332) (lf 130306155323533) (lf 130306155323533)) (lf 3211569)) (node (node (lf 1695903) (lf 864785692227010604) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 82473304375316) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 6125039693076896153626) (lf 53332287348761) (lf 53332287348761)) (lf 3359079)) (node (node (lf 819742003734659206) (lf 119858847842356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622745) (lf 6125039683181291503624) (lf 12416622745) (lf 12416622745)) (node (lf 196819964190758) (lf 8191237164420267802660) (lf 196819964190758) (lf 196819964190758)) (lf 128654941184052)) (node (node (lf 2080595991) (lf 105560633294912) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 6124994649384040972300) (lf 55531042086981) (lf 55531042086981)) (node (lf 2105569) (lf 972891881070067792) (lf 2105569) (lf 2105569)) (lf 139653009899531))) (node (node (node (lf 79791760533807327459983364) (lf 774704902646890524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450149) (lf 128657893621846) (lf 1450149) (lf 1450149)) (node (lf 7449731143) (lf 7969885233938512265236) (lf 7449731143) (lf 7449731143)) (lf 3473729)) (node (node (lf 11879456909) (lf 94564711563308) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 108862389141536) (lf 11879686289) (lf 11879686289)) (node (lf 999919527894007962) (lf 7674737332057157451802) (lf 999919527894007962) (lf 999919527894007962)) (lf 83571943604235)) (node (node (lf 119307280507017) (lf 864791190724673590) (lf 119307280507017) (lf 119307280507017)) (node (lf 1432179319744348190) (lf 6494001586253917896712) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15906726061) (lf 7674737338654227218470) (lf 15906726061) (lf 15906726061)) (lf 112159246352456)) (node (node (lf 1318945) (lf 15704162376) (lf 1318945) (lf 1318945)) (node (lf 13356253318) (lf 7010483400919983849484) (lf 13356253318) (lf 13356253318)) (node (lf 3227913) (lf 8781541999571487998020) (lf 3227913) (lf 3227913)) (lf 1053928084912439320)))) (node (node (node (node (lf 1597573) (lf 1144014371111223320) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 17047568456) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410282221763) (lf 909828289194442764) (lf 120410282221763) (lf 120410282221763)) (lf 3490073)) (node (node (lf 81000834017446539126980612) (lf 119857237000220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 15705260144) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 7305649325995941199894) (lf 123709085573325) (lf 123709085573325)) (lf 3539277)) (node (node (lf 1220629) (lf 918833285130944564) (lf 1220629) (lf 1220629)) (node (lf 101167217803412) (lf 130855037943876) (lf 101167217803412) (lf 101167217803412)) (node (lf 1585320401457315920) (lf 7674701306558673305632) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 810733703893778460)) (node (node (lf 120407060603027) (lf 119859652919360) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 891813890416492552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859763) (lf 936849889374634032) (lf 1859763) (lf 1859763)) (lf 128656551280651))) (node (node (node (lf 1409392645) (lf 8265060162915189489688) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 6845808724) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 828747003763834900) (lf 44535388872717) (lf 44535388872717)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 139648446529564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 17046569062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 7453340372176197894166) (lf 52232775721031) (lf 52232775721031)) (lf 3408225)) (node (node (lf 810733705035423876) (lf 119858847711284) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107974297) (lf 7969660047360073564168) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564909216) (lf 828755800930730020) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 94565516541963)) (node (node (lf 88521223397517) (lf 128655746056256) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 7674737322161552801800) (lf 15235326147) (lf 15235326147)) (node (lf 141304358887647) (lf 909834889216999492) (lf 141304358887647) (lf 141304358887647)) (lf 9060614230))) (node (node (node (lf 73735) (lf 119856968892440) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 15704309844) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 891813891221798932) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3391797)) (node (node (lf 1140957193) (lf 94563637723180) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 114359142055956) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 7453205266386399789082) (lf 48933972287513) (lf 48933972287513)) (lf 3408241)) (node (node (lf 48929945346069) (lf 1008905279289163828) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515673) (lf 7305631303900850290696) (lf 1515673) (lf 1515673)) (node (lf 130307900334251) (lf 7969930278730879074340) (lf 130307900334251) (lf 130307900334251)) (lf 100064618414134)) (node (node (lf 6375596055) (lf 112155823800392) (lf 6375596055) (lf 6375596055)) (node (lf 13222035588) (lf 7305586270103599759372) (lf 13222035588) (lf 13222035588)) (node (lf 3187075) (lf 1071975470918910040) (lf 3187075) (lf 3187075)) (lf 7517011979))) (node (node (node (lf 10268778629) (lf 810733699665920028) (lf 10268778629) (lf 10268778629)) (node (lf 1450121) (lf 15704293462) (lf 1450121) (lf 1450121)) (node (lf 14966989007) (lf 8781587009179482718228) (lf 14966989007) (lf 14966989007)) (lf 3162439)) (node (node (lf 11879587985) (lf 139649520140332) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 108862657576996) (lf 1482931) (lf 1482931)) (node (lf 123710025195727) (lf 828753601639006240) (lf 123710025195727) (lf 123710025195727)) (lf 123154362793995)) (node (node (lf 119307280490633) (lf 128655074852918) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 7674593206973476683784) (lf 17114341567) (lf 17114341567)) (node (lf 62129856897103) (lf 8191327237512327004198) (lf 62129856897103) (lf 62129856897103)) (lf 9060401224)) (node (node (lf 53328528777241) (lf 123151745466440) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 8781370831999322030092) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195149) (lf 8191327254005001420868) (lf 3195149) (lf 3195149)) (lf 774702703623634968))))) (node (node (node (node (node (lf 286725) (lf 1144008873553002520) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 15705260104) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120437257) (lf 7305676342096147333132) (lf 44535120437257) (lf 44535120437257)) (node (lf 3244303) (lf 8191291226307494019142) (lf 3244303) (lf 3244303))) (node (node (lf 221195) (lf 810733702350274588) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 17047568470) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 7453178242589612261398) (lf 14966972615) (lf 14966972615)) (lf 3342663)) (node (node (lf 1812127763) (lf 119858310971436) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 107763951239216) (lf 1466515) (lf 1466515)) (node (lf 140202699612319) (lf 828759099197227040) (lf 140202699612319) (lf 140202699612319)) (lf 819738704125280280)) (node (node (lf 7969714099905612644488) (lf 100063075008566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325167) (lf 7453250292487068925960) (lf 17114325167) (lf 17114325167)) (node (lf 139654017663150) (lf 882806693443436586) (lf 139654017663150) (lf 139654017663150)) (lf 6711476235))) (node (node (node (lf 1335435) (lf 1053947876122034200) (lf 1335435) (lf 1335435)) (node (lf 7084274890716363292816) (lf 112157702930508) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 129207314800843) (lf 7969876222341210996748) (lf 129207314800843) (lf 129207314800843)) (lf 3440925)) (node (node (lf 112710479093893) (lf 139648446300188) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 123152819322976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123159329751184) (lf 7231916392896497319958) (lf 123159329751184) (lf 123159329751184)) (lf 3490133)) (node (node (lf 99516071190675) (lf 98962757976116) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841239) (lf 6272523563778688778248) (lf 105015642841239) (lf 105015642841239)) (node (lf 141302345490649) (lf 8191237162221244547104) (lf 141302345490649) (lf 141302345490649)) (lf 128653329661963)) (node (node (lf 8043492070650799079562) (lf 139650862219328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 1071957875511640072) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114783927) (lf 7674728336952530599984) (lf 17114783927) (lf 17114783927)) (lf 123151745449995))) (node (node (node (lf 9463472261) (lf 1008889885857841176) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 14630568020) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 7674584206371291693076) (lf 130306155323595) (lf 130306155323595)) (lf 3244331)) (node (node (lf 1302667) (lf 981883686356418604) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 114358336749576) (lf 7449485359) (lf 7449485359)) (node (lf 1540282755513507862) (lf 8191237156723686408214) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3539297)) (node (node (lf 84023517438318590189256710) (lf 98963563380788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515703) (lf 7305586267904576503816) (lf 1515703) (lf 1515703)) (node (lf 128658095751330) (lf 891813892295540772) (lf 128658095751330) (lf 128658095751330)) (lf 918833285130780683)) (node (node (lf 86321998758028) (lf 1008911876358930496) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 7969930263337716285448) (lf 15235375299) (lf 15235375299)) (node (lf 1153061708850118846) (lf 909835988728627270) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 15705260167))) (node (node (node (lf 1237127) (lf 83570400722968) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 17046569044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1071957876316946452) (lf 5436465223) (lf 5436465223)) (lf 3359031)) (node (node (lf 3288473609) (lf 94565516771372) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 107762206408726) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 7305703371390492999706) (lf 122610245066907) (lf 122610245066907)) (lf 3539313)) (node (node (lf 48929945329673) (lf 139650057142324) (lf 48929945329673) (lf 48929945329673)) (node (lf 12752142506) (lf 6272631650169745866760) (lf 12752142506) (lf 12752142506)) (node (lf 129207851638955) (lf 936849888703545382) (lf 129207851638955) (lf 129207851638955)) (lf 105562176667712)) (node (node (lf 14966595743) (lf 128656551280712) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 828747003226963980) (lf 56630687899719) (lf 56630687899719)) (node (lf 3318163) (lf 7969885257028256448574) (lf 3318163) (lf 3318163)) (lf 17046757488)))) (node (node (node (node (lf 548883) (lf 8264952076524132401176) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 128657893621832) (lf 106113677910169) (lf 106113677910169)) (node (lf 12101460469257547055112) (lf 8191120057635816423436) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3162391) (lf 8191327257303536304202) (lf 3162391) (lf 3162391))) (node (node (lf 1269899) (lf 864776895194464284) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 123159932960864) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412361) (lf 7305631311597431685142) (lf 53331750412361) (lf 53331750412361)) (lf 3162443)) (node (node (lf 14161191059) (lf 139653681610796) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 13557497930) (lf 169328347742228) (lf 169328347742228)) (node (lf 9371954918371161129118) (lf 909828290536620064) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 83571944112152)) (node (node (lf 7969822190145161560200) (lf 1144037462869016630) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 7231916385199915925512) (lf 1581121) (lf 1581121)) (node (lf 202317723713616) (lf 7674728333653995716650) (lf 202317723713616) (lf 202317723713616)) (lf 15704612936))) (node (node (node (lf 1597603) (lf 119856968564760) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 139651667755084) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8634058124478226456714) (lf 8191246158425383026700) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 139648446398492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 139653682036832) (lf 130303739125901) (lf 130303739125901)) (node (lf 119860928987282) (lf 882806692101259286) (lf 119860928987282) (lf 119860928987282)) (lf 3424599)) (node (node (lf 99516071190661) (lf 918833285667848244) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 7674476113383164837896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 7674755349754201849888) (lf 141302345490593) (lf 141302345490593)) (lf 918828887084204043)) (node (node (lf 15944730714125) (lf 119859653017664) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (node (lf 2105561) (lf 8191246178216592326704) (lf 2105561) (lf 2105561)) (lf 7516880907))) (node (node (node (lf 10000375941) (lf 139648177963032) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 123152013983828) (lf 12148056227) (lf 12148056227)) (node (lf 130305886871693) (lf 7305676346494193844244) (lf 130305886871693) (lf 130305886871693)) (lf 3506477)) (node (node (lf 1433735) (lf 819749695013699628) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 107761535320076) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 8191246163922941165590) (lf 48934106603593) (lf 48934106603593)) (lf 3457381)) (node (node (lf 711652314142883974) (lf 128654940749876) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526453) (lf 828747002958528520) (lf 12953526453) (lf 12953526453)) (node (lf 195719848296484) (lf 7305793448880598712356) (lf 195719848296484) (lf 195719848296484)) (lf 98962757812235)) (node (node (lf 2214846487) (lf 128655746170944) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 828743704692031500) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105599) (lf 1071965575314260038) (lf 2105599) (lf 2105599)) (lf 123152013983755))) (node (node (node (lf 40133852209157) (lf 139653681446936) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450151) (lf 17047437398) (lf 1450151) (lf 1450151)) (node (lf 6375989323) (lf 7969876226739257507860) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 5436219409) (lf 94563772039212) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 96767761055776) (lf 11879702701) (lf 11879702701)) (node (lf 122060489244826) (lf 1071957876719599642) (lf 122060489244826) (lf 122060489244826)) (lf 3219847)) (node (node (lf 119307280507029) (lf 128654940962868) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 7674584199774221926408) (lf 1564735) (lf 1564735)) (node (lf 1062978719843958954) (lf 7674728331454972461094) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 105562176880704)) (node (node (lf 12819095703) (lf 14630420552) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 6125039685380314759180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795)) (lf 702645110390882328)))) (node (node (node (node (lf 1138821) (lf 810731503327019032) (lf 1138821) (lf 1138821)) (node (lf 123705863938201) (lf 7517012040) (lf 123705863938201) (lf 123705863938201)) (node (lf 1486230763086635018) (lf 855785093665898508) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 3293463)) (node (node (lf 42334217805837) (lf 918820090991411228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 14630649956) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8781370837496880168982) (lf 62128917192781) (lf 62128917192781)) (lf 3440973)) (node (node (lf 12013756563) (lf 864790090139303988) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918116) (lf 108864805060676) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332690018385) (lf 1071957877122252832) (lf 53332690018385) (lf 53332690018385)) (lf 83571944325144)) (node (node (lf 87421711769747) (lf 918839882200711232) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 8191147077034557440008) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2023635) (lf 7969885246033140170794) (lf 2023635) (lf 2023635)) (lf 112159246417996))) (node (node (node (lf 1409359877) (lf 83570400493592) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 14630436948) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 7305586274501646270484) (lf 44535388921925) (lf 44535388921925)) (lf 3195173)) (node (node (lf 139275) (lf 1053965468576776220) (lf 139275) (lf 139275)) (node (lf 1062946280693907620) (lf 17047568484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522401300) (lf 972878684648833046) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277151)) (node (node (lf 810733705035423890) (lf 918833286875807796) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653868811560468630) (lf 7231790284410349322248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345375905) (lf 8191327234213792120864) (lf 141302345375905) (lf 141302345375905)) (lf 1008900880973791243)) (node (node (lf 1279038238836817932) (lf 139650862317632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 8191237149027105013768) (lf 13356277955) (lf 13356277955)) (node (lf 140753998905528) (lf 891817192172601406) (lf 140753998905528) (lf 140753998905528)) (lf 9060515926))) (node (node (node (lf 13221666949) (lf 1008926173499752472) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 15704293460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886822541) (lf 7969786154746709934100) (lf 130305886822541) (lf 130305886822541)) (lf 3244337)) (node (node (lf 1695919) (lf 1053947877464211500) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 87970862596116) (lf 16040468655) (lf 16040468655)) (node (lf 48934106505241) (lf 828750302701420570) (lf 48934106505241) (lf 48934106505241)) (lf 3457383)) (node (node (lf 1253401) (lf 119858847858740) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 828750301493461000) (lf 12953526425) (lf 12953526425)) (node (lf 196819494158374) (lf 7674737337554715590692) (lf 196819494158374) (lf 196819494158374)) (lf 98963563118603)) (node (node (lf 4228112411) (lf 139650862465088) (lf 4228112411) (lf 4228112411)) (node (lf 13691822274) (lf 6272568601973985820684) (lf 13691822274) (lf 13691822274)) (node (lf 2105537) (lf 999913478834339920) (lf 2105537) (lf 2105537)) (lf 139653010251872))) (node (node (node (lf 9740205138888510980100) (lf 774704903452196892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515685) (lf 123152819290198) (lf 1515685) (lf 1515685)) (node (lf 7449862223) (lf 8191246162823429537812) (lf 7449862223) (lf 7449862223)) (lf 3506497)) (node (node (lf 14026940557) (lf 94564845781036) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 114359947362336) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 7969885237237047148570) (lf 1826911) (lf 1826911)) (lf 105562176487435)) (node (node (lf 88520954912905) (lf 1053947878135300150) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575607) (lf 828753600028393480) (lf 12953575607) (lf 12953575607)) (node (lf 15906480301) (lf 7969885243834116915238) (lf 15906480301) (lf 15906480301)) (lf 9060384840)) (node (node (lf 35736342749213) (lf 7516880968) (lf 35736342749213) (lf 35736342749213)) (node (lf 13826056326) (lf 7305631306099873546252) (lf 13826056326) (lf 13826056326)) (node (lf 3260681) (lf 7969903274725300846660) (lf 3260681) (lf 3260681)) (lf 702645112269930520)))) (node (node (node (node (lf 1204359) (lf 864774696171208728) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 17046569032) (lf 106113677861009) (lf 106113677861009)) (node (lf 129206375243971) (lf 936849886958714892) (lf 129206375243971) (lf 129206375243971)) (lf 3162395)) (node (node (lf 95118293082253) (lf 1008892084880998428) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 17047568602) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 7969732112650693017622) (lf 123709085556881) (lf 123709085556881)) (lf 3375445)) (node (node (lf 29139004497941) (lf 98961684234292) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 114362497499206) (lf 1499191) (lf 1499191)) (node (lf 1585320401457315872) (lf 8781505950983259668512) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 810733698323546123)) (node (node (lf 14698127515) (lf 1008911876090298432) (lf 14698127515) (lf 14698127515)) (node (lf 141300197744817) (lf 909828288926007304) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728691) (lf 972878686393663536) (lf 1728691) (lf 1728691)) (lf 139651667558411))) (node (node (node (lf 2483134469) (lf 918817893578801176) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 15704178772) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104516) (lf 828750302298767380) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3260711)) (node (node (lf 1187975) (lf 139648446545948) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 17047568496) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 7674701301061115166742) (lf 52232775720983) (lf 52232775720983)) (lf 3440993)) (node (node (lf 30238650343447) (lf 1008905279020630068) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 5903633718300100444168) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 7969759141945038684196) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 139649519812619)) (node (node (lf 86322065875085) (lf 105560633163840) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 7969885227341442498568) (lf 13624729795) (lf 13624729795)) (node (lf 141304358887615) (lf 936856486981271620) (lf 141304358887615) (lf 141304358887615)) (lf 17046757462))) (node (node (node (lf 188423) (lf 1008889886126374936) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 7517028436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062962225558880396) (lf 909828289731313684) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3424565)) (node (node (lf 2214731789) (lf 94563771940908) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 118757188632596) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 7674566195271317061658) (lf 53332287234073) (lf 53332287234073)) (lf 3441009)) (node (node (lf 18143619768329) (lf 1053965470187388980) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259563) (lf 7674566185375712411656) (lf 12819259563) (lf 12819259563)) (node (lf 130307900137643) (lf 8191327236412815376420) (lf 130307900137643) (lf 130307900137643)) (lf 1008906381149601846)) (node (node (lf 6375858207) (lf 119860458258504) (lf 6375858207) (lf 6375858207)) (node (lf 13691822212) (lf 7969669056758351577100) (lf 13691822212) (lf 13691822212)) (node (lf 3195139) (lf 1071978769453793374) (lf 3195139) (lf 3195139)) (lf 17046757476))) (node (node (node (lf 10268844169) (lf 810733700471226396) (lf 10268844169) (lf 10268844169)) (node (lf 1515657) (lf 7517012054) (lf 1515657) (lf 1515657)) (node (lf 16040730831) (lf 5903651740395191353366) (lf 16040730831) (lf 16040730831)) (lf 3211591)) (node (node (lf 14027071633) (lf 119858310856748) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 122056797306916) (lf 12148170915) (lf 12148170915)) (node (lf 140202833862875) (lf 7010510433512864399392) (lf 140202833862875) (lf 140202833862875)) (lf 17046757387)) (node (node (lf 119309428007061) (lf 139650191130678) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117047) (lf 7969741112153366380552) (lf 140200686117047) (lf 140200686117047)) (node (lf 62129856897071) (lf 828759099868315690) (lf 62129856897071) (lf 62129856897071)) (lf 14630838344)) (node (node (lf 53330676293661) (lf 15704178760) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 828752500785184780) (lf 48933703852103) (lf 48933703852103)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301)) (lf 774702704428941336))))) (node (node (node (node (node (lf 548869) (lf 810731500642664472) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 14630649928) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166948361) (lf 7453250294686092181516) (lf 48933166948361) (lf 48933166948361)) (node (lf 3260687) (lf 8191327255104513048646) (lf 3260687) (lf 3260687))) (node (node (lf 352267) (lf 1144013271868014620) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 17046569046) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 828750302432985110) (lf 16040714439) (lf 16040714439)) (lf 3408201)) (node (node (lf 10134659219) (lf 128657491591212) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 118759067680816) (lf 1482805) (lf 1482805)) (node (lf 1144037465621479630) (lf 855785095008075808) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 864774700399067160)) (node (node (lf 7969822190145161576596) (lf 139650191228982) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325151) (lf 7674611221371986198536) (lf 17114325151) (lf 17114325151)) (node (lf 131407344681134) (lf 891813892698193962) (lf 131407344681134) (lf 131407344681134)) (lf 9060532296))) (node (node (node (lf 1597579) (lf 918817891968155672) (lf 1597579) (lf 1597579)) (node (lf 8264866511433774596240) (lf 119860458553420) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314768067) (lf 8191237151226128269324) (lf 129207314768067) (lf 129207314768067)) (lf 3473693)) (node (node (lf 112711552835717) (lf 85768618541084) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 139653009932384) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734800) (lf 7305703369191469744150) (lf 123159329734800) (lf 123159329734800)) (lf 3539285)) (node (node (lf 99516339626131) (lf 128654940635188) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 828739306377019400) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179297) (lf 7674737335355692335136) (lf 123710025179297) (lf 123710025179297)) (lf 139648445939723)) (node (node (lf 1286173) (lf 918839882737614912) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 7305766411889671651336) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2105591) (lf 7969876242132420296752) (lf 2105591) (lf 2105591)) (lf 9060515924))) (node (node (node (lf 10000343173) (lf 83569595285528) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 15705260116) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 7969732111551181389844) (lf 114912724082829) (lf 114912724082829)) (lf 3391789)) (node (node (lf 1433739) (lf 810742497772208172) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 118756383326216) (lf 3154468903) (lf 3154468903)) (node (lf 1540279456911376406) (lf 7453376400973216923670) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3375461)) (node (node (lf 84023517546408279848181766) (lf 139650057011252) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639129) (lf 7674521149379438624776) (lf 12416639129) (lf 12416639129)) (node (lf 23891583044) (lf 936849888569327652) (lf 23891583044) (lf 23891583044)) (lf 98965106884660)) (node (node (lf 87971467526284) (lf 1008911876493148224) (lf 87971467526284) (lf 87971467526284)) (node (lf 8338874188302428700867) (lf 8191291192222633558024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153061708849987774) (lf 936857586492899398) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 15705260043))) (node (node (node (lf 1368199) (lf 139648178094104) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 123159932829782) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 7674701299961603538964) (lf 6376005711) (lf 6376005711)) (lf 3424567)) (node (node (lf 5435957257) (lf 139649520042028) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 93468823470106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 882806692369694746) (lf 122610245001371) (lf 122610245001371)) (lf 3252619)) (node (node (lf 48930482233353) (lf 128654940880948) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752142490) (lf 828752500516749320) (lf 12752142490) (lf 12752142490)) (node (lf 1071986469458690250) (lf 972878685722574886) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 119859652853771)) (node (node (lf 10671579287) (lf 112157702848584) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 7305604284502109274124) (lf 56630687883331) (lf 56630687883331)) (node (lf 3350935) (lf 8191246185913173721150) (lf 3350935) (lf 3350935)) (lf 17046568971)))) (node (node (node (node (lf 548899) (lf 810731502521712664) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 139653009899592) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101460473106039095304) (lf 828759097855049740) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 3211543) (lf 8191327260602071187536) (lf 3211543) (lf 3211543))) (node (node (lf 1400971) (lf 864776895999770652) (lf 1400971) (lf 1400971)) (node (lf 15772016811) (lf 139653010899040) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434569) (lf 7453205264187376533526) (lf 62127843434569) (lf 62127843434569)) (lf 3195211)) (node (node (lf 10403111059) (lf 819754094939258932) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 13960151120) (lf 169328347742228) (lf 169328347742228)) (node (lf 1144037465621381278) (lf 936849888300892192) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 1008889888475185176)) (node (node (lf 1269787) (lf 139650191360054) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 7305703361494888349704) (lf 35738356162593) (lf 35738356162593)) (node (lf 202317723713584) (lf 7969876238833885413418) (lf 202317723713584) (lf 202317723713584)) (lf 9060614216))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857742872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 139651667771468) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8634058123378647646346) (lf 7969930265536739541004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3211553)) (node (node (lf 7527046280383705464964) (lf 85768618557468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 7517028452) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 891813891356016662) (lf 48933972254741) (lf 48933972254741)) (lf 3342681)) (node (node (lf 99516339626117) (lf 918833285802065972) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7969624018563054534664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345441489) (lf 8781559994178788212768) (lf 141302345441489) (lf 141302345441489)) (lf 94567060373548)) (node (node (lf 18143888187405) (lf 105559827841088) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7453367386077380771848) (lf 4765294659) (lf 4765294659)) (node (lf 2105529) (lf 7969930285327948841008) (lf 2105529) (lf 2105529)) (lf 17046757460))) (node (node (node (lf 11074117765) (lf 1008889885857857560) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 128657893621844) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 828759098391920660) (lf 130306155323589) (lf 130306155323589)) (lf 3522861)) (node (node (lf 1695879) (lf 1144014372453400620) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 108861046964236) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603545) (lf 7969930271034297679894) (lf 48934106603545) (lf 48934106603545)) (lf 3506533)) (node (node (lf 819738705199775878) (lf 98963563397172) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 7231817306008113594376) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 7674728330355460833316) (lf 61029808136231) (lf 61029808136231)) (lf 128654941151284)) (node (node (lf 4228128799) (lf 105560633278528) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 5682272791614206427148) (lf 55530505183301) (lf 55530505183301)) (node (lf 17249067233) (lf 936859785516154954) (lf 17249067233) (lf 17249067233)) (lf 128657893621771))) (node (node (node (lf 40133852274697) (lf 139648178192408) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368201) (lf 123152013983830) (lf 1368201) (lf 1368201)) (node (lf 7449731147) (lf 8191237155624174780436) (lf 7449731147) (lf 7449731147)) (lf 3408193)) (node (node (lf 9731940489) (lf 119858310840364) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 12349341728) (lf 12953460911) (lf 12953460911)) (node (lf 122060489179290) (lf 7305793443383040573466) (lf 122060489179290) (lf 122060489179290)) (lf 3416479)) (node (node (lf 88520954929289) (lf 139653681676340) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732417495893667069982) (lf 7969732104954111623176) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1071985919098699946) (lf 7969876236634862157862) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 139650862735424)) (node (node (lf 14966579351) (lf 123151745450056) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 6272613637970259607564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761)) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204357) (lf 1144013271599579160) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 17046470728) (lf 106113677893777) (lf 106113677893777)) (node (lf 120410416455883) (lf 882806691430170636) (lf 120410416455883) (lf 120410416455883)) (lf 3326231)) (node (node (lf 80999653353768227677749252) (lf 85767544700956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 17047437412) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 828752501456273430) (lf 62128917192777) (lf 62128917192777)) (lf 3457357)) (node (node (lf 14161240211) (lf 864790090273521716) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918100) (lf 114362363281476) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332690018337) (lf 7305766425083811184672) (lf 53332690018337) (lf 53332690018337)) (lf 139648178380824)) (node (node (lf 10671595675) (lf 105558754000960) (lf 10671595675) (lf 10671595675)) (node (lf 175926222913568) (lf 855785093397463048) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023603) (lf 882806693846089776) (lf 2023603) (lf 2023603)) (lf 112159246549068))) (node (node (node (lf 2483101701) (lf 139648177864728) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 123151745466452) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 7674521155976508391444) (lf 44535388921869) (lf 44535388921869)) (lf 3162407)) (node (node (lf 385055) (lf 1144037461124186140) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 17046569060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 186922681532436) (lf 999900282413105174) (lf 186922681532436) (lf 186922681532436)) (lf 3318163)) (node (node (lf 810731505810817156) (lf 1053954475070947380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 7305577260705321746440) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214564909264) (lf 828753601907441700) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 94567060504620)) (node (node (lf 1279039888305586188) (lf 119859653034048) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 8781532959386884407304) (lf 13624713411) (lf 13624713411)) (node (lf 2105581) (lf 972881985465417790) (lf 2105581) (lf 2105581)) (lf 9060532310))) (node (node (node (lf 13221798021) (lf 119856968794136) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7517012052) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 855785094202769428) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3309873)) (node (node (lf 7600842271574581133446) (lf 864785693971841068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 12349243412) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 7010483408616565243930) (lf 53332287332425) (lf 53332287332425)) (lf 3285391)) (node (node (lf 18143619768341) (lf 128657491656756) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581241) (lf 7010483398720960593928) (lf 1581241) (lf 1581241)) (node (lf 131407546245323) (lf 7969885242734605287460) (lf 131407546245323) (lf 131407546245323)) (lf 139650056749067)) (node (node (lf 6375596059) (lf 128655746269248) (lf 6375596059) (lf 6375596059)) (node (lf 112163408068740) (lf 7010438364923710062604) (lf 112163408068740) (lf 112163408068740)) (node (lf 17248821441) (lf 1071971072872398928) (lf 17248821441) (lf 17248821441)) (lf 9060532324))) (node (node (node (lf 9740205143287027277830) (lf 774704903586414620) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351817) (lf 139653009899606) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 7969930269934786052116) (lf 14027448523) (lf 14027448523)) (lf 3522881)) (node (node (lf 10805715081) (lf 128654403862572) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 118757993938976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1576312652513787934) (lf 7969930273233320935450) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 9060286475)) (node (node (lf 101715631349909) (lf 100061195862070) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575599) (lf 7231871349203642138632) (lf 12953575599) (lf 12953575599)) (node (lf 130307833036972) (lf 8191246172719034187814) (lf 130307833036972) (lf 130307833036972)) (lf 5637734411)) (node (node (lf 53330676293663) (lf 17046339656) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453701) (lf 7453205258689818394636) (lf 44535120453701) (lf 44535120453701)) (node (lf 3293449) (lf 7969930296323065118788) (lf 3293449) (lf 3293449)) (lf 1144000077459849240)))) (node (node (node (node (lf 1335431) (lf 7527136356769936703512) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 112157702914124) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314784459) (lf 972878683977744396) (lf 129207314784459) (lf 129207314784459)) (lf 3195163)) (node (node (lf 112710479126669) (lf 85768618442780) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 17047437424) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123159329751244) (lf 7231871356900223533078) (lf 123159329751244) (lf 123159329751244)) (lf 3391829)) (node (node (lf 46731190542357) (lf 98961818452020) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 118761215164496) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457250336) (lf 7305793446681575456800) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770967253020)) (node (node (lf 10671579283) (lf 105559827742784) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 936849886690279432) (lf 141300197744801) (lf 141300197744801)) (node (lf 135255098540210) (lf 1071957878195994672) (lf 135255098540210) (lf 135255098540210)) (lf 9060401236))) (node (node (node (lf 4630618117) (lf 918817894384107544) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 7516897364) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 7674566191972782178324) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3309863)) (node (node (lf 1302673) (lf 139648446627868) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 81372987424776) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 7305793441184017317910) (lf 48934106488855) (lf 48934106488855)) (lf 3473761)) (node (node (lf 47830836387863) (lf 98962758074420) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 6124994647185017716744) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214162190496) (lf 828759099465662500) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 864790088797028363)) (node (node (lf 88521223348365) (lf 139650862334016) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8191246156226359771144) (lf 14161600707) (lf 14161600707)) (node (lf 140204310257855) (lf 972885284000301124) (lf 140204310257855) (lf 140204310257855)) (lf 17046355979))) (node (node (node (lf 319495) (lf 1053965468308340760) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 17046487124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027648652) (lf 936849887495585812) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3473717)) (node (node (lf 3288473613) (lf 119858310742060) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 87970996813846) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565912) (lf 7305658335394219212826) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3457393)) (node (node (lf 48930482233367) (lf 98962892423220) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259547) (lf 7969714090555602108424) (lf 12819259547) (lf 12819259547)) (node (lf 131407411962059) (lf 7305703377987562766374) (lf 131407411962059) (lf 131407411962059)) (lf 139650191679542)) (node (node (lf 10805829787) (lf 1008918473160097864) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 8781325796003048243212) (lf 56629748359235) (lf 56629748359235)) (node (lf 3227907) (lf 7305793463174249873470) (lf 3227907) (lf 3227907)) (lf 17046470667))) (node (node (node (lf 684626317392527492) (lf 810733701544968220) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 828759099600830600) (lf 17046470742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 828747003898052630) (lf 13893198023) (lf 13893198023)) (lf 3227975)) (node (node (lf 14027202705) (lf 1008900880974135340) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 12349390886) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862863) (lf 7674593220167616217120) (lf 140202833862863) (lf 140202833862863)) (lf 702645113813434392)) (node (node (lf 119307817394313) (lf 119858981929014) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292335) (lf 8191102041038283653128) (lf 12819292335) (lf 12819292335)) (node (lf 140203773485263) (lf 7305703380186586021930) (lf 140203773485263) (lf 140203773485263)) (lf 14630871112)) (node (node (lf 53330676293657) (lf 17046356040) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 7969732107153134878732) (lf 44535120453641) (lf 44535120453641)) (node (lf 3326221) (lf 7969903275824812474438) (lf 3326221) (lf 3326221)) (lf 981879286967664664))))) (node (node (node (node (node (lf 155659) (lf 810731501447970840) (lf 155659) (lf 155659)) (node (lf 88521357631641) (lf 17047437384) (lf 88521357631641) (lf 88521357631641)) (node (lf 48933703852041) (lf 7674611223571009454092) (lf 48933703852041) (lf 48933703852041)) (node (lf 3293455) (lf 8781623065464292442182) (lf 3293455) (lf 3293455))) (node (node (lf 614411) (lf 819740899725983772) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 123159932862560) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 7010483406417541988374) (lf 16040845519) (lf 16040845519)) (lf 3457353)) (node (node (lf 10403094675) (lf 1053965469650518060) (lf 10403094675) (lf 10403094675)) (node (lf 20669964324) (lf 13154844740) (lf 20669964324) (lf 20669964324)) (node (lf 1008928926708908190) (lf 882806692772347936) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 83571943997464)) (node (node (lf 7969822186296669536392) (lf 139650191245366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200551833759) (lf 8191120055436793167880) (lf 140200551833759) (lf 140200551833759)) (node (lf 139654017433774) (lf 972878685991010346) (lf 139654017433774) (lf 139654017433774)) (lf 15704580168))) (node (node (node (lf 1335443) (lf 83568521445400) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 139652608131148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8043708269824413548682) (lf 7674737324360576057356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3490077)) (node (node (lf 112711552966797) (lf 128653330120732) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 139653009948768) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 7969786155846221561878) (lf 14698569923) (lf 14698569923)) (lf 3359063)) (node (node (lf 86321931657349) (lf 98963563282484) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 7231754255613330292744) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490641) (lf 7969885240535582031904) (lf 141302345490641) (lf 141302345490641)) (lf 864785690750451723)) (node (node (lf 18143888236565) (lf 918839882871832640) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231053472) (lf 7674701293364533772296) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2023641) (lf 7674737344151785357360) (lf 2023641) (lf 2023641)) (lf 15704162315))) (node (node (node (lf 11074084997) (lf 128653061685272) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 14630649940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 7231871355800711905300) (lf 130305886871749) (lf 130305886871749)) (lf 3440941)) (node (node (lf 1695883) (lf 1053941280394346540) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 81373255860236) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 7674737329858134196246) (lf 1777753) (lf 1777753)) (lf 3391845)) (node (node (lf 100615985504407) (lf 119858847727668) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 7969669054559328321544) (lf 12953526453) (lf 12953526453)) (node (lf 23891583012) (lf 972878685588357156) (lf 23891583012) (lf 23891583012)) (lf 98961684070411)) (node (node (lf 1302559) (lf 1053965470992695360) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8191327221019652587528) (lf 1613893) (lf 1613893)) (node (lf 1153061708313116862) (lf 972886383511928902) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 17047437323))) (node (node (node (lf 1630343) (lf 139648178110488) (lf 1630343) (lf 1630343)) (node (lf 1368229) (lf 14630551638) (lf 1368229) (lf 1368229)) (node (lf 7449747535) (lf 7305793440084505690132) (lf 7449747535) (lf 7449747535)) (lf 3244351)) (node (node (lf 3288604689) (lf 918828887755554860) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 111061009776666) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410684874907) (lf 891813891624452122) (lf 120410684874907) (lf 120410684874907)) (lf 3449251)) (node (node (lf 10330573015638421454868) (lf 98963563528244) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12752076954) (lf 7231862342004387381256) (lf 12752076954) (lf 12752076954)) (node (lf 1071986469458690218) (lf 7305766428382346068006) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 105559827677195)) (node (node (lf 12819095707) (lf 139651667558472) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 7453178237092054122508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3449251) (lf 7969930293024530235454) (lf 3449251) (lf 3449251)) (lf 6346382606463792283672)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810731502655930392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 6845923400) (lf 88521223381137) (lf 88521223381137)) (node (lf 1663051) (lf 7674638245168773726220) (lf 1663051) (lf 1663051)) (node (lf 3227927) (lf 8781623070961850581072) (lf 3227927) (lf 3227927))) (node (node (lf 1663115) (lf 864776897073512476) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 14630568036) (lf 15771984035) (lf 15771984035)) (node (lf 53331750395977) (lf 7674566193072293806102) (lf 53331750395977) (lf 53331750395977)) (lf 3244363)) (node (node (lf 12013723795) (lf 1053942380442861620) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 14497022040) (lf 99517816152213) (lf 99517816152213)) (node (lf 1144036915530023070) (lf 972878685319921696) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 83571944226840)) (node (node (lf 10404098780955983101962) (lf 139650191376438) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028272) (lf 7674638242969750470664) (lf 175926223028272) (lf 175926223028272)) (node (lf 202317723467824) (lf 7453376411968333201450) (lf 202317723467824) (lf 202317723467824)) (lf 17046757448))) (node (node (node (lf 1089541) (lf 83569595187224) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 139653681872972) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 8191327223218675843084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244321)) (node (node (lf 7527046286980976582794) (lf 139648446414876) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 17046487140) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922882998340) (lf 909828289865531414) (lf 186922882998340) (lf 186922882998340)) (lf 3211615)) (node (node (lf 6641530511650192507012) (lf 981896881033019444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 8190984947447971807240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622460577) (lf 7969930276531855818784) (lf 123709622460577) (lf 123709622460577)) (lf 94567060389932)) (node (node (lf 1279039888305635348) (lf 105559962058816) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 7674728314962298044424) (lf 5033730115) (lf 5033730115)) (node (lf 17248755897) (lf 8191327243009885143088) (lf 17248755897) (lf 17248755897)) (lf 17046339595))) (node (node (node (lf 13221601413) (lf 128653061701656) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 139653009899604) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 7231916391796985692180) (lf 114912724033677) (lf 114912724033677)) (lf 3178801)) (node (node (lf 1433759) (lf 864785691287486508) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 111060070252556) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348809) (lf 8191327228716233981974) (lf 53332287348809) (lf 53332287348809)) (lf 3539301)) (node (node (lf 819742003801809030) (lf 139650057027636) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1515701) (lf 7969687068957837836296) (lf 1515701) (lf 1515701)) (node (lf 196819964190790) (lf 7969876235535350530084) (lf 196819964190790) (lf 196819964190790)) (lf 128654940471307)) (node (node (lf 6375612447) (lf 139650862448704) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 5903633720499123699724) (lf 55531042054213) (lf 55531042054213)) (node (lf 17249067201) (lf 972888582535184458) (lf 17249067201) (lf 17249067201)) (lf 123154362925152))) (node (node (node (lf 9739988966106397196292) (lf 6641602571436743295004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 123152148201558) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 7674737328758622568468) (lf 6375989319) (lf 6375989319)) (lf 3440961)) (node (node (lf 10805715085) (lf 1008900880974118956) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 107762877497376) (lf 12953460909) (lf 12953460909)) (node (lf 120410617757850) (lf 7453376403172240179226) (lf 120410617757850) (lf 120410617757850)) (lf 3383707)) (node (node (lf 119307817394327) (lf 864791188845625398) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732417495893667069982) (lf 6272640657369000624136) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15906726093) (lf 7453376409769309945894) (lf 15906726093) (lf 15906726093)) (lf 139650862153739)) (node (node (lf 14966841503) (lf 6711574600) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 828750301761896460) (lf 113263053914246) (lf 113263053914246)) (node (lf 3211529) (lf 8191246189211708604484) (lf 3211529) (lf 3211529)) (lf 702645111464624152)))) (node (node (node (node (lf 1335429) (lf 7084369463003828371480) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 15704391752) (lf 123705863938193) (lf 123705863938193)) (node (lf 129206509478091) (lf 891813890684928012) (lf 129206509478091) (lf 129206509478091)) (lf 3408153)) (node (node (lf 81000833945388945089052676) (lf 85767678918684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 17047437414) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 7231862349700968775702) (lf 62128917192721) (lf 62128917192721)) (lf 3490125)) (node (node (lf 7748434236364146507923) (lf 1053947878001082420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 118760409858116) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332689952801) (lf 7453340377673756033056) (lf 53332689952801) (lf 53332689952801)) (lf 774704900767711243)) (node (node (lf 10537361555) (lf 105558888218688) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389089) (lf 882806691161735176) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859795) (lf 891813893100847152) (lf 1859795) (lf 1859795)) (lf 112156897542155))) (node (node (node (lf 4630585349) (lf 918817892505059352) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 6711590996) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 7969669061156398088212) (lf 42336231399437) (lf 42336231399437)) (lf 3211559)) (node (node (lf 647199) (lf 85768752889884) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 17047568486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522401300) (lf 1071957876451164182) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3342687)) (node (node (lf 810733704834072708) (lf 1144026467618357300) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 7674512142180183867400) (lf 12416639157) (lf 12416639157)) (node (lf 1013431976446263456) (lf 7305658340891777351716) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 128654403534859)) (node (node (lf 88521223397525) (lf 105559827857472) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 7453376393276635529224) (lf 14161584323) (lf 14161584323)) (node (lf 2097388) (lf 891820490707484740) (lf 2097388) (lf 2097388)) (lf 15704178699))) (node (node (node (lf 1105927) (lf 128657491427352) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 17046470740) (lf 56628540137507) (lf 56628540137507)) (node (lf 936861435992506508) (lf 882806691967041556) (lf 936861435992506508) (lf 936861435992506508)) (lf 3375413)) (node (node (lf 1187857) (lf 918828887084433452) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 107762072190996) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 7305631313796454940698) (lf 53332287332377) (lf 53332287332377)) (lf 3375473)) (node (node (lf 13745439023113) (lf 119858847940660) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 7231844327605877866504) (lf 12953526425) (lf 12953526425)) (node (lf 131407546245291) (lf 8191246171619522560036) (lf 131407546245291) (lf 131407546245291)) (lf 864791193073483830)) (node (node (lf 4228112407) (lf 139653681774656) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 7231799293808627335180) (lf 112163408068740) (lf 112163408068740)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371)) (lf 15704293387))) (node (node (node (lf 9731907717) (lf 774704904660156444) (lf 9731907717) (lf 9731907717)) (node (lf 1515697) (lf 6845923414) (lf 1515697) (lf 1515697)) (node (lf 14027448519) (lf 8191291198819703324692) (lf 14027448519) (lf 14027448519)) (lf 3547567)) (node (node (lf 14026940553) (lf 94565516869676) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 12349374500) (lf 12282405043) (lf 12282405043)) (node (lf 12913153249393488019486) (lf 828752502127362080) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 9060401163)) (node (node (lf 119307817394325) (lf 119858981830710) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575583) (lf 7305658325498614562824) (lf 12953575583) (lf 12953575583)) (node (lf 1957999) (lf 7969930279830390702118) (lf 1957999) (lf 1957999)) (lf 9328820296)) (node (node (lf 35736342732825) (lf 14630436936) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 7674566187574735667212) (lf 48933166964805) (lf 48933166964805)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765)) (lf 6641602569237720039448)))) (node (node (node (node (lf 1597575) (lf 864774696976515096) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 139651667624012) (lf 123708011454617) (lf 123708011454617)) (node (lf 120410416439491) (lf 1071957875780075532) (lf 120410416439491) (lf 120410416439491)) (lf 3244315)) (node (node (lf 112711552868493) (lf 128653330022428) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 123152148234336) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912791199888) (lf 7305658333195195957270) (lf 114912791199888) (lf 114912791199888)) (lf 3424597)) (node (node (lf 46732801155093) (lf 119858847612980) (lf 46732801155093) (lf 46732801155093)) (node (lf 170428463505430) (lf 130856380121176) (lf 170428463505430) (lf 170428463505430)) (node (lf 1585320401054597152) (lf 7674728328156437577760) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 85771235688476)) (node (node (lf 14698143899) (lf 128655745941568) (lf 14698143899) (lf 14698143899)) (node (lf 141300197630113) (lf 972878683709308936) (lf 141300197630113) (lf 141300197630113)) (node (lf 2089207) (lf 7305766433879904206896) (lf 2089207) (lf 2089207)) (lf 14630420491))) (node (node (node (lf 2483200005) (lf 83568655761432) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 17046356052) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 7969714097152671875092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162411)) (node (node (lf 1433745) (lf 810742495758942252) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 12349145096) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7674728322658879438870) (lf 52232641372183) (lf 52232641372183)) (lf 3490145)) (node (node (lf 47832447000599) (lf 98962892292148) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 828744803935240200) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 7969786163542802956324) (lf 15772442819) (lf 15772442819)) (lf 98965106786356)) (node (node (lf 87971467575444) (lf 119859653148736) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235342531) (lf 7969903241739952013320) (lf 15235342531) (lf 15235342531)) (node (lf 140203773386943) (lf 999906881764573252) (lf 140203773386943) (lf 140203773386943)) (lf 14630551563))) (node (node (node (lf 581639) (lf 1008889886931681304) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 15704391764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 972878684514615316) (lf 1695823) (lf 1695823)) (lf 3506485)) (node (node (lf 5435957261) (lf 1008900880974020652) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 90170020102166) (lf 16040583343) (lf 16040583343)) (node (lf 15101272217) (lf 7305676349792728727578) (lf 15101272217) (lf 15101272217)) (lf 3482023)) (node (node (lf 48929945346057) (lf 128654940864564) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819194011) (lf 8191075019440519381000) (lf 12819194011) (lf 12819194011)) (node (lf 131407411962027) (lf 882806693175001126) (lf 131407411962027) (lf 131407411962027)) (lf 105562176553024)) (node (node (lf 10805829783) (lf 112156897542216) (lf 10805829783) (lf 10805829783)) (node (lf 47834058006599) (lf 5903651734897633214476) (lf 47834058006599) (lf 47834058006599)) (node (lf 3260675) (lf 7453376422963449479230) (lf 3260675) (lf 3260675)) (lf 15704391691))) (node (node (node (lf 1138699) (lf 810733701679185948) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 17046487126) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 7010456384819777716246) (lf 14966972619) (lf 14966972619)) (lf 3260743)) (node (node (lf 1543675923) (lf 128654403878956) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 111062083518506) (lf 1499315) (lf 1499315)) (node (lf 140202833862815) (lf 7969741125347505913888) (lf 140202833862815) (lf 140202833862815)) (lf 774702707851493400)) (node (node (lf 119309428072601) (lf 100062269702198) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819292319) (lf 828755799051681800) (lf 12819292319) (lf 12819292319)) (node (lf 140203773485231) (lf 7969786166841337839658) (lf 140203773485231) (lf 140203773485231)) (lf 123154362794056)) (node (node (lf 53330676293649) (lf 123159932829768) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964745) (lf 7305658327697637818380) (lf 48933166964745) (lf 48933166964745)) (node (lf 3162383) (lf 8191264204709729747014) (lf 3162383) (lf 3162383)) (lf 8264916047727113371672))))))
set_option maxRecDepth 524288 in
private def p22535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a198c4a31d9a127a194c3290b2a0cc2374c25f1d3e0fa2373c0811d2d1b960408e768bef02042fb46df80ba21fa187c053061d001602f80048dab072c74646d383963ae2368c1cb1d651b260408eba85070b14141407380b201ca037c05900dd01c602c807084b7017412d4099810202620c7c083031d0646041819087d3017c1f443e780be0f9a1f6c05f07d90fae02f83ea84bf017412f414380b6050a0a2c05b0289050602d81408823021c2084413810e104a04bc081012d1aae37386aa8ccb1b9c33246c18dce1b22322c6ed0c89188637686208bbb1b942ee468b8dd23ada2ebc6e90bad19de374868a8ceb19dc33a46618cee1982326c6770c9918a633b86288d7f1b0435f46a38d821a8a34bc6c10d2d1a2636086888c4f1b0431346cb8dbe1b4a34ac6df0d291a1e36f86868d6f1b7c36546b38dde1b42335c66b0d6d1ab633586ac8c671b5435946318daa18c22edc6eb0bb5177e3758632801f177c00745dd8bba003a2edc5db001d175e2eb800e9d5b038402c8eac9d13040c02d8e889c93023472442d5811a0b52712c0fb1c49109e04784268163022405840ad811202b2214c08f085110b6047842c84c701941314291811a0a420a4c06302910546031815080fb018403e40ab811202aa054c089015102be04480ae8297018c0a54115811604520d1c08b03450fc603383f087e7019c1f94e31877638c276ac0491c5538560328e149da717342db4ead9d5a01ba31dc1df00c605a431d4ed18a7e00b2767c105029b018c0a646498dbe1922320c0e30c813b362288e1e9d970d1c1294ec983be053e031814e9d8f175470c4ec583c614941124e1b8a4a1ad60f1850c8d2303ec24f46698d6a19a231ec66b0d21186e374861a8bc3003c2f0863c8c9f012470d40b9817216243274e778536037473b425d80ba0972302c60501713b0e07e847901a917de2fb80989d830bb406a4ebf8cf217b2371c6e30cee19d41ca487f90fe02e2346c6eb0d1910ae047842a9d2702e47498142885f023c2174ebd863a3a0a75dc0310131190e2f88642812b17dc04a46098c1202e22ffc0b90bfe1ba42f680729d7301640ad81429d6f17fc05c464f8c9e0ba275ac0591d69194e2f8865280eb016403a4eb5806a01ba759c15b01c20afc7414e9980b23a2a741c0591d321ad431e825b0012000c7414e9980b217d43098e9890ff21fc12f461f8c1e187a758c0d309453abe03181ed029517de2fb80b88c03180405c4ead9d420802755c5f10bf50a0604282808c6f183c31742ad811203c415686369d53087c29e47f18fe220444a0811d11011fc63f8811b023e229a3f8c84702421fc22f0c6b50bc13a9e1d18175074d181e30380b88d3b1bb434e4ea584e20e8a751c47b01a918d607686348dbb02f406186dc8643018c0f58321029118fe374863e8c731b9431c4ea18c5e17c637285f08c8301743204e9d82b60802748c273056538de0228e368c8300cc03745f98dd617e231bc04d01510a0e042805d04623a7414186370dd6190243fce910c711a0e10c83a88bef17fc37485f685cf037414d82e68c6b022402180a88bcb21dc43f8245116d178e02180450385176634180b90bca1822002c6350c7a17642f185ed0d020012301c6030171001600280728cfb1b9433e4e9f8c7a1ad43404e9d8462097274dc1031d1d3a66037800102813a5e04a82e50ca317e437586509d2b11d406a4e8f9d1e02e2307c6e50c1d3a4e3078e918dca180a747c6051c6a050232ac5e30ca9001600283e88c171ba43054e8d80b600d4070815b1d1701bc73ac0b91cea17b273fce7f0c693a260e881409d0f1ba431a461d8dd61872742c47f0a1d19e637486788c5718ac101463b820a0522308c6110daa18ea741c14100de3a063058e7f8dd217b273ec5e30c7939ee07482009cf318f405c85e30c0d39de17280b90c9f193c73ac6e90bfd39ce13883a88dbb012c05445e98bd21b72738c4950a3139be0fc851a8cb31bb432c44c187c61302736c2f7062939ae069850c9cd316842e9833f0b6508de11b802c9ccf146c732c6bb0d3e12c22f5c6bf0bd619cc1c84e638252397a730c1fd0721198e37786629cbf0be41a883148cb71a7437686b88bcf196c1c885e70cdd397609f831e9cb7174c1aa85b29cb3188c34fc6e70d3d395e2cf85c29cab04fc0b346198bd61862353c4c10d371a6c37786a69ca70d941b38301052139463118e4f8dce196a726c0270052150a725c09d042e0702724c23f05b20a42723c215013a0702722c4d1027e130a16ac2d5052112962b7841d08a9127624e80c10949390e26584ae9c830d941b4808d046a0b5c1484e3f811e11f41dd842e9c7b0d1c1894e3b817a03042834e398182034411243ef80ce0fba71bc06101ea05cc03e4e358daa1842719c2f9062508e606380cd005908de11b82390b3938c6033847d07dd14162cf85049c5f03d40ef816d044538b624380d4861f00a41db83b9026e0c3c2ce4e2b81ea01840be807c9c530414098422d817603241144227845a02f41134e278b3e16ca712c5291c4711e42514e2185a6161a70fc5330b6d387629385b68a1317542db45058a1203442824e1b80c203dc03e46c78dda1b1a70cc5730b6d045608a81a29c2f0b8c2c74e1584760b541314e13899e123c708429d85c60a72708c3e30811) (ReplayFast.packedGroup 6 0x1c467f1900d2012033406480bb00ce01940318061045609dc13984a3201e2f0c6668d771c0235646978dad02b63fb415f86f10e220f8436a4cff80ca018c0308b7b1942056c67f500fa01e40443d884db0ef1404626884d30efd403e3868707099e1c2a806c3552011402e033806300c22f1c5a484bd177940267f18061200e2e847f1900700c6019c6eb8dc9196a0ffc25e8778a00f033406490070b961432803c0cd0192401a7ffc0cd019202ec03181531ffe402c0af8165196a4024642500b9ffe054c06680c90176018c6eb8cb302b6343c804c22b0ba6401e2d9859f0a193ffe0a980cd019202ec0308fff0456174c2d9859f0a1a2e827ffcfff00c60184802cb9f02ba2cfa800cffd20022cc403180612007055459f500180c63ff47ffc06116a53ff67fe815b02c230c27fecc3b02ae32127fdc15719613fe61a187589fef056c6884ff59b9215346ed4ff380ce37227f1c5b11fc53fc60cd81be9fdf1d6c0fe87569fdb1dfc38381fd0ebd1c660ad816118691c0638c87009fd70194031838105fe0cca7f4c06700c601846568b9902b634227f3c7110e0e0f8c3854fe580ca018c17b832e9fc7033405d84a316193c9e7de8f269fc303347efc0bb09453f76032806306f60ca27edcfd90d3639127ecc11f1ea90016002825c9faf08bc165825c9fab010c076807c831f0344060816f0455040608081ab031d3f4e2d185c29fa30b0c06e86029f9f0a4c14b829117093f3602d81d90c0d3f2e07781b901513f261e1859c82d305a40a54fc7822205427e2c4810aba0f0c214487d9e4214ea3a2c74510fa1fbc08f88a490fb046c09088448e8b203443e811d12791c860318061043e060a380c6fd0e12048438047198e8a1c6408f87208e8b047408d87449cdb16841a185b2861712cc352866106150ce619c8e6c9f23168c1bd8f909f870f342a24fc19f4219741854fbf83c23d8a7dec3cf1e6d3eee36c858e9f7307040df804b01593ede20e845a9cb316d420b8458856b15cc05382b4836b06d472c84b49f6b37045d183f91b95357e5b98d5f07f2358236dc6c10db53ece2a38f3d9e7a1b3a7d8ce4f060d3ebe14d8c009f5b023c04584ec9f5709141854fa9843e06127d3c21f07513e961e885449f471a8c2574c3987a212ba5e5cc3b187206a45e54fa18d6e151a7cfc6b70cb93e66044808b1f313e7608c81c29f37023c04584fb09d93e6610c81c09f2f13342584f9589623e4e18486610d493e462e785c49f1f1adc2a24f8d84de0ea27c5c04f015908fe11e823f0b393e2602e822f0bad0fae2a683ea9f0f040c1404f85810e11ac3454f838592076c3014f8182560c627bfc0f91efb078406a4447888e16da7bdc0f91ef3078c06a4f779b7a100c6e84f7598ba100c62b4f73890a0fca7b8c04700f93dbe02a8ed69edb3d8c06a808b06d11e567b68771079e1e527b6c3d107961e027b5c0311ed310d404b4f6780a204d27b2c1d10206063a7b1c08d05ae0352749c56f0acd0a0602d8e92846308c41404f6180aa00b27afc5cd0b813d760f2810d02a13d6e05381c49eaf3d5c1d44f59890e38827abcec30a793d5626484b09ea71acc3624f518d8e151a7a7c4df0a713d3617783a89e970d3c18a4f4982520c527a3c24d062504e62e985b6826704e400a81328c43188435c4f4586760cb27a1c2d707113d0624385869e7f03cc25043db8ba60d5c2d943d387a600641ed4f3d8cc20c1a79dc3590b653ce617c83689e6f1b1c2a24f358102021478f4f3385f20c5a798c34906313cbe0cd81c29e5b0a241b44f2b84320e92794c41d09d13c9e35c85189e4b164c2744f23833613aa790c2170412035278fc2e3053d3c762aa85b687230dac1c84f1b8512159a78cc17b037d3c5e14483629e2b08d41484f13810e02047874f11868e38ca787c493087916f60cd84eb0b7a0d920d8c083010207ec0d84f0d89021612312c6950c493c2e043846d0d153c2604480ef01a93c1e72380d501120702782c04f01553c0e215842f076a117276fc0fb1dbd3c062fc867a981f039406c80e3181d3afe1f48ebf00e50db6160838d0c0e19a41b64eff81ba10dc01e85f69dfb36946d484051b4136961fc83ff1b493bee23d85849df3022c27e84fb01aa006c0d14ef78ae6116a08ac4e302293bd61c681cd1d593bce0eb831d028139de07182c5046239da06fc0df007a10e404c45318a6216da778c1eb02953b462a08ed09c1311e42864dfb9c1211942378dfa9c1338242318dfe9ddf0b4417a43bf877e0ef42ce4eed90fe0f52775c39f0b6d3ba613c8b9a9cff08bc75a8e7f04b53b9e17b83129dcb15bc2b54ee381b23b86018806e9dbf14a41144edd86ee0352761c2d103de3b0a716c1ef1c590f9e1d683e69db704140a84ed98406025c2fc862c9daf21fc1ec4ebb890e3aea716c2df1c593b3624183f29d433a841014ebb8b7e3ada71ac3070cb219b41c7400f828638d4007433181de0cc275cc02b07ad18de28a84bb040618dc0a1462b8d1618aa75bc2df0b0d39de14b80311ced190e32182809d6707ac0a74e9f87660fba74bc1eb020a0522746c56f0b6d3a262df82df07113a062f8806e9cef0a04321806e9c4f15c415a487f87720edc2ce42af809a0abc22980ac8ddf01bc7408e888b770b7c2dd83888ddb172c71346eb857e1b9e06e803b0536)) (q (ReplayFast.packedGroup 6 0xfdc5d983fb178a1e9606680bb0eb716dc2efc44d093d0c4600680610622177c290852f0a5a2e845af80610eb609dc5c9475b80c601845a481cb01ce033405d849f00c233fc5d985b7086201840328b7d057e019c5de80cb00ae007422185730ade11445e08291165e11a45c3803d0e130a5c2fb45df86221c242ef83f50eb51e4e67f8b968eb7018400f80110b62404a2efc3110bbd1c663ca8793079a1e92387c5a31fd51c263da8311801a0cf47c383110e31110e06680bb0886127a188c3f908060f1c0338063062214842978dc9199634a40bd815b0a4b1c241e7870e8623019c031801b0022335c7018cc702f6149409a81311a4a0c440d280e102b6072c3ad8d528e33003419e8f8700ce007c00887d50a421c640bd8ad88e3300347c3833d0faa1484033801f00221c6456cc3d91fde36ea38cc33d001a3e1c3ea85210a4a2b6438c80e100ce018c00d8011026a04c418881a519fe30d41fe8cbd1866352a61ac0e100c632fc6a68c3383961d6a56cc067003e00441ec8ad8984b34341fe8d0895b334741fe8d1e8fab007c00887d515b20ff41ec8df70a5e348a56cc067003e00441ec8dee8fab1c6403380630036004407087d51b92332c0bd81cb026a04c418881a50eb6355a3eac71907fa1f5429680cd019602ec00d8011003a33fc6df817b026a16dc188849f08a215cc2b78d51184a1bfc148827705360a646c047d599fe37da3adcea11d691c6600f801107b2019c031871907fa37bc65e85250fa91c6638c8df7197e14940ad8d1e8e3314842978cc302b6348a375cdbb0a4236fa112c0c90176019c0ba8225045606940de838b0dd630a237ac06700ca35cc8068d7087d735542038d52867b0cf40338061166a0fac6378c59080e16c463843eb80c2019c19e8b3518e6018c619800d0a4214a4638818302be1c2c2658708867b0fac1fe8f8715b23f8463b83ff07fa032405d806500c630d462e8c4918ea1bd4386815b187a08ac1cb833d18ca0c743ad46f58e320d4c13b86f518a12b661f583f907fe0ff46368ad900c601842908529186e30fc0c1815b1fcd31b667f8c6c9f1f007c00883d49673057425e870a966f2ce41fd8b369f0f14440064ac3853617da2efc0611585091e117803501c2056c03785ef0612177c2a282469d7f0b2475e4c7984ee36b2621c25d0636383a38cc27318851bd60328c49057e038c1178063186a032437a8c3d0e32072c3688eb51d7a0c6c2f68c651d0e3a2412e854d18f11bd606480bb0de93a960188e8a9ccf32ac0ad8d0699f332cc0ad8d0e99af3714599c3f91b752b065608cd703562fca560c1ad034e2f923eac15b1a391f2620e85648f6b01840338ac08f0b15cc053845c8e230e5c11546f582fe08aa2ecc3b10821175e0e88f868983196418343eb80c22af21f2c2450a95003638887b50b6200340338061003e00441f28b9907b23fba1f2c061003e00441fe83f52025095e7f78b98801b1ed42d585a70b62131c388800d0e0e1dfc3b9877909821b34370877f0912007c008878d07b2124c1f28770801b1ed42d385b100ca018c006813b85fe0cba006c0c904ae02ec0a9822b0f6a16c4388806700ca018c03080570dea3fb43ac8d0919f22d4c6428d1108c60c74072813b027e34147448d13059617641f54003801a000c75f44c180c6018435186bf1eaa146c08c81f10301095e1aa87b504ae04642eb87cf098e1e143c087d50f6613043d247858bae1e3412b81190bae1ea43da84c70f091e861e785448baf1c443da82570232131c2eb877f0f421f243c2c3cf096712cc34dcf8f0d41175e00f80110ba60f6408c85a70912125424987730ee21de47aa86a10d6e17a41f2c781019a032403280610a8e090c13e82e10b1a15dc3c787870b821294283425784ae1c4400f801107ca0f6459944c189821a6c7aa43e584ae401c3da84c700c60184383877f0ee606040f88e6684af40440198fff202a0184031818104221c44072900700ce015c7528dc9196a0ff407f86f50ee601c43bc871d0f0a17b41f281210bae1cfc12b8fe50eb13a9607285d3019a0324033801f002214347ee83d91fde1e1475290170b7e3ed2752c7730e3a048439f8ea506313ed6019806700c6018402b8dcb196e3ed46e080ff0dea01c43ac83ad0bda095c2eb50178ba615dc1bc8e56a02b019457e5011a00e018c03090110e0e1dcc0c082110e3a048472f873ea023018400f80112022404e1ec8b96a0231c44033806107ea2e62804c061172d2cce0338b3318cf0ff42018c669667019c0308b3507ea2cca800c06300c24002803c1531fff13843da4ff385f20c527f7c3fd080636da67fc01f00220f625e4c11f096d1ed68048ff30e223ffc5e4900706aa0d0c3da4bc980ce01845e383fd1c091ed606480bb0456018c030901119fe404c5a38b5d1fde04fc18e8ba91d122f243da501380ce018c1fe8cc902b6349a808c70d092a1c4a7ffd0091fe6032405d80630e0e3ffc1aa834304563fb43ac8c91027e1de2804cff306b2401c6eb4ff38e22403c1ac900720123fcc80584070ee53fce3bc83fb1fe53f962d0833b1fc94036033806500c20fec2038b76a013402426484d50ef140263bf84cb0f613f8e7cf85448e2340241ac87109793019c0308bc90a9a2eea707c0c900ce018c6668e01063a15346f38e891c1d) (q (ReplayFast.packedGroup 6 0x33405d806700c6018413b84270a4e2e6459f8b9f07ee2e5c25185df0bef387c5a44527884e033405d806700c6018425184471b8e32b420284bb02be36dc38585df08db387c0c44447884e018c03083f907fe32cc6de84bf0bbe387c0c48cf90e15109e0338b5706230c441ff83e187fa3742188cdc7048f101c6e2413d80c601845ae8bc3168e145c25f87b0816f003418883e1048e0ff41ff813d016e09dc6e840b787f20ffc05b87a5067b09dc6de413d87c2091c19e800d062204f21ebc2451f810c36122830d1f3e152a09ec0b7027a0ffc1fc80cd019602ec032806300ae00742db85df1bf233046b68da50a52110c07182bf1a42127c6f981cb086215cc2b7845108d20a4461187091b1904f61ff83f907fa01940318057003e00446bb8df51ba233346d6853d0b6e09cc07181751ab20f5c01a84310ae6114c616829b027a17ea123c33d001a0c441f080b700ce018c00f8011048e109c20284071bd63714663827302be14f46a981750b6e09dc6d383d70ae6114c37f829b184d109e37a806700c6015c00f80111b8e3324700840301ca37b4139853d1aaa05d401a85b704ee0f5c6d48431088e15cc22982bf1bfa30a423085f6848f0f84188806300ce11b4664800d0a4e14a4693815b01c2371c7c382471bda00dc037806300ce33242948d270396056c07080651ae6033406580c90176015c00f85ed0be618c41018205034a0e2c13b8da9057e1b441c6831b1bc60e2474484fb1df2381c6798f0b035237f46148445084d091e188806300ce11b4664800d07c2149c2948d2700ca35cc6e38489078e09cc2048d550d0a1b1c32c824688db003418883e10a4e14a405b806300c211b40c48fe90b66167c38a45df819a02ec2ef446d87c2101400683110a4e14a405b8f8700ce1dac68e846d04ee3bf2236c06700c632f40e5815b01c201946b480bb019a127c368831b063a3774236838b040a16dc31784510be23b84610446d80ce01946b482bf0176033424f84310196032402b801d1d1237c42db84430ae615bc2288de9052230842368d890e1300c4384476b8176033424f800d06220f8405b8761889a16da3adc2e30dfd1bce3b082e30f51149e05b80cd0176019c7028405080e37bc3ad8e02816f019c05b86fb0de61dac29382771b551dae03382771b4e101c6d446fb87fa0ffc299852718f23742299cdd704ee36ba05bc0cd01760194031805701c602dc1fe83f907fe1bec2958dd71bf2383466782730a66127c6ad8d330862113c01a81cb0bf630ba295c5cd0baa032c06480630a56149c6978ccd0da20c6c18e83891bcd1bee6bc85271aed02de03380650de602dc6ba85270de91bce6e38dc9080e149c6e240b7816e0afc37980e300ce1bec1398d548df7057c20386fb03ae3af237dc5cd0baa032c06480670ed60e241a08714816f0afc37980e30b9a175406580c900ce02dc37d8ad902be101c73f831b063a0e243b546fb857e1bec36a46f380ce018c6648ccb080e149c66340b7857e038c2e685d5016e1bcc3f187d50ed91f8e2e685d50196032403387e315b2057c75e8e7f0ed60c6c1c44ad99c0a14ac69347e380ce018c645852b19951f5615f80e30b9a175406580c900ce018c1c6876b07120c6c3688e7f02ca33223b5cde10a4e3792379c5cd091a1f8a1f0c311001a0cf4033806300c21f5456c8b5707c22eec37a8bb9168610045d5827316d208bc59585d50b9a14ac13b8b59171a0574074871516be0e34379848d0ed52d7e0308067019603245d2834107112cae030806704e62da40318b431772015c00f80110a7a05d42db827707ae2e34218844708a615cc07582bf176e2ca4230803b0bef0a6c09e85f687c32d5c03087d500ca018c02b801f00222cac5a38b7b17860fd42318bb104e62db41178b5f0a7a05d42db827707ae2e4421884530ae603ac15f8b2d00760a6c1f0813d8dfe04f43974b5f80ca01845bd822f00c62d1c06580c900ae17542e6852b04ee2d745c881cb01d20afc3798ba907120c6c12d86390df6180a379c2bf0396015c18e838d04b61bcc73c4b2b96ae01843ea806307f60fdc5a28baf097a2cac2ea85cd0a5609dc5ad8b8f02ba1c5406580c900c21db41c6834107122e9a595c0610196007c008801d0b6e09dc1eb8b8f08a615cc2b7872f1f9e2caa5abc06700c22e645cf83fb17392b6600683110faa019c03180610a522b645cc8b3f173e2d265a9818916712b6656c80bb019a127a56cc00d06221f54294806300c22b641398b57168e2d745b68bb10396010413b8b9101ce2d2470e45fb857e08bc14d83e18bee02641f085fb0c7209725a4c06500c22dec15f8067177610c40658057003a110c2b9856f08a22efc1488b2d08d22d225abc00d06221f5456c82730a52149c065806700c6018400e8b5716862d640ae8277171a16dc2b9856f08a20a4459487b906b21bfa5abc52900c601841fb8b4116ae072c13b8b8b01ce3874030806516ea0afc5b384310196015c00e84430ae615bc2288bad05222c9c23487b9007617da5a4c7b90bed2cbe0328061057e0af45b74ad9889a00341888e1d0fa91ee614b829b16c51d8e3dc876305c61cba3eac0cd0176019c0308bc717422ef480583fb07ee2f145d982730faa16d42ea82770ec6127c3dc8b93089e0b8c15c872e8fab01840338bbd178e) (ReplayFast.packedGroup 6 0x1ac08c806309160ab413b831903021c02245c48b0e2a02ec00880ab015215cc064801b0346072c201816101c2019c22484e51b4237bc2db86d10a2e119475e831b0e22377423686f889171c5405d8011015602a42b981cb080e058407080670b6e1d6c3888465091611842468dff1bfa148c3e7475b810a021c6c7835f1d7a377a38ac067057e0b241628d9f06be35f2388c1cb02c2038401980571d151c260d381a502c2038403380bb00ca018c02b8011158233746738c8119da02ac0e5844919de09dc043846119c61c1632082bf1ce91bf60e585fa8def186c7b2452d839603842fd45258a5a072c0318067039e332c3da806b02c2018408c8fe11c3a148429281830dea18be0e286fc8a5b033405d84a30f6a01ac0b080e1006614b4304ce810c5d14b628887b500d6058407082030a4b019c03587b50a4a06b460b8161023214b42ef8c21080a16c4614452d80c6019c5ec80611c3a16dc615852d0306149c6144525834a05840338061023202ec03180110156113c2288525197a387437b8def030637b4293c4bb0e15149608c806300c21bdc0c185248553145c00640b7835a02da0dec0bb00220aa405440b781b6025a04ac1ad1db101b625d800c80d7033403680bb094601ac67f806700c2149c5cc8b9707ea2e72036c0950b6201b40358cff012a019c0308b99172e2d4c1fa852f173901b6036851100d633fc04a80b700ce01840e7852717322e5c23783f5173a06f430486f7164918262fe80cd0176018402b808101b600f430482c9058a127c5ca8b7f0862025c0d4835f169506f603080671732018c59f84bf08de06f237bc52d0b6e1bd606680bb08a2127a221c3f5168901b60358cff012a02dc033806500c601845bb8b73167a2dd423781d907ea2de4297852d16a2018403280cd019602ec02b801d0b6e127c1398277086215cc2b7845116c22dc41488b210082039c5978ac280d70254033806500d601b42d88d6080db0254221806d07d603347ef806d80da100c035809500ce16c46e245fb82b617de750806e8887149c0368037080601ac67f8095016e033406580bb00ce018c02b801d19ae32b4221817b03b2127c6e18fe91a1215cc2b7808708d603841488d85058a3a2a04cc29b013105ee2978fe080db33fc0358067162501ae67f809500ce018c1fc83fd02f61bdc0358cd70dea32aa035c3fd07f233fc58a80950dee14b429785f702f601b403583f919fe02dc2fd809507f233fc37b852f02f6056c57745fb886201940318057193a32240e785b708a22f5c1398277192e17ec65146f787fa33fc04a85b100ce3f8466b417b87f233fc58380b7012a33fc1fc86f700ca1c140bd8c4704ee00046274705816e33fc1fc86f70dff12fc38546f780c62b8a2fbc0950b6217da37ac15b0cd714bc68345f787fa33fc06680bb00ce127c66b45278b62025228ac1bd0c1113de117825a888f0d6427043eb8a5a16da112c615037b19ac27b413d827a2e642028db6827b0ffc1fb8b96812b02dc279806500c601842938447084e1bfc04a822508de06f45c88bc3168e2dec07582bf097e1bdc1398fcd16da39f4117825b06360c745d4813d08da14d209ec0c9017604f40ba8710837b0894279806107f612e40de900f0f6205d428a422580ce0184279806317722eec5a1851309761ec40dec5ad0a690256213806700c617dc04a8407198e057c38a409580ce1bd427980631c0236a466480e508ca0afc0ec827307d600d404a82251a4e145c37c86d4812b032405d806700ae14d429b85d502ea088c0d281bd1852020414d80948bef0ffc1fe8b1c888f149c05b80cd0176018c02b85f7088e3f8438283f907fe1d6c3848ca71982038c2ef82731c3e326c24f8c91006a10c422781cf0bf62f6a384c0b70e0a149c2fb84471fc20fe41ff875b097e07641ff83f9019a02ec02b849f08621c246d280e3000201ac0ad82731a42353c19885fb18451d6e0328063194235b425f87088e0b02dc2fb8fe100ce019403187051ae6327c20284bb0e1235a2382c0b70a4e17dc2238fe1019a02ec033806300ae1c146648ca5080a038c15f8cbd0bbe09cc70f849f1932322c220803502ca073c662806f1f0a17b2382c0b70a4e17dc7f080670e0a3bf46d484bb0e111c1605b81d90bee3f8406680cb0176019c02b801d057e1c140af815b1a4e387c2ef8ded0662110c24f8ef7185237f42b7846b05223bfc397c2971b251c1615f85f701c602dc0ec84471fc213cc7418ebd06361c1438ac4bb0e270d64385470580ce31c46f1846d0a7216dc0ba83970e0a033405d849f0ae61d6c389446d819603242ea85cd07110006237805703b212fc37b80e3057e1a2c14085ed000201ba223c0cd0176128c2fb8067016e11b42238dc688db019c05b806300c210141ff8db7195a177c0af84bb08da1c2a2fbc06700c6018438a8b99167e2e7c1fb8b970bbe17dc7f047159fc21c540308ac48e2b02dc29380cd019602ec033806300c2004400e849f0ed62e345a184bb0b5a16dc2b9856f08a21cbc3b182910e2a2ca23b5c0bb019a127c03084b907ee1c245c585ad00c2032c008801d0b6e15cc2b784510e5e1d8c1488b270e2b3b2c3dc47098bbe16dc2e687ba8dff019c37f870918e2101c637470987fe0ff463a46ff80ce018459b8b348a2b14545ad4527816e)))) (q (q (ReplayFast.packedGroup 6 0x9141508fb10c8d149e395856f0e6d149617f832a8a47047c7cb44b989721d043a9874b079a021c0408491087a1a4c360854489731d0c2b7874e891b05840198ef489170be41b2446d829e3b6c0c5444781e602ba002c48105b215842c2400380060012213c5cd0b890f7e0288136873b18440a24397845e0b2412d433d875e0b562198410847708ec16a433188fe13942854321821a0c82119c56f0a7e106c2b242318466098a0c8c58101a6160a0c1c289056501b610885cf074901ae30f819080af013c054400180c601b4000805706620ffc1fe8ccd1fc2015c000806d00d6018c19883ff07f2330403083fd199a08c45ed8119067a060c64881ad02c218ba19ec33107fe018c1fe8ccd07f233042ef8e1e8663018c0308b4707f60fdc5a28b410bbe3f84140c5d10b6d097623485d8845b0fd45e242258d72147a04ac039012907ce27281a282f713cc006415586be0e9a000c00100af16c40bd400180d603fc0bd806d023201940aa83ff07fa055c0f980011aee015c39082771b5a038c32082bf0bda182c74382731ab239fc117831b04ba0ab47078e0c80af07cc036815507fa0ffc00080651aee01ac0ab817b0dfe383402b853d18f201946bb815701fe038c32082bf0bda182c74382731de635646f38e7f045e0e5c621405780da0ff41ff852b0df50006035815502ae046403180610002060c385806b02aa055c03680610232018c00081830de20fe41ff806500ae0f7c1128d6d067a34846d280e103961c12112c06d03e601ac07f815502ae018408c80630002060c37f82250bbe3872112c06d07fe0fe46fc8447046208b2000c22503e614a4035815502ae01b41fc83ff00ca35b46fc833d00023692112c06b03e614a4288806d02aa055c07f844704620894116c06d00d600cc1ff817b00ca35e46178e0b0a6602041d886410bda3e241398d5a83e701ac0aa815700da05ec00684bf0e250556035815502b201b425e871302f50556035806d0232018c0308155045a060c0f983df0e1507ce0aa806100d60464031822d03061bc45ae806516f605ec036833106360c745d4828100c201ac08c806303062d745e181f30e1a11b429e4281839601940308b7b01fe033405d805704ee2e4415f80e70c0a0a0431884bf2016128c06580c901760184288820504060e2c0d281a707123be45a743318de2072c03080ff00ae0e7474780e7066108b6030822d178601b41fa8cff17610e76032806116f60afc198c277172108b60aa806d00d6033405d822d09450b161ca851f0d7e19ca116c0ff00c214442948bc7044b076423784bf044a0ab20aac06102f601b403580c90176054c0aa8b5d19fe2ec41fa8bc3045a08ac2948bc7097e1e741e787b2845b0b147f0417b80d60184116817b0662055c0ac8b9e866305ec036806300c22cfc1ff8cb282f701ac08c822d20020184036806306622cfc1fe817b1ff50cc6035822d02ae33fc030806b023208b4800806d20120fd40bd8b9c845b01841168331173a01b41fa87928663033405d84a3066208b4036806b0232018c030852f0a522e7c0c38ba109721c2a198c06100c608b459f806d00d604640c08b5316721c2c5cf84bf0a422e82118c0cd0176113c24f422d8462038407180d900da0ff41168d99181a0cc4681422d8462038406c806d07f20ffc06680bb045a127c251839d089e19ac6de439d97de14bc60e422d884e019c03683fd19ae08c406c8c1b01c2309406580bb1f1e114c77582f5014e14c4116423180d600cc0378cff04610c461ce85b6855b076425f8142846317b4305806d07fa0fe41ff806b00c636f46dd8cab01fe08c429786eb1a0e12fc369423180da0fe41fe8fe11b7501b606680bb00ce1ed40368231062233fc7f782ad1b890c463da806b00c6019c1188cad02ae01b403081190622371c0c38fe10a52149c6e4423199fe08c2223c01f002211041ea4331819a0cc2154c1d9028108c603687b500d6019c15485b104610b961718394855309dc03380cd019602ec00e817b1dfa3f8415486f5093e15cc2b78291058a1d8c17287350e5a0f3c2658dec85cb019c37984cb0e5e30a2162c21f04320d1c38042ad8a5e128a154c0cd0176387c25142318462101c2028dea846337b42018e00837b075c75f406d80da019c57840ab8b9616da036c7b500ce018c29280ab037a01b40e58cc7080633fc65e406d8f6a01ac0b080e10066019c0328063046237146b88cc71b4e03fc32085ed0bf6182c28886d300da111c70042318f6a01ac0b080e1006607cc2fb41bd81561ed4070806b0066019c03181bd03e609dc37e8cac83e7144415441bd8a4a019c13b8dc4815714943da806b02c2038405d806700ca018c00881a5035a069c0558d71198e309c67881cb01520a4c0de82ad054e354c6c88eb5045e0b1432141bd80c6019c66380651ae2369c38a86411d7a17b46f0863f06be08c46c840ab80d606b40d287b502c2038403380bb00ca018c02b801108061c240de8cad193e2f6465e80ab015211241498277198a329438a808708c219042f685f50d1619540f982e4837b069403587b508061c240d6806701760194008848b1ac22ffc6b480ab015209dc22484531aba35bc0438461091a06f41af8d371ace0b0436a448d84ee3a42245c06b034a1ed42018709035a019c56687b500c2) (q (ReplayFast.packedGroup 6 0x3bc11547398e72116a3dcc45b01e6128a3b4c1e9053d1cae2e783791ca60d9c324c2d90b85149e1b185270b3911f62e783790b8910b602d8e9a8777124c2478a04853f033c0f78e52853b168417f836306ca08ec0ca81970f7109fe21685f70fb21da43e7819b0aaa1d8c79187d704fe166c1b28e410f6a0dac1c18385002e00740a883bb053a23fc14f81190de90a7e0e181bf05421054784429d90520a7c122829d13722b7c57d84bf15f10eee047847d0776191639580d4853b0914171829d0c9219c41c7429f93960b8c1c7866d0c8a196414f830901223e72414cab115020914183865f0d463f6457b835910d11f3e2fb87cf06d61cd23ebc2ff07020d923b4ca5f11ea294c4d8824505c629140cd8f230b361f5c1b246a585fe0e041b1442d8d4a10b41e08f2315351a965558a611536066c2aa8763082a13ac2cd83650f6a005c00e872b1f7e06fc08c8a831eaa1a9455986610ed11c5e38b878f82420c223adc75b116510b63c7842c8fd315dc2c647e385c616323efc3e50db6385a3eec4951c2106ce04981b28fb32aa44838aa1138e172c360824505c61f5e1b58e348d93196435446118b9618422fbc6c90b9e17da3eac36b0f9f2a644e0890515221f3617182451c691f2e0db81a28f8b37dc70183f917891efe0fd851a8f730ccc292834502951ede11d83628f6b0da41b287b385ae0a423d8c48f0a311eae2cc8362887b3f8c18441b3887a06ca3d4c2ff0b4216723d3c38906c51e967d186cc8f47047c258479f89aa0f3c257479d80aa0f623ccc3d11e6d1e5e08e88148b0715542fd84810b0517de1bc85f68f270dfc7b1478f847a15523c4c5a1067e0caa3c3c19f070a13ac2c985c48f07135426489fc8eff033c111472b813a070439581c28a473e4c2914775848a3eca3b6c2450ed73cf42a445f5848a0c1a2efc3c11f9108f62ef85f5054208ec04785fb0336070406980d1083e08e427581c31ca608f42c9813502d205d4108832f07111da67d5890a8ecf120406a45df804e00a42ef476588ea14d23b1c4a9034213aa3adc1210ea70c2438bc7170cbd1d3e1c085a30b891d2e1e884b287770eec23e84288bef17dc2e2474380021dfa3a0c47509451cfe0fd81f710b51ce6217847508b91b5636a888e8e6f03441c447358b961b02399c0010f1d1cc6000875e8e5f00a400c81348e5b081c06a472b841e04d21e1c3c3085d12d625a87278d461b32391c32d03ca04340d1472181f6128a2f3c5e706111b261bc86c88e2f1a8c25a47158db2162a389c5b116a51c467ba8b308e1b082c1ab83a48e17048408f87f48d33135c34c46218c42132c4a447098242047c3f447059eee2e7a380c46d03111b262e786c88dff033c11546fd879e390a37dc05508b91be626a84c913f51bd67c98f548de704847ca46f183ba0352375c0010e7d1b560fc88208617048418546d380021dca368c4cf1475188626a84c9123906be0fd851f0c4206ba364c0050b8d1b062cf85c48d3f041c09b469989aa1324414469382421a2e7c984b68cd70bc415c465580021e1a323c1ed02a118de0e78636812b036c04a464381023f42320c05d1f05060e2b88182813300ec04c463f84263d3a19ec2d11efd0cc6230833c83e707a419840b783d207ca01cc039016d05a60ef81688c5f07bc744462583c63b7a30fc0d90d9114c617c8362867304a419c411583d20452293c55f1c9112e62e58e56887f36446c583f917090a8629985f50159055629881550fb212e42938081010e02142b88739048a0a843258697087e0f443d545fb885610a41e08f228beb005c00c85df8522034c21445838b6a17042e3859306be13aa001c54d000516060cd84ec8aab066c275859b06d114ce05f80c1052200ac214453182aa1f7a295c48705b2035228ec4831d3d10f6728830882ab12e421e81550a561a5434c86290f8a14c439185df0d7a13cc293843101060204249851d03e218940cd8ac91f7203cc5744531810602040d981210f4d14ae3e2861f0a4d055625c8527010e0204042857102aa1cc43df879f048a0f441508531087d055625c843d0aaa15c42958527086216d40438081010a13940cd8aff159e02bc07780f102a914c632686988a57149c29885830bf615c43178581010e0204299843f0a561f741e887ae8a5713ec29583d10f3d14ce34c864d0bea3cd4299462f9e261a64314864d03623cd438b45fb8b0614c429387230fc21f1427d85fa8b07160c312c5710106020404287c503362b941558ac88b0714c429385830e6e3cd432586970f8a187e78985df8b0213ec3f045838a62160c79a855503361cc22c1c6470d8215540cd87310f7e09142a345558106021c0428ae70ab62b92298c5270ed215c42ef864b0d2e3c4c3b2858109f61dba21ec4b90a4e021c0408555087e10f424885308aab160c2b885b5010e021434c864d0bea167c2e085550aae2bfa2efc081010a1c9c2ef87668c23167c2e045fb8b023c4c31281b08b07149c2c187a68bef16541b145f58102021439d87dd0bbf091415045838f12021c0408491079610f4349869f1c861eda2c0c527010e020404287cd0ae21ccc3e582450542192c34b843f07a21e8a299c4fb0e6114ae29587ca8a631e0c1e887748a4f149c3cb856f0fad14ae27d87be8a4f14ac29385710ae61e62295c0850102) (ReplayFast.packedGroup 6 0xff465e48f5932e25bc09f881a8fd33d740df47d580021ca230cc19b09dd179e10481b7164d152e05f80bd071113f622a80ac853b05a45938ae704120a72262c4c50b9a126c29a853d09fa3c821d9c3b307e1131600e829088970b441c443a7827e0f8c2624395958a0c4a14ec395038108fe14e823e872b16dc228853a853f066c2f384ee853b0e9c0b485d106060a7c14e854b153605a414082ff0b36066c277844b0386070408c81f104260c2432f86590c3219b44b9839515760b8c485454b85f225b214ec1690ba20be42cd829d0a960d6e10c837906b5152e3e789551382241454c8a03048a0b8c1e786750a951f3e4d88a5f11ea25043e1c2e3048a17d471a865d06d617a43f4429f84320a7c1ae835a853b13ec791423f874e08fc14e464d832a2b9a151c64d05450dfe2e8863f09be143c24c853c853f05a410c85d105022ca40e08b4908a2137c29e429d853a0a7c54d43778182143a14fc19b06ca0dd41bb8648853b05a4140829f053a0df41bf8a9b0c932b3c0b4819b0f6a392c00e80d5082a13e42c0429f95361f3c0b4819b0e560a7c59382091691160e1c2819506c908fe11f83a6895727742fa43a782d215d4140423f8b3e160c0b485cd0f9e0e9c3e1858302d217343e78acf047e19243ea8b20874f08641bc83a706c60b3c148802b09562c823e1c5830f862552590c5270b851f0e2c1859f0f8605a456787cf0b062c84324859d032a160c567816916c23d2c24d85cd025a06dc29d84fd07863b5c59a4649832a17342c984ab003e21fc1e08b35070619241b14b358b9a126c22b81b9013a14ec27e80d48937126c24c80d49643167c11f458382d21734567819b09f60d943da87870b0216dc1c1801d0b06392c5b780d495cb066c1b24ac58496094401649dd8cbe0f447d148b387a20f3c4f246c987a20f3c4ee416982d222cc55044c386121b2426148b382d222cc4ad8775120d231e1b58e5c916705a45ab8a888f6f0bfc3db85248ceb1b3c36386750db20e3c59a858c8f9f009c45945078b961b0432285068ed30d3c2d9433b87c6332216bc59f0b960d640e181c102ee16ca150c11f061105a60b482d7156505a616b8a9b02d20b5c19d859b03361ed400e836906ca0ddc2e985b70aea391c7b184150b0213cc55d8a61143209fe26a8b5e847b1a24366423b899230e20c7c267065d05a616b8a9b05ae063c0cd833b0b26166c25487b506d20a8400b823b1cc62ba411e8ae70a1a2c9c0608345015a0cbc0b481c0831f066c16b87690b26166c25387b506d2005c11d83d90f9e09fc573850d164e2b941a286d7065e063c0b581be84ff066c16b87cf1cc613b413f896c8f9f066c16b87690b361ed400b8e4109522d443e7423d833608f4276433b83363c8c2778ae715890a860cd83691c822c841508e3315ce0cec59346d78b36164c2da829f068a16ca326c64d0d9d0a7e0cd8acf164e081c14f86d68ed3066c2778f23082a2b9c286472b83360be42458acf164e0a7c0f086d789da179e22581c085af1cac16b435b86aa0e9216bc7690bce0b5c54c87690bce398c16b895515222df44e042d79cc6172c2db819b16de0b5c2cd835b09de3c8c1b3808f089613cc28183830382003410780d48bcf1da446386d70bce2a645488b7d920a0914501849512e3385c469cf510db1179e18285cb0b6e066c16b859b06b613bc1b3844b06d607040e181f10232179a36bc9c1118e0c143b486d703360b5c2cd8f2309e6234c4d6882112e23f6c4db48d38eea234a5b8c1fd05891b8e371858e95830b8c70b8b45071d231e4638ac112a91fa63f484b896bf12547934ac18b96167c1a784e10b651c5624a8fbd0e290d6e180835b16bd231e2e5859f09c216cc5ab8ac104ee245c4b588c705c62c1230bc6590c2d2d5e17c819b16ad25ce4dc89731caa208a322c5cb0972121c36042d796de2b3c3da836906ca005c00e802705ae0e143224b6f8a0210542764b2196421ed25b1c017004e04d25b0c38309720b6429847698b9615d42db472b8e56066c3b4423f8f6a0da4013802b095608fa5afc4b905b20a425abce4116a30d3c7194b2985f20d2c5944b49837e07044fcc04b0269213608f868a907f1af42f48e16905320fc4f484d1104d17ee42689f9099a20b2299c5cb12d90a8627685fb054214cc0688828968b17a43384b3d89b2248259cc11102991b863708518966f03442504b358aee0dac25c478d80021e32597c34d1e912cae0dd831696533904189484d89961364426483f899e136c41f46e18d7e1b824d0c493091e2682593c3691e860d92590c017004e1f3a291c11f0a452c4e0bf8f188daf0e0414e45518aa21acc36b4aff81821432395c3790e552bee732851895f311fc2144af18796390a577c4f30b891a561a9818a887713541e5848f095e10ec34a86a095d306fc0e180ef01591f3e09a87ce95cf030c14f4ae588f2105422a4ae380021c1a56fc86906c52b6600e824105160352567c08b00461ed2566c493092a24623b4c59f06f211f425c84870a0e030c3b44ac988fe12043084ac588fe1432560cac1100a2b0e268891c9583136c558c4cf10111f3e3e7836503c206fa540c36506ce023443448ff811602341b348b3832e1ed2434c301060600b2414c22b03811cae1b38365011a165439547d986f20e923e7c1bf0386))) (q (ReplayFast.packedGroup 6 0x28c54d407387fa01ca66bc2c30c05331607e8cc4999f0c7412d4ccb8b8216442b24cc988ce0b3430143e988e215341f44cc585a63a8a661c01900f917fe01b85fe87cf0fd41f34cc183d605421d7c3af082104460878110990b05bc7574bcb90fe3d82004c00904b501ce0728072976303ac16583fd000523064608bb107fa37d2460c3f507f22f0a0d3c1a7179521ce6878b5302be3212437c0e11d391fde385884a8fcf1f9c3fb8873023e21ba3fbc11b023a23023f3c7fb0fce04843fb4cbf9cce2e5a0adc15b028932f608f8930996b014c09b43b5876a0f62653c36903ce0d8a442c20d0a6d1e5e10685388e171c2c3cb8884994b090c0c1484f8a16213c06a4ca381ee2e1a650c01700560f62427c0c70186023c045884e993f0224045821103812ca60638b28993b02340458f38854f0a9c168836903ce035264dc24d056532660e78eac992f120475b461f9d56187a4a6c0f51ee1089624a8fbd0449194e4a6849512390ba632982e8888b11140798475093d324610c8538990309ac1d14c7f84f20ea204ac1cf012931e64f6812111352d262278f0480e30394038469584221a5205cc0eb0171149e1bc86450e6a12e42e78b48822b0d8408a852696932d243ec4c7785c619d2639c37907450dfe1bf8df496d72dac1ff8d5298e3005c75c4b41890e2d024e0c41d0b011a9e0f489c0835b016402d805f168506ae1c682c10dcd00760158023003a005c56f40ed8c223b0c25c4043808603b2089c6a7095d02de2b8828906ce0d8c2cc8113016e15aa0d3c1ad0356069a636c107021613aa632c3371dcd06b60d681a698a33fcc129400388e2000a627c1910b0a121c2e24c4988ee0fca623c53501f614e20d3cbef034e2f8a0d5c1ab19a50596802816502b632ca0a1c10302851826018852c840b18241024c43839a31fa61ec3b108d20fa261bc0bd01a2127a61ac1ed029d30ce042808317c102e616180b8985f15c41404c2d81ea077c1154c2b8ba214f20f2c10d03c930a60228134984b03d41154c23829e053405e801500f9308620e84ee982313ec275476589f21d94274423185ba08c25ffc05504a52ff617e802d02460c525edc56f02711b6e2c586db0a892f5e21284e8978b0cd47734bb780aa1f3a58dc4451e7d2bbe146828502d12b760ee808b01f63a523afc1bb034517fe02c85fe8eaf076425d87928e1f0f8c58d47038d3a1a12064c0c9177d0c7e6b2831d1b690326064873315c604fc2e58bb7001a13cc2e2836b0e86000418f86650cde11f4730875e82f70dac57740c982f61ccc5db847d0e661c0c3a180c903fa1c3c3ab40c9801a02ec064822b0e06000456e84bf1ff23fa256ec0bb019208ac0318adc8e071ccc38787028b7b066c2cd8364868316542c985bc86530d041944bc1996a3fdc5d04bbf80021de22fbc5930bee13a25dbc59f0e652eb61a98188896f048425b4ba996e615345cc45e18ae23c6a1cbc22f0bc20e5a386c5d30e191f662e787d888d713cc2354ba7814e3bda04cc0dd01312e962b78fb68d83172c3604b938b4217441a28b5e86db07341b64071880600dc0384b358b9a2cd2360c59f0b820b7c3604b8f8ae60a025c3c04500f92e162e6853896fb03dc3804b6f8b9a167c5afc4df0b650f5602983d496af03ec7514b518c3a3d921f2c2e30cea0f921c9c2e307252d261d18b4185a63dea59ac4fb0a752cae62f8b9f02ae32ca199c089011e116a132c32d04ca0cca076c0ed01592ca6061850c9643042c0e14ae7817e1bfa567c05302692a6e016819715012a667fe8b5320062cc252fcd7b1f5e34e24eecd871b360a5c60e47cf811e1f3a4e0c1ef06c925ce4b98d7f18220a6469f497392e60a5414d8c0892e72ff414b8d3a86b73824276419983320d6a427c50d09d907960f2814a9053079408681488f9f0ed4016479381fe050a235c46b1bf50dde1978ef10655064e05e8376822f064c0df81df022d175e25f85d68ed32e3c6d183f91b4d10a6254819908522be4277442989d213ac214819904710446088859c8e5b049401642fd85f60bf401646d783da062234cc1fd091e147a326c0a708b119266da8d9b071a343a31fc69910510426084810b0b39133606080d10455083e107872c898b07040bb81c286ff16c46dd435b895213aa14fc4950776276a145c3751db908fe145823f09b2132c428428b947e212c26989f4847f27f42668834837308fc26381b902d2175410c85390c9a14f424c828b02d217541ad428b8a1e066c0e0820988a216da0dcc23f098e06e4104829f1535082617f81690336082472583690f6a0d9424c801d0f2508260cd83690f6a08241458648853b0a744b9429f85fe2b3c0b485cd0d4a0e047e9858305b21312104c16915ce082429b41b982d2174414081b9047e131c530829d0c7e084c326837f0dae0a7a395c4cb09b220220dcc1690b9a06e411f84c70b3e16cc3e78359053b270442784cb106106e611f8769098e27740b481b909320be414085d10e560a7429c81950a1d277617c81690bce3d2a4e0c4d9099a27ea4b9ca3b108e134c4f8476982d2173411f84c70b3e1da20dcc2f902d206e429e85370b6a1934593819b0a1e034c23f8973165611620dcc2f902d208242f38b27062e066c0dc897301a6143c29a85b51e0611624b9c3891e2a14c2482ccbf1682) (q (ReplayFast.packedGroup 6 0x54c36980010ef2032c05d806700c6018400d8011026a1bac06480cd02be047c10c8ec50e311ca617c88da8cab021c0418c8281971dec06580010f020d3c3758fb3048a1ca40648c2f0ca91dee1ac80ca8ee3029c2b982b88e6309dc58247199862316425f8c60863f0c7c65940cd80c601840c08a9915c5032e38c8732803f033406580bb003e00443c0870709be1de41ec87730e860034251823b09e61dec3b88611094a161238cc5cb0e62032c05d806500c200043c687810f2a09f417082f50cea151470c87188f2b090c2a386cf0cc20c1c375824d18ee1f5238cc7950e321dca59dcb3b07f2322a5d5c7c90b2e3ca25a4c59b09520a3c1b445bb8ae20a2479683670b320bfc0f785b70b7617825a0c37911fe355a59ec3531aa524f60308063030d1bc604586f0926334e449e83cb126102e623380b8852b0a545fd4b1b8102021c5f3442d810610b2578c1cb1dfd2b660428081010e30122ebc0830bad2b0e2ce84a98952129c0164ab19bb216246cd496d8a7a078c29a496b8b9a109c29c836f0a6925962bb854e92bf0b84652495b813e2d120e9c1d303a2072c0eb8cd483a7256c0e481d3190d256e6218c7a91030a2471340df87ce3c0406f439d83ae0c741ce88808a570234295494b81b2000a4a0c0bd01a2128a46dc37906c5232e46d87f9119622fc0b388709027220c3f98121102524d627c84ec91d7077c0a84161806603840b0806e901703f4251437b91d623ba19acf9106f60cd45a0405788b2015c22a466d814e15cc39c46598cb205ea328c3431875146e328851b167a24ea328c8051562202a28dc4db15850b9e04c865105cd05ee35c866d03fa39840bd851a8fef1c2c3fb88ab02362512492c029003204da124c249049e00b248bc7651b11243e7e284e89183043c660436f81f6364a0edc1db06dd1d46746875091030b24667415b8396056a437c1cb10dd10a60138428907f03f41f644638baa32421f3c46307cd204607e8cec8f6305b4616475788ea2c6a0acc1590ead185e0db86168f0f020461946e981e62d2235dc30115b1175e23785d686db039c1b64429802a10a231bc5030f0d08de0288236828707440a140098c1e18e40048ef286df0b341b7439b873616da0aec15d0c6d173e16586e88a6714cc46083ff07f60fdc5d745338a66173c20284011771173e6f58407175514ce6408dec84af095c6e2443b8b2216641dd440f8ba63572162c1fb058908f611e8e12847708ec3938fa4844b14cc112893512ca256c207848f1249103e49286bb044a24d44a083cb12ca256c2e7891712aa10ec257840f0d3a1ae43d8851f09e607ec2c08880844b259411287519c3205a23a6c83f0a3d0896440896512b6173c48b81fb12d6257c35d896512b6249411289408d77252c4b6896512b6134440886ab86b236922e7c96d129625944ad874d0ea2173c2cf8dab0a4e11f419f835709e6243c4088af11c8a24d435586bb0b6e39bc679888095e325944ad896b092636ac4a585190d721a744a08af1124936ae2cf894b12ca256c26384d107b6204210ac2f3042a0ea26d3c69b095d369626386ec9b4707f426b851a9b3f0d645b74d9982962e4c0a846fd8d361bf26c6c5d51eae347a391c5a30fae0bfc1c0872292cb36344b68941129618442bb892512ca0f8c4af83cf0a9e3d4c2a24d9388f633ba6c8c3d10d3630e26c6c96d09f62552640cc811c01362e27d86109b13311c24f85349b03359c70a83629aff013c22c46798102016406c8ea487db11ec25142ad81b200c403785ed0c1619e4040805903b211bc15684bf1d16002c0a2825907d91ba6238854d0dd1172628184ed09d2079c2c985c8946b0354280857d09da13a42c985970b920d7c2b6456b8ad6159431fc2d90b0d17ee31f85fb13da210c2698a349afb014c1ec4d7b81f208aa0b3c13f02cd090614782409af3066c3da4d759d5e1cd26b7c27d1acf0b6c1314d6183ce0e226aec34b1ab70c4c2ca85b29aaf0de45a0847c9aa7086c6a748eb9aa623ac6ab4c738b9e31ca6abc4d70ff2131c1ac86ed11c9354e46c88eb89aa133c47544c1848a13026a8c461086a104a459c8b313e60f3450e4d4f85e60ea26a6ccf907a5352e08d811f11192d062e783a507462d042e14b6780a61cbc1ec409181220a5c52f403d806200ec01e8b669a7f0efc1f74d3b802e009c098477f817e1dfa69cc9231a6f24641e8891a9a67014c76b40af81de02ba697c41d0f92129422c8599009e3b5a694c349062506fe0e0804b037d348e028804d038534861a78f46944b041c0d14617820e07740d141678236059c30b830887770efc1f8429f853e0eec51246538ca625223e4c56f0f910a8e1518546968b15c414482b6808f014402381868b1b0934632439385c60e4c5a2858c9107348408e811f11053486454811b12851d9e047806505ba1d9a595c08f08fe3de20b1c5b50745057e595815f1862058c59f415f82be05645984d1f8baa3caa640c8c108062eea3c4c5d319021e22439c0fd1c4505960b288728fd31fa40c04d1d83de143267fc571051215aa67cc41d1dc933ce2b7857302d133c622a845b01e602a23e5c1dd1fe6041c3e5464d8ae61932195c5990b220caa677c2df1ef91d7e083875e99af039c66b439781fe0c741cb4ced85a60bd2671c1910b0e12042b54cdd8112) (ReplayFast.packedGroup 6 0x27c4151899f0f16167c088838107060e140388979044a037c1ca8611141613cc28089fb1fb60acc06a8831113e066c0b4809b05ad037e0218071044a16fc06f8577070628444f885cb022216147d98ac9048a16044708e190725037e000804313e21e2c2cf896b09be27ec29188308087044402184c70bee172c2cf85b306b217ea021c11b00e2044427d84f30546010c0fa80b701be265448d889513de27b446c87bf048a3d4435c40df83ea12e42bb811b008602dc03881110a06140427d859f0b960f0415180de8367044427d84f3054606cc19888cf133a222c12281210a8e1c9c2584331856622742f588708367266c50485eb11bd037e06f86f30365037e488892110f2249c06f88be83eb010c08d8071022213ec27985cb06d60cc4746866509ae0f4c24e81f50566227444983d1162a124c45042b382420aca0faca0911361b2463c871680870004088811b0a06140427d859f0b960f040cd8e8d0b6e12740fa85bf00861ddc4f989ed13b2035424984c5163907d625c855706cd010e088811b09f601c42e58e8d0cde16dc0aa849d07a6066c15185bb0a0614042cf83c106d616fc19881f5008612ac24b44c589c2131458980f116222c342c48b008957283c4f080cb8926032a24bca090f9a237a0fac8e3142612ac4f24043893a167c2e58671008616cc58e8b1f0b121cc2021c001093a0f4c088819b09c213145898f0900862c445868b0715da2afc2bd8579092e07d42ff467194121dd446f466f893a0f4c49089271a722b3458a4665924221e44938acd03f6019a293c41d19f20d7c27644d7912a27cc4f689d903f6124c03343938de6228444d889d1126124c1e886da8237000439a8071070a18442be85cb0b3e0f0408d891b0eee27bc06a8fb30486091446c82f10305046e08d873500e20e14308857d0222172c2c1859f078206cc3798735066201c41b586110aee172c48e89211246249c11d81fb12320e4c70c88be8367000438f889710f2226c44e852701aa3ecc11d88710486256c449411b8e6a01c41c281110b96160c3a785f70ec6137c0a881b30266246c4f4889512ea209c08d813f15a106ce2e586111e3a04442e585830e6a01c42fb84df026615743a782a309da33fc1af818d09ae33e46a6852703661dd469c8805023a2b5a0d9c9df0e8a06cc491452790f222742938fb2800b173421385c70b261654274800506c5196e00084a917ae00b232ccf3305f2066c4e08d231e5a2ba22fbc5cd09f60e3c2c98f29122d157627d85970b2213a42ae83948b0716042db855b0aa9149e43c82451139135e46787f9119607dc438447d80023b421c7c00109f63e6c4b5839486630a8c198838507020e3c47a814f15c10e3e2e582a3133e2dbc4cd8e8d132612744d08b0c86630a8c0388911132e0d6440d8523132908de18a812305c901c6000838f193a0be4088859f069e0c4c37680710496094414f84a903423044270407180020be418a831300a21bb42e58e8d193a054c5b7812302f212747768abf161a2c1c03885ed0cee0cc45858425046e139c5a4439589f63d7a1c7ca170546267c1a782f906263d1c13888e105c62c02172c00107290ace258865b0f7d0a7e000824b158a14fc56141e384521c02088ca05054626642e5811114060b8c05d88dc82230b944ff82a31332044425c836b071e19cc35f86710bd2163c14f859f0b960b944ff82a31332044430884f30ea222643df84c70b66149c4f5411180020a8c4cc8a030efa15dc2bf857d140a078c1b5838501aa280c08888dd0ae20a2417882b31936090c5008fb3123d078e39a8a03140a15fc2bb82e513fe0a8c4cc847d017a078c0f483670512135c46e82f50b060b8c57581fb1131037e0fd80de8bd71e343f145279b460d6441544d794060a2446e87e30db20be448f84c1140111f6172850687830e0c2bf85c285cb0f0476940df81be0b921e0c2a313322814501857111ba0b8c23e84b913ee0dac1c083c112ed11f6501857111ba15bc4ed8a01140a0a8c4cc85770fc61b643638fa513d50f061518999071e19bc3328e5d1b3e20aa151c00106f223fc1aa852682bf17dc23e415786a60e820a5c4fb17090446171838f01bf19c42f487e281970f4458a40c9823e135c32c8308817715c42db40678bd6147a032c287014e01941db83c11ded01960008a9b005a0d7c5904063905a13ec41a406186ae1bb47548a0c803f12fc06f401b800204b43964011800215c4440828919fe15a42cc8ca719890036088814a8003032c00880cb06aa0004006815f01750036065800d00230d2c0088e32801b003400880cb00ca0184064827d05c20bbc008806700ca018c03080010dd61f543c082451f820a8c64a8d431a6a2d940ab82ac8023032c1aa8bbf003e1eb47f2873300021c1c3ac813f11a61dcc38380cb00c6006c008821902621c7408e8ad08e67138437687328f5b007c00080bb81761c1a3a1c3f91ad5007e3a181530e66000400f474382be1d0c12186ed127a04643dd87ad0fb63d547d086a08f771bb43dd40c981960d5c06448d38196174c739479584e238ca3c6c24511a51dee165894a8ef30d242ea821f07491c666e38d650a9a3762341c5d50d051bf61a48ff302ee1f62369cb531742145c5ce44c3879e1bf20afc4df0196018c030821f0311033609f84c28177))))) (q (q (q (ReplayFast.packedGroup 6 0x472147ce390e4109fe33886fc823b04744cf89b9099626c208ec27f023a0a3c4eb411d9122208c4cf89cb13620f3c08e84b284ff272c4cf89d5138e26c413f871509e615dc30889d68e271c4c5ae41bf8336186449a84a9072606fa16ec2dd0b851ede25787ad8796010a3d5c4e503d23a12384c7091a96207a3c4c14d15311cfe2c984268c9b1e14281864c8dab204c4418848822f05340a7810f022d08de3d5873f0daa270a0cec2f9046d0086010819c80e33eb403847598b2a1d62214c02908510e1e2e683868d77020c58d43238646230211ac23518a10cfe19f8788872f01741cb418586b20612153c089054d008e01186ba81230b8404840038596000a2bdc8ff0af51eae44787ef03fa22c23d3c2710d0519ae2b9809f0cd51ce600c80a500a61ce23c8cca70f4d1d662cd875918211e361e783cd106d0f5643f83d48de70e141c183d68aaf1bcc719434d869a0bf42ab478b86a608443f445578aae009c172477983362c9a38ec1890e3a330211bc34d046d07ae1a6821f0ef21c040f58bac8f03011c55d477d84a204ac79847778baa3aa23b9c21f03151c760c58105031114c62458531032a2bbc06a419f833e1c72255c19f095613b42cd86a68957067c277419d805200542bd84ab050a067406a412d825a09441258772825b0c4c18c812d05f91dce00d82fd06290bee17c8e3305f6358472042fb85f238cc78a836280c30bec03047318b221cc23acc4fb0eb1064e0c9853a8eb30d742134733879628aa132c4fb072a12a478684e883cb0794132437986f214da398c59709f6243c1ca472d81820bd2394c10902611c9e17786828e0f118c3834723843e185c1d28539066214f2114c0c101a208a227fce4d02110e1e2d1838709fe171238fcf2915651c7625484f0865f02f457f417f82fe05bc1974717841e049c0c0470b8a1e14ea383c13318bd10de2d18381086e1c8a110c2211a9d1bf617c8e3d068e1bce1288e411fe61b2608381308ceb2ac46e8467185f20d1c7a34157843e055a332c0a70381185e2ea8fa688c708647cc867108c50b5e1c082d703ca122a0b3c1f909a2059a2c4cc4f0b8510de14f87b688670bac17880d486f303040688222862f0c5c1bc8435086630521bccdb90872306218bcc1b1b9a10dc6dd42cf8cea1512061c6650726035407981c4815f030c06780d103ce0784057866508a20702152c0a908ad018669d8316808f1bf41bc88ff05f20184394848b069234a47ae8c730fb23fcc1528047046a0b3c105821b0246185c0168291084a1b22295c2f30b11057e27d815e83ef07dc0b34001800214aa378c0010de11bae0008ac28953000425446db80022d02124c00104911b260008a3486df00041b7467180023632337c00116551996000887c8cb3000466e45ff80022f2a2fbc001176d17ae0008cc48b7f000467742a780020a9a2dec001109d16260008ec081db0004076457b80022b7a2bcc00115b9155e0008bfc841f0004107450380021f3a145c00105150bf600082fc8937000424d44d780022b12262c00110d112ae0008a80892f00047df444780023d8a1ebc0011ed90cf6000833c87830004784439380023c821a8c0011e0d0cd60008e2c8663000476140d580020352016c00100590b5e17c859f07023d12159c2f9070a1a9c39a428f86a22dba0fac3d1104906e617c834d1e8d06ce23e85e0822b13ec79441119c323a340dc40b79e4a0e52058c41d09d902be00080d1186e21f2049c5730271018e27086ec80c300042d1833480970a243d58cfe8087010c0258a0d00c2286c5038063015e024c0218a1b13ea012c5068a1500c602bc50c8061140e107405880b711ca228c088892902420f5a088c043140e28640258063143628340578061083a02c405b81110b22308447288a30ade14c45ed8115134634bc0fd82e31c4a21cc5754111883a3b943e4828d1e8102c62de8618815f010c50c856f140e10743c887631e52270427685971146067c77287c919fe0a3c14688e50cb62f6c4d181fb05c602bc6bf84a4815f00045ab881115d5024e2cd84e306c9012e0218a19009601362b782808097010c50a8a07022227d40308a1913ce0f4c1e885d10096066c2db8ae506ce156c2cd86188097010c4f38a19016e228c4728093159602bc0588447009601346158ad71e66137c385411b83660d7c6104061823607bc03080431432281c031841d0ade06cc1af84ef0a1a0d6c2c984871a5d06ce2b7841d1d7615a208dc0610086281c50c806301973ca42cb852680c7010c50a89f5141a286c4f3849d07a6032a030c043140e044427c81ef0ba2286c50c89f500c6131c11f8b931d1a279c0308a1507a60f4408d406180022e4c02185d10a221e4410f835700c22df4145411b83de18bc1c4854b16320b4424f8b030b122c52031c04313ea281c4fe85d10a22286408d89290a46018c26f8e8d008628544fa89e707a60f4458b411b808627d42e88a191d1a279c50a83d307a20d3c5834111808627d450385d11432160c45182811d1a15c44f38a1507a623941e88093159602bc223853a81bf121c28640718002066c32c8f23025a2d22021c59f0b9601c426385b306b2010c14e407180860444038873513f613ec50584b90aee284450b89f10b3e172c627823b16c2278c11287511c3206ca038c0010086) (q (ReplayFast.packedGroup 6 0x1cda0dcc50506ca06dc0b285d6834702a417c8f4702d23fcc64e801f026206e41b28531034606ec23d8e590ea106e675b82df0e6d068e054849d1c660f4c098826704ea09c464e82f91fe63d24282801f06ca14c40db848504ae13842fd865a833f164c2c883c4826302fc0608586821319c402140a98152110c08440a9881e078c64e80a9033a00a417c801f021204c40d18151094e13a40cf81b905f608cc00f8e3304ea099c13881890c4a28641a48a6109962a0a17dc62f00020d8a0dcc07b043a06220cfc10909be02a2098c01f015232740ce840f03c606e406780d105f615bc29f856a8213103c0f18c9d015206740158e3303720be4084801f0a1a1a9c0cf85630261143601482f90346129c274850d01a6121c11982fa8ac7169c64e80a9033a06e40f1840f05f23fcc36e887f1282115a207c1e3193a02a40ce802903720be4084801f008e106417d80cf0345078e0f1840f08870be464e80a9033a0ef4014801f09be174462483f308861d940d144438d4e2212207c0a907a6078c7198c9d033a09d42e884df0b66164c2c883c5008614cc61b84750d221c020f1c0a9003e38cc64e819d05f209d41f583bf0b4e0fcc06080d103c50fae24e840e826309d422181e10e3904261288f8081531bf4054801f05f238cc7f982510ba204240988107164e0d9435381e10a710d263dd83491bb22e7c6e88bb11b8d042617c801f1fe638cc12880a90262041c5938f470dba0da4720878107e235f42d381090ab2158c1f5845d062e095c4f345578ba216ca085c3f91a1102a664e810b01520be42ab428b81a61cb2054c0a902170be47a340a99c66094414582f9062a04c40858107184200a408e824b003e089c2708b271b0202f406886a7128215b436e8f7107de17ec0b280a885d31d0c021428b9c66094412582e9003e1274270828b05fa00b41f88315020e2c9c05e8f710df119c613a85328cb70c7c324896e8baf192418f88168adb033c05e82f48347068c593450590523a5c1b2444385f20d947ae87cb0311106e20d8ee4873f0e7c0e043199ee201f40228318884315bc2b3440f87a61fba1f0c479093d0d366338c6907f231ba1a5c46f08ca2ee21a3c40307fa3682147c02907b104a64a687d8803f0d1c37e801e815f07bc057401f803e04a41a587a71e2104a600f85d3051e138400f834b08c6174c3a88128846b13ac1f08a0682530d2c00f8463025217ec1e9823486932e446d683fd1b5104a60948694851f08440948348849b20cc41284931059091e12383e080c3018442f8491107102e671880b883ab241437081d4846b127438241d588862d0a0bfc533140d018624784951079007e1a38e3304ea007a023c08f08360d3200fc1d5003e0d1c0238bc500c205fa023c347003e09441748043008e0d1c00f8251049a08d4147840e846b38c41f88f73087600a42b681310469103e1a38256851f0a3c0ea83470baa0ea42978c49027b04f4207428f83aa007c14787e285d30f64145c02902623fca0f5c40f008507561a38794803f007c788417f8ba61b4206ec3d30a063b9205ccf730ad9007e1a382710c2e099c126824b0efa011c2e981eb0fc605fc59e83a3193a0d343388e5b003e3a341e940a9940e1eec05480b9169e2eec5968b91168e2f1c06e82bf0bad02e61fe8dc6815336b45e18ccd1c0233d470682bf181e175a00fc6ed005214fc05481530716007c1458e311d9a3dcc2b6835f0cb6281c35d82e900ba10842038401169a2ed45d98b8b03aa02e2210cb9d080a36ea174c2e916f210146b542e9880e10045ba428b8b2614fc1e284210515007e00f8f730cea0ba200fc5930052330429f83c5084a10842828497003d19c613886710fc51fbe12b80428fd335cc6b683f51aed0f866e383e1173d159e6718566845b2ecc1168bbc8fc70d2c3edc5d307511f6671b83188e0b1c1402147d596da35641fe8d548df314cc021434986921be41d247cf81b203845f747cd855a375a3ddcb7b1ae60ff46bb47b39b2e36541fc8b888dfb09d4719469d8d3a1bf2023c38b008d1e0601480190261007e4ee8cb31bae30746e38dd1003e36f2375cc9d05f21baa3a1c3ef0a651c561df82391a7d1bf65bc8b7507ea2dda37cc3150646060234ec69d08060ff46b4469d8e8635c21edc03300622b1a0bfce6905ee16840bf431397160fd45c641eb9892174c0f5877d0d3a127418985b3018e11d42c98591069a0f6c1e246e188060fe466346d19ade0e8a34ec7950ba60ea4338c1771cbd09fe23c853884431754110425784ae09fc5998b9c848f091c5ce83fb1731091e1ff824689673b347b98610881f12cc6de41eb8692185c2ea8b9309be356c13781ea87b7113409c42e99bb22e7c6cd8d65183a0b2c07182e91dc50c4e4058721075109fe7f783f5172d04ae370858e823b0c4c18a80511c51011e08e827f008e131c1a485d307b639a42078595062a19c40f5812b13f627c42648a0a825704ac37c84cb14e104ae3688a4c808f011c095467182e63e32259cb9f07f2371a095c34907b6165418a812b081e174c0a98b3d1a4209c41338275049602a46cd8ea71aca2e7c60e8e770f66361a023c0431cbe0d242e984df023205dc1d482e10f02011c5388a4d09862a82023c4950b1e1b6434e84b31eaa011c53044b394763ef453c427f84fe) (ReplayFast.packedGroup 6 0x42c24e428d879e0d8a124c2ff1e2e0ccc796837d051a14fc0cb847d049202845a2433f85fe0dcc19f43cb8b6a0ea202bc56f0182105c24c805682270f3c08943bf90a220d4261884a874f07d458a43a1879e24aa11ec3cd047a3f0a1cbc4c314e9044e1f184af02261a8427986cb12ca17021bbc2ff1e2d092e17f833304950da6122897086c71e942a4434f80860d1e34d879e8673010c1e783cd143d0c4e2d18312866f2d545f88cfb1a2a1dec68d433385fe0e0478b40df8ade3ca420e80de80a30144129401d850e0072189c3810a490c3e13c8b94860301241ec409d81461bea01dc03b01b63b62000c56f08b21594772809d0001037e21b8564808f011c172859701bd011e2b785b70336011a17ec56f082e11ec22a42f98cde110a071c0eb01c62e7217bc107159d0b9620e861881bf10743e489c10956037a11dc35304750a4624880428213175439140a5883a15bc2528ba506661224079858b0aee2eac2e485690a02042204fc56f05122d14052809f054a0224262857b194e1bcc03184170ad1060e1448183168a0a9404480a5098a15ec0f1829081970a243c8404b883a33fc025859701950b666388bfe84830c0412042d7879a1db2159c83b108a0f2c41741f58f1a07d2153c0f7093d09062a0824080130c7400442a58a7e106a08dc0130e2d02be01f8396811b16d40574065811a0192065c11b01950a7e0e8842c80130b24004429181e20a9a146c5710512159a13fce3b000109962e685c11df614ea128c27f0a79092e1c08fd30b120b641b1423b84220ea20f2c2191f7106fe2ea8539074207bc28741af883a33fa0cec61f1dc5062e0c588eb030d063620e87c90ad604c423d8056825b296c51e89f3024b0f8c584412391ce0f8c46b411d817a2cda084c28d01a901c66cd8dc71a1e36f46e78d65183a32cc15f805f08d22bc2031c57f0afa0352023c41d184213b42cb85b90f91007e1a782f91c663fcc00f80471cc604940914047803e01c42d0834f1c66094412582f91a423fcc64e8063031a011c720829107c2041c09684a9083217fc08484e8808f007c2d0834f1c66094417c8d211fe63274031856f023a0674023830f19e1047600f834f023a38ca0c6c01f069e1214719407185ae0ce4038401f869e3fcc08c8e3304a2092c12182f91a423274031801f07a22d8437685cb0b3e0acc259804304ea131c0df8e411e2a041c17285ff0bbe07943a88369094e13a4279818d13aa08ec4e189ad092a2bea0c6cff3023238cc121818d04ae12240d785470d9a1afc28c8aa8835f295457d8aa2831b38cc17c8e41031a3fcc08c8243035e151c36686c70d7e1b6473882570912385c48341af9542125457d81af114908ee2a386cd0d7e39c44e341e5893609943af8456837f0f442e58e8d00c504b612582510952150c17e859c821b1da41a3831282130cbc70482a480e3319412883370b1a0be42d183810fae1094086832c80c70d3c08482f91c663fcc597812500c6048c038406382120d3c7f981191c66092c12182f9165e3d1c64e812d003e07945b0827104ea167c2ef83bf00c606fc37684c707a6010c14f823b15250a7e2a38f510d9a1aa435184b1108225f452183a7146508ee4df890305c61eca0c7c6c10b09048e2d0837682130a7c1a78e3305f23d1c0918e4104a23fcc3648c9d0476068426b82f700e216841ea83bf031e1274084429f85ee0d3c719848500e1048e1a782f700e238cc1288c9d04763fcc17c85a1053e048c08e42f784760d3c71982510496167c259827507a6010c375873108b508ee1a78e3305ee01c42428a4914d6289c54a823b151912165c9811c85ef0d3c7f98e330496094417c8f4707c20da4259827507a6010c22d859f0b962dbc39485590b6d063e0b5818e823b168417b811d031d116e24e8256888712042e042dd84c6359c16e424d986a1712030c061049910ee07b827c86ef099c1bb41e58b461f5c1c081e484cb3e6c1324437890e15aa212ce33193a0bdc21b411589f6157408a85270e7d103e399804287c31ed41488a2486d30da46538a248523033c1488ca687a30d3c03843c587a212d47d240b9887602e21dac0d304c50d261da845883eb209c0fa882e80fb012403e41b987c6134c6e341a38dae1c020c9c3e10a7105fe71b81b8825308a4390410b8e82116a054c151030101c617c8e33049602a40388f47021635e42e882810aea044454a410b85f23fcc0548f490a0a007c03885e7193a04b4288817f021617441408e8d0252068c2a581e3015e127c385410b81523fcc0928e3304a2327423e812d02fe0be41258d811e92141400f80710bce04641b5836506c606ec2e882811d1a04a42ad82710216064c156cecd189214ea0c9c3d30ba20f142c985b3098e20ac18c87b304ae357c1c685211a22064c5a98d09055a2fba18cc821103e1d2c40e410b80e202a417c8f491fe617440948505003e179c0b28e3307a6092c092825104e2169c38a80430632042c1c687b282172d4c0858d06863326f44e784c31365064e59d8c8882530c640948ca303250bee346862c8373328c29e41a3834a0d940dd8b951a0a32a43048c1282ff066c253842509dd01c605482f91e8e05a464e812d034608cc7f98f491c66007c138827504ce0f4c24e84e10bf606e40f183f31a3a01c40bf41e381a6))) (q (ReplayFast.packedGroup 6 0x173431b80d70b2613a46088073026614d462381750af20e0c2e381b30ece0f7c13e4073800a007c03940d7800a007c1c7807382ee04ca002c4fb0b9a1d3c27d800505a613ec2e6851103c20dbc06080d7043a085c62380fb01ea03bc3ac87630292167c6c584b3031e010c0d681150aba22041e9859d021a075411685b11fe601cc1af856109d901ce0ec807309ce1e1c1188101069611941a68c27087e0a5c3f341018f0e13d435786330c3a181415e8cdf0a320404625423183b211bc25f84f50a2a1ac415e867d087e0f9c1fe8b8080e72b6423584f50d621abc31985f10d1a181415f82bd0d3a146421f82311aa200f46c7807317050dbe0f0815f1f3613ec2e68d8b0b7e0dbc24085350b02137c11142d39f3613ec07c81b3067a18440f0815f09f612042c08d9f044506ce07c84fb0b9a109c2e3859305a613a42408f9b09f61bc42df873f1821018e03181b286bb203440a880f101220141ae8806839305ac0e4424d9d66093208bcecf1672045a1c9c3bf10c90dce7ea81ae86bb167c2e5872b0225094e015801904a50d4e5d48ba286a3292c00f893b149a293c3ba88ef066f15c4055433582a617ea198c39305bf13ec1ca82df084d0c3e0b884e085e7101c02142ed808a05cc00f812e84df101402142698802010a12fc3fb008508061ff804283db0fdc02141d38806010a0e6c43107a507260828ace838f007c09941bd908607ec3f540b58b961d4203ac19b051216ec2aa406d88820f4a001c27905da0bcc1a9821100da02d408d837300060d4c17682f3042201b41238257023607bc03a818107a60e6c6be845303820d742d3887e82370d4c10885d30749000e108835305e60bb4001806d80da347c711406d83de0cc47cc8350800701b4001821106a609e45a9406d80060d4c0368279173202d664f811a80db06f4001835302a606941c5806d039230f405a867f0d0218c473e81c71cf6073418741c984f22e8c2a6826b16e502d60f78353037a01b41d8800302a606941c58c3d0cfe1a043188e7d016a071c73d81cb04f201d459f41c7973a3754134826f1ac63f5c6a240b582a60c6c05a8e7b173a375413485cf1ac502d618d80b50396097c13c8b3f064e2dca036cf591d7601b208dc53f04220d4c17782f305da120c29581ef03d207b41d2811b0b6a0e7c28e84fc837b000c29f83531dd1000e0e3800300d20cfc03acedb0f15000e0e380690a7e08441a981a50302000c07080d901ca12846958bf7011206ec2958cdb0906121c6928d31076201d45a8867a80eb0fa41358cfc800708441a980690302071c29f8153034a0bcc03a85ef0bf206f40e481d3011606ec29583350a92120c68580031ed63432001cbf3000609ac5f541d38392054c03a85ef0bf217b429f8211034a074c10083370dee11f219bccdb1ed62f7a100c21106a6342a0e9c1c902a601d42f6861b0422071c29f81a5011214ac22f848303a633647b28c8c83a70bbc1a980690422060409382f3015a054c03a85ed0cee342421885d88393054c03a85f30c620d4c0d2838b040221bc0e48c7d02a601d42f98631034a0e2c43781bd0bde17e4108835300d206040e3853f05e6022c0dd852b066a120c65781d317ba2f64001826b17a1074e0188097086a32c20dec15300ea17cc31885ef0bf20d4c03482110302071c29f81a505e60bb41c58d1f00da16f42418487037a074c0dd833710de07345ea8cb91ed632ea19bc33703ae323423ecc8f1ed62f3a19bc06904d60cda0dec35300da0bb40e382f31a3e08442de84870906117c0a980750be618c42f785f90bda19dc03481810a7e06941c58201037a06ec2a4847d1a2e345468c8bf1076210d420845499a5a2fe40188f691a6111f602c82cd0cf23c2c5fa41bd82a606941c5835300da0bb40e382f31a3e08442de8487090614fc0de826b08f9071e29f821106a6054c0d2838b01a2071c0f781e903da01b42a480750be618c41008d05071601d42f98631040217c402c82ed0aa219546478cc90b0e324a2a8c38b00ea17cc31882010bda186c7b28cd2837b06f42a4c0e101ca34320dec0750be617c431882011a0a0b240de8c8d09ee322a29fc08f08fe14ac0f7870c88fb11f407080e519f911f602c80750be617c4318820119f633f4668847d1a01128607080e5191d0d4604580c706a2128229ec5eb090e14ea298c4df0eed111e0f784468a4f17445af45258faa2dac20383fb16d114665918c0307fa301a154c0ff055113de02f808708d2180a255c2bf09ed06be0e281c1020e30a20c6c56f035e0632172cf2d0b3233fa000c56f083a0b944e084ab0b2e3874000450f899a04c437f858686f31de4287428f9d9a0fcc624837883bb07140ee81c2802b0054147450d899a1c82285c3f307e2030466145058b42155a26bcc17164a0ff460d44b580b2017c5cc447188e611c46e444b198b22cc41fc8c56895320d443383e310a1129e41f80ec894b3b347b985c089232d4c0ce8bee890b13842fd8b0e88fb020c664445b88f6161a22bc7f715a9110e013801504a510de15f86e4885b04cc3fb8c5e884b11fc285418f831e1842116c7c5045a0ff42018dee83bb07746bd441b8b9638621f0ce3118920ecc22a43d58aa2162a01bc0371d590f46135831286fb22e44b1812114ad0d8e281845886671e6435c86988217) (q (ReplayFast.packedGroup 6 0x20c042808117c20a1c1428429024e05543978af90325049e1078127083e08e200dc19b03823cbc67980b5082a1064107801b0d6a064e0cd81c11e5e06642758f670b360ae419e8364823b04740c6c01f0313172c09e415f9e5a0a241818367070a018a08ec7c702be029c3e8811d0fca029c0c484930f350626041808519c20aac2db85ad19d104763ab811d06b50616787879a82bf057c2e5819b0f8d057e0af85b682ff007c0b1c155050104e600f813882bf007c0aa415786ae1b6a09cc155027104f60aa85b6823704cc22b4109814e042c3c2410781fa12742b9810a81bf365c6d9838d1a1102fe7648c350a71024e05f8eb080af059c2918350808b0d5400f80450dda24a402286ed12c6253c2618944808b01143768a85020e1bb402180570996133c527813d031a298202bc0450ba6010c08380df0b6616442c986ed0126015c766819306a2079c0ea4057808a174c0498a5501be010c1f180570b6616442c986ed1bda079c45940938086015c04983cf162d041e376823f060a046c38380450ba6015c182811b0b66164c3768a9d0212041c62f410980860cbc7668e230ce214cc13c826d1faa2e1c62987e9158e31ac63a8c45057e057a083cf230265015e02b8093808a1bb455a4057878e046c21e4045808a037c37683b3020e015c021809314ea06e443040938dda01141d9810700ae010c06f84950126214426d8dd1025e04e2049c3e3099e371a02bc04300ae041c376809314ea132c1a8409380ae1bb426784d5147d015e08385d3008a0ecc2d985930dda39a4084805703461c040c489411eba08d202bc109020e015c022821b0416054c734801502a2055c09c85d304d6099c7348e150b66164437681630da20b6c63884210126114c4b9890a82af0ecc18f8311073209f4157812f15fa371c5cf8cb30cea307475d87cc825f113424e41098236042471b8c5e821309e43ed41078ba6046c084810704f2185c0bf8c5e820f042423185d3008a0ecc02b8305023616cc2c986ed1cd204f462f80531d9e04bc0838dc709520594659813f0086091c29484eb14d504f67348193043e068a084c463008a0c1473481090326087c0d1801504f2012409b815719820612084c6ed047d015e3768e69130e01141e380df131a1514366868912f6015c4c584cf0fb9015e06f86ed1cd2263402283c70a8a1b14359898712f60f8c2a982550a9e15dc4c886cd0d121d7409e8057091238442698109103104f606f86ed1cd2261c1f18069031a102c269881880af1bb4734898d00ae090c122827d05de233202bc22108c639a4376897b0ba60ecc18285b30b22165429282710bc20ea41d182d900ae07841ba83d6808b1bb47348045130e26344bd84c31309011602185d3008a037c2d985910b261bb424a81a9099e04f46e841a98dda29f451f84d5037904f61f184cf0a2231244a0849d1bda38240f383cf0e3e2a52022c045060a010c08d8e69027a0fc462483f30052006438880d1026a1c04108892480f70fc41f9802b076901162e980df060a046c376827904da09d457e8259037e01140d48a8314322acc2618a60808b0114631807b042a04ca0dfc11b0ba63dcc1d48e3718ae317c0f68c588353046c184865d0d0e010c06f826d15fa15342bb827900d21bb40d4823f031a2a941cb8a4e831b0634298819308f20a9a0d4cab1081901161c58c631b3a352471b8045170e3d34689823b0c6a1a7c60f8ceb03521b9a06fc11b0ba616cc2c885930dda297406f8aae831b064c2e98e69043e068c23185b30b221bb4763818d00ae09e40df40df956e2a5c1e280df1459064e10f85d30a71046e0c985d30b66165408c831502361bb44b4411b83261bb40e3811b1176048452e41c783261bb4433811f14b9064e0c981c70dda28fa0c9c5d3038e16cc2c885930dda064c0f3ca6101be29220c9c193038e1bb41a889f514ae08f450f41d5943a08f452a41938ba616cc2ca8119062a1bb423181d503261fda0eac1190ba616cc23181c70b2a0c5437687f70ba616cc2c986ed1cd2087c7d4877304a23d7413c81bf09de107453041938ba6087c3b9807b032614c20e3c1c70242047c0ea86ed115e046c42841d5838e047c09085d30b66165408c83150dda075408d839283ab228c261837c838f174c2d9859502320c54376894f0086130c4b141bd879e36f208dc5d31cd2046c1088c7f0e3906de4868121111106ce53080051489063e2d187d707021a943a781e904fe170a0afc43905cd052e0de881e8293047c3a94115892a3ef47dd411386861212086cb8f100600143fe410189b613641a84047876e0f62000c001008d037600a80dc806b00d474c40ef86ae137c23140d78c42044a061c5cb0b3e092a05bc92112b22524058c4c306a101ce150865f0d461e8a006cc5d0b6231d2002c005029616c4002814b09f61b0459a8f9b0e6a02dc0c780b10936057c244807301ae035407b83d30086137c2cf800d0966131c2e68a99003e0d7406180bb01de12c41ae87450daa1f9c0fa87de81df1c2418c40b183ce02c461b40d7800a2cd405b85910aba035a05bc4fb08ea11ec05b407380e600140a584df038d035e16f8585072901ce1a085cd000a0b7c27d858304c900167cd84fb0b9a00140398217036e3044276859305be0be41984073800a007c27d8c6d05da) (ReplayFast.packedGroup 6 0x496211804881df123c02140a78ae6029c3c2866b0215033620e8048810f13a40244011808a010c10c8f9901de004468f8683011a0dcc04382d10935032e1638126814b0d54393408f8996010a043c5d10a763b3404340779faa01dc1a4845c8117232409088f6810b0f4c02a80150ae60d8a041c0a705122d144408249054a093c17584c5019501fe4dd801f122a26dc03f88d109821b641228083134e1dac4dc83c7137a02940244083936e007c48a804305ae234403fc9bd066e26e203acff10091001600280488023142410c801080cb17e4047404980fe012403a89be8093012400f807512a1012603a8065008601242e5859f06b2299c2528125151d019603a80651312012403a80850b3e010c0418a41023e13640668a66810b01d442a40838086020c1a8885309b201ca041c07510aa01242e5859f0192012a032c08300ca240c6178a9081072a542e5818e80cb01242d083050b96010c04182e306861f045478065070e2e4c0458a6710aa129408f83e318b2365c5b3808504f2095a032c5a10b960d0c2d984c701060b8c021829307162a1c24a8065158221541b5815f0ada141a0afc2e3068a2c020abc3cf008504fe2708044827b167c36d412b81ee148471140a181ee0fb204dc1bb124902460f78388811f10c401c408b8096001403a404b82ea012c089808a809705d40258a5481170d444bf884514a2172c2cf8a37049a134409f859f00861384252833a8097010c2e5859f1e76172c1a88495011604e42638a371482294c04788f100960a2424e80b90e1e2942047c2e314a62904095874d09e607ec2c188a48113022400f808b02661fc41aa8ad48117167c0ab40898112022c047801f011204e4453835103f604cc3f882270ca1023e00f82250112229c1a889810116211c0b38a3a8117172c2cf83591476296409e80428113007c1128043079e02443ad4063851215c404482b711020bc4127806305ca023c0af4063851215c404482b7049e2204178808b00c50226044809b0142057c031c197032a018a0bac0051481007652f801d052a3032001c0030475058e0a98acf0f11055653b8a3902aa0204537415582aa29fa0aec245068a2bda0aac00514d104e609c8155136504e64d48139132a0d444d689af047a26cc05a89a482730d4409c89b282ab00144d540cd8612033432b84f30cc6231c21341398a220d44446801f1226055409c881e82ab26a44ca859f0b960d644d7813d894a049209ccd4b03f204cc1138ad2801f007c4a240018002003a01ac0010069049e000862a823b000466b40af800202ba08ac0011d31041e0008640820300041b640ed8002176a06bc0010c0102ce00086028163000430340ab8002177204fc0010dbd027669b83cd0741021e2d88256810b17ac0764083952601d603a8049003e255c0418a8b0086291c1e780851b3e2162042c4d91099020e03a8a47010302440214075810201240218075010a0d44041884106b228cc52184b30249020e02180850092020c2e5859f020205ec0328f5112be2912042c0490106172c05d81b280eb02040218087022a02141e780830292027403a80b114c9027604e8856810f02040428043079e020c043814910ae024404ecc2f10a502461e78346810f020417080830092367c02180490d560f3c146834f194a2a22042c0810092172c2cf8043003e02146cf894701ae254a042c01f06ba010c26c80830092007c20d892f066602dc61789548107012400f8083010a230c171804900860f3c16740858086012404183cf010a021c36686a30086390c47d40878f42010a042c043079e0f940244083803e24e43e188ec810301fc02189ab098626d203fc2a3009101d66cf80498092281a032c49516e1012654a8a6b0986292200eca5f01220a6469e401b83fa0d42008c45303820bdc0e24007813e060a000c18d0f8e0074003801d000204e400f80050e361cf405b81b103f6189c00886730722006a00ec30502aa02ac00e81390ede019402487d080cb06c43118e4f0f1e1eba024c30502c5007600087250b960c1409e401b836218a4361801f0e6a13cc3a484c90f7d004600f8746800f007c3aa4001827205fc00f800103121f1a000c01f0312001c0b4800100221f4439d8087010202143f28f1f0c961a5c0c24011803e05542db85cb0edd001e00d811d00ea02d4008801d084a001a00ec0b50022020c0408085017a03440ca8be10cca070c1448497040e10bc245872e800f047400d8075016a00446798083010202140038be117d219940e182891c7e1ce45f28065003a18ec5e684bf0f79007604180810f522f8c1e181750999001e03a80b50ea204740d280b3000e0204042801d06be0ad4605844b024e30046bd83210b5e2fb45e9815d1811007600e8197023a006c03a80b5002233cc040807f0f0a193404e805300921dc45a281dd1c7e0d6426b8a0680ff02d400887510882041c15a888106c219b42d285de802333cc03f845900221f82093c081010a0d146004075803604740438081010a01d460286bb06be065428387c680eb006c08e80751592006c3e3407580fe10ac44082890f0e0654219401b823a01fc0418081010a066c79780750d7607045f08287050a006c2148127099a01fc0cd86bb010602140408be1050e0a1400d801f00fe3cbc0cd86bb0382)))) (q (q (ReplayFast.packedGroup 6 0xc054401b8006006a0e1c0030385045e001811682bf000c0af421780062b9a094c00302510856001850c8423000c287420f80060a3a105c0031af5081e001856c83f3000c77741e38006078a0fbc003045107c6001877e83cb000c3d841d1800630920e3c0030a9506d600184cc8353000c717419d800627120bec003139501fe001807e8273000c09c4177800627320b3c0031385058e00182f482bb000c11541498006088a0a1c003044d04fe00189d0827b000c46a412d8006273a092c00313a50416001828a800f001c4544103800e221a078c0070fd501ae0e88143020601aa070c00303c60de2061c00710f5022600180811391020e559815714c1019622985b680af0384019806f07a601942f7404b820a30a2022c26d15f9003e26385b1024e1c4c0de8d06801b007c0018351001a02dc3e98aa502ae05243b58aab10c209144848359160e020c1e9400d816e22d40038121154a055c3a940078006003c00f8139008a0d440fd8043001a012c00389431306015c4248359096604b2007c00f06b2000c006804506a2066c007801f128a04e40fd817500ce23e412285f515ee197c5768b0f04a61afc114817d07de1e74065851e80cf298c0cd81b10a3e1af40b18a60801f010c4c2804506a200344258167001d0116021800d000a007c4a28985008a0d640ba877511f22e3c19c83d3160d01160018139109606a40fb4043803e0d0c02180051726046a021c003001a04e41a881fb0226066c0228a630362010c03382e306d623e41bb8a60808b000c09c83510686007c189804b0186099c00388f702ba250a021c1b1038d003651b800d06a2001451f400d803e28fc0018a3d027207ec003c003001a04cc288822703621b8c5768af315a60b8c13980890686127400387e6801b000c288835903622bb40948b0c80070d54103813d000628fc006804303e2000c1a8813d008a131c09f81b10a3e1af452e8175024a03c209fc13d14c6000e022800d027a131c001813f033a07940bb419d801a04f453a808114f905de25780f10d4104fe006813d154e020455740f18d0e1adc2a2817b03622a92001c045008605dc0be81f102a604f4001820b098e03c445e8ab502ae364418581b5048a067455e4043808604fc0f2c1570f5a04f45158bdb156504fe0218175024b04f419c8bdb14c1010e09e804314c6010c09e8a3f024a06c4021813d008a131c52e817b038a05d2021c1250086082c02284c7061604f400180811171010e09285d31e9a04f40018045098e007c09f85e5095e1a8435b868703ca068402181b1117907962a288ac827f011426386930415049609e800d06a201142638aa50233055c6d340f1827a000c1058a63024222f2056cc5d18c23b34102403d85ba09f201dcd431a8206f45b24037824a07e2001c0030432084409f401982ae1fea001c5d3075209c42e983a905de174c1d482790ba6081c00181530232003424e83a9003206941c583d30fde38c418b803b006e30546838dbf007a326201bc1d3006d00ee5d08b6516a61b4c59281cf007500de5ce8dd3006e343200cc0f1015a3e2c00c800d093a079208cc2070ba604643a84037839e00da04ec09d1261082e151820b003e258a103c2070089003608c800c8417007c105835d06ae046405b8081003e04f44a2420b808a054c103c00d09c1081659881bb18b107e63dc849c83eb388c76687ee83cf091440141e587e21fba0eec17f06c907565ca8db5040209bc6d983b31b61052e65087ee8153250409480a8803704e400d814a8397037c0f68648838f066c16240eb858203ac27b41c59e6e1a120cbc0cf1cd5063e257870302f7068402141638d6e17a42a3895f0b1d04d63898b5b04be2d6208bc49d0862202c07e80d305ea0a4c0ce40cb81962e5c0dd8db6819706fc0e98b9880ef01dc62b40c7823e0c3205cc18f0a6902960bf8048811b2cfc6598201195901d66e081bd1b9500460fa82b2801b0d5400f80750baa144400681a504323e6405283730d06347c10a839b067e0044046811702f615d41e9852b032e0d7c05c845f018e12d409a8c571a0e2e5c6558cbf1b82360c4fc81cb0f9e032a09ac01f00ee04d47b389f9002e00bc6b38afd00fa2dfc1a98b65164a0a64141407d837a34242968cac80ef2cc40de8c58801b01142638355003e01d42ea838b026601dc62b807d001a14842978c4918c23d3461d8c5908de073c02f81bd166218d413c827504da2b1c6268c41086e2bf203ec1bf03a631642858b3080ef007c099835500ea011426383d3076631640b1800d03762cc413c807d1daa0f2c03b4163802a0d5403a801f026601141c585110a4214bc32786e918c230ec5988ac701b6073c1ed833f02c6081203ac01f00ea00143fb811989be011203ac119043201d20e1c54b03c6128a0c6c0cd009104962be8125031a332a021c409008507061ee8042837f0fd402141bd87f2010a0ddc3fd008506e61e480428367136402141b1892a010a0d4c4d3008506861f180428337133c021419989aa010a024c4ed009106562778048832713c4024418f89f201220c6c501009106262728048830b138c0244183834201220bfc19b0091031e06880c682f702940f240b5800a02d20bac04b14ad000602d8000818f031c29e415f8266089c11b8745187d049e68485b11a4d) (q (ReplayFast.packedGroup 6 0x1fbc1f883bd043d000e00084df1faa007c0d78e2b02fe178a000c00300021414376800d0f062c3a001c0010a0a1bb41a88b0f033628fa000c0010dda0494000807f0272023c01f8b0d1892028a000c03f161a00043768009038602940f7800308da021a001c6ed000200240e3803f161a078c0e180a500061eac22285d10b66127c3b0859503de038475b8591088e3a4c70c8c4906d602140118edb1582069c0358875034221da011c03f161a1bb400481c703c600040e180a500061eac2e885b3093e1d8475b8591088e3a4c624802302a61bb4035802d161d01ae0418db6805b07b46558ce5097a01aa011c6ed000200240e3803f161a078c0e180a500061eac22285d10b66127c2ca81ef01c2312470c836b010a007c6518ac1034e1f9c43a8c5f18b212f461840038dda00240e3803f161a078c0e185d10b66164c24f80010ec2029400182db018a07bc75b8591088e3a4c70c81f918920dac042819f032a3d740c1828108a2021c13a8023005a01e401f8b0d18920004560829d00e1021e00086ed0012071c01f8b0d03c6070c24f836b010a1c740b28ac10219002601f8b0d0002312400481cb011a021c32780aa810f00fc586808d01ee01e40438e2308f2127c62480010012072c055844d050102ae6d88d95071a341a043c03f161a023407b8c490002002406f864903961bb405284a3015602bc1368155161a11d423d8afd010e15342d2859b1dae3702057c19b001902ae01f8b0d011a03dc00080a50dda16cc2c9821c811b00fc5868001011a068c09a89410ba21e5a046c001001219240468c350bf602962e88538811b000401f8b0d1892037c37681650951002613c82e1007e2c3413580a51016117c000803f161a2504380846d02ca31240d680850dda07540468afd10c2075c00482c9016607fc37140a5807e2c3462480010dda174429c81a3017e05940ea808d15fa0c7440c40a38342371a042c6ed15721bb4042803f161a31243768dc7150a023c531408583422a12036c13f03620672024c1971e8100fe01f848900021bb40248dbd1a1e06fc6e38ecd1bae14dc02fc5170019012624480010dda09a412f8db707e63b3429b80aa807f0ecc584825f161d0006000805f1cda14142da806d01720124051803f010a0bcc1f08dc68147000402f8505161a11d471280a503ed01260fb80c1015e04245868e2508ea042c0518fcb009102e602f850500da12741e98b0d015f02bc13482f3172d02be6de81d3173d01b62d080fa80bf000406986ed00da0f1c02f819108b60bf405c8b0c80bf01b41e3800100be07dc37681e3015e11d424e8ba702d2127423a80c10ade1594119810b0a821962057c06d00021bb458680b9015e105c04140b980be01b405c86ed067228aa05cc7ad01de0d42057c3c708aa15bc041406d80be1bb40368219001a066451f40ab84be36dc2418dbf0a260032042c3b3173101b66de86ed0002078c6da80d31942098c57e82c9002a017c0da815301a20544659831f03ae0024333837080bf017c376823f161d017e376800103c6007c109805f010a061c036827504da2bf40558db518be32cc6a3831f015e040c0dc81b6815700040f68269161a11dc089408584260004068816d02a2062c00a80f503d501b602f821302a61bb400081e3030e09d41368afd00da36f46558d411b620c74117839d011e040a036c00107a6126405c405f803e017c71b85d10b66164c000821303161be4712820e80bf00545b38213196900fe12f81bb173d00ae05b81b112cd0006042801f00561c8410983f300be03d40898001030e03b405540018226017c07a85270b2638940a9827502e609b457e800100da021a000c1ed18ae35046558dbf01fe08bc01f84bb03b200040e081548227017c07a82130a2238940a98cad1b9212ec0ec811304ea01e40b9826d1a86316457e822f007e03fc0ac80010c2a0eac35683d909ba12b46db4113803e061c5cc826f01da36da07ac20d042606a46cc801501562e641378db6815707b41008b9680bf08341098e251bae371c07a805f0352366400a81ea80bf017c65981d9097e05540e080aa81eb007c71b81eb01db005465a40ab9966054c0c38c5f04ea09b407f87931a8e2bf4306822f007e03b2015cb0f161a03d41368afd00ba09d4042817302da01e4376826904be0fcc6db8cad18b2350c00a80ff007e08bc015830107a6140c1d584311b8602ac230868f082103ee0f280f984da04ea07ac0f5173e074c0dd8dbd1d3e371a07ac26905e6097c5cb8e9f173100ae01583ef0435021637683f3044e021410882170d6a17ec07a81e103be044c10d8263063e1c644c740f5842e050c0ae820b03a203ec37c811304c6005413e85f70149021611386ed0ba214142d9859501ea021429a80e103b903d62e8896c810b0fcc11386ed0a0a086c0f88263003e05241e080f901ea09f437c808517fd089e34887210ba21bb4113801f047e10b2113c6ed04470444110ce8d1565087e7188ecd010d08764a08e090946083e23a80868317141400f820f07e200a4492818a8437328437c827504da090437c827b161a020c587825f1b6d02e62e880b88433023c0cd8350826b0d643804127826a0bcc0dd812681f703ec07a80c10056328417440918946202c21d405380a6005409b80b507a5000e00180908153) (ReplayFast.packedGroup 6 0x17b42f785f10c1617e404b81a50252003c0158cad1b92365c0ec811c8057000c18d81bd1b7e32ac25f815a804f30540de8c16804700042d58026803300042d580190046009e09785b6804700640018001090a024c22d849d0862051c7048c4902de05ac0068069001e01dc0b085ed0bde19dc2fc80390046009c6db8c17088a0ebc6e14027886206f460a844504ba36e2011c45f08e2128c0798c1e80330004242816f02d6003403480030b422c340e980e500321fbc62b8d0707e60eec766816108be0c941918dbf0be22bf40838db0803300340008485161a06ec0b7816b00d2054c1d983d3024e0814218816100ae17b460b8677009e11241ec8dc307561184208400d800616840008485001a0cbc7668049004611fc00c8b9903ea2e6c1e9843104ba18f42fe802702d605bc5988b5300722c9402782ff1dad009e000800307a610c42d585a102760194133826b164a2d9404c8b8880470004001832f1c462c34594819702a6035470d8d1d028e07a4194826d00060c6c5d18b53172a2cfc5a5846701d20b3414f400d800600042428023026206447b980191742009c0b5816f1662003401584a30b0e18fc71087ef04c209f4650832b00aa0372015cba116a6073c5cc846f02a6007c23d8481161a1fbc3698b9b01d20f4c05b8351076210c4090841105f6080a006c00102de3dcc00185a11d6e0c8c23d87ef07a63b5c218804f0019009e7b98003173211bc0a9831b167e076425f814502aa183430781c10d1a009c75b8c9708f62e6c3f781cd0821009e0018b9506520984135845b0b0e2e24586848101d62e6a011c02704ea009c2428ba11746099c1388b890046000c57e82bf00ba2e8c5d0847300020c6c0b78b5301ce073c06b809f0d1a0d4c71883b307e231245cd8b9707560b54586402780060004242831b004e09e45b28ba1174616ac135847315fa017411782cb04b618e4010816f16a6073c05980e901b62c3459282090939009e0018001090a054c18d8027174636746ed8d4902e205e465b8c630552184c73e84ab0089009e00084850006168418d8019174209f45c484730586008c0b78325064e2d4c1dd8b9501ce073c25a838d016219a40ed4023800616842428153167e008c013802985fe0eea013c003172e076402d847306361fbc5cc849d075a12fc21881450c1a183c346864308222c942228b9a8047076402d82c308e6000c18d83b307a62e6425f81450c1e190c0598b25089e038a010c0030b4204ea00cc485000205c400185a101f1005e1368328801b2c340938153001a06ec5d086d3012a2c92006cdc9182e145c04a40038002169c0018021001a137c0b7816b1eba00640138f5b002e25040548fc7021e00542ce8e4d006e38240c640178006000401085ab002e003426f801f161a1fbc00a864719821cd4011802b00da01445574023800600040108017001a2c343f7801502a20344067816f0c8e330439a8587024e008c57e84df00be3fd2013c0030002008400b84df001a0faa00cc0270006000401080170046137c006801f003209f40a8825312821e743f740278002000c0108017001a137c103810502a2202c00a87ee8047000c000802100f6137c006802302a2033c4a0814b04c5008e000802100f6137c0068027002a098c04987ee8043000c0a7814d019e009c1318003029e03440a68eb3017a00340118021040d008e001814d1d66053c06880bd0042006600f844304f90036001800d0001005e1f883f3005203440a8400d82e2308a001c003001a008c586849d000200b404984e10b96167c00f80b51c3204a400c818100a600dc27f813707be005c01e4023801a000c01185cb003e010405b8a73052229b451087751c3223f2020c023001a000c07781b1003e194c53d8a230eea106c4804023801a12cc0118040805b04ac0508610801b000c0168a7d001a020451f402d800601040168071001a01ac0ba877511f2019c0fd88ab001a00042638a6303623ecc586803f048612741e380a680d701c400180410342003400084c70dea048403c81b1031e2c341e3849d189201ac2d58e8c80f300042638ab5117a36442d58751146101c600084c7003e258c08c8944808300b4001804100f201c40aa4079803e02dc4ae8081127d01c62e58051153e294455686f5024206c445b8b0d016a1272028c07102ae0d4452d805103620da2038c001098e1db46d3805186a2296c47981b1161a386424e404180062abc006808114b900ee0ab884c805b01fc00084c7007600b4096403b800600ec0ce8089027100ee001803a807f07140bd403b8002131c09c803b02ce05dc0d88b0d031e0f1c0be8037893a172c2b780cd006d00ee00084c7023100b608c813880470684584401981fa058a004c157096d000e00f80010006137c002811a80071744002800304460f4a001c0090006174415640038012000400184df0ba200b454c80191c32004401140198002137c0028009000600b454c88650012000c0168a990002137c00f8005102a008c3ba8018805b000400180090fde14840d284df000a1744288801f16c6008c0168bc1007e02ec028803b008201f45cc8b3f097e29f40ab8a3e807f0014041402d8002137c00f8b63000a174440a80111c320434028803b048a2192011c00109be001465f84a91b6d0026000852f0006))) (q (ReplayFast.packedGroup 5 0xdfa00ac1330fee2b6a000c5ad0001004e2d48000801f09cc000400d8b620002005c2770001000e1ac8001801e0084006801f000200640e4801307a610c400a800b0006168400e827d064a0c9c76b87351aea013c6428153034e005c67b8bef09220a6c681400f80061684009800d002a328400785ff0bee166c0ca40218032002c002830f0001007600583d10005006600580030702000c2d082ff0659004e005800300260e0432240138016172c001874f030a0034000851d001600140c484e10026000c00683b9060212d42d0800b0b323b5c0278f6f1a66054c1e984311942003c002831b0a8615bc22c8489094e1c84048818104aa0c9c25c85770abe0ac400e8491002e006462c8c5518b631342348100803306940018043003e048404583d51189005e006801700322e5402b8c1280330084246801916c900860068b8900ae303200cc48d03562c9200bcc5518822b1c61d81ab1899004e3d48002801f0034009802507b10036001800b07020004006800b000612e47b9800f0fde05c400b400f801600142e580030b42024c01b8588801b002c00284848017002c00084df003e003c00c802307a6009c010872f07e200a401581571b6e003409188e8801b00041e984c7003e003418680cb125a00fc499402b8052008c515402980460f4c00787ad160d009e005802300020f4c00784df003e2c1c00881570f5a32f2010c02307a6008400740238016003c2e8802302ae0882011c023009a002a011c019001e2acc000800b09be007c112890b018e21aa00cc00b0ba238640058c2f001e000426380191566151436686a3187228ba010cc570033055c207400f803e2514007800b185e2982007c1750eea23e2006c01f0002137c136802100962b52005c003063612140a9800d0032003c58681bb01ca008c1d983d3195a10c40138dcb00923724014846503b201bc08a85ed0576182c33b85870282120400584111b85009e242800d00d200640078023002a32841d98b0d0376007c01384f3005600bc019803107b2011c28180ad182e026c0ca402b890a00340018019001e008c1d98027161a119c1e98431037632b40728153063601bc37785ed19ce19dc0f984131b85009e5868467000606ec65680e502a60c6c6e481d9004e00a4377811519ce0b1c1af8d84805300546508b0d037601a400f802f006600c41ec80470a06081460b809b0325009e586846701ca06ec0a98003065236cc13382cd006a350a011c00300d2168401487ee801f00640008485001a16ac0a98c49093a024c4a08e0908b6008c03a800f0412009a007c471093a10c402c80690002045c01880d91dc6) (q (ReplayFast.packedGroup 4 0x64007800b0002004c00a800d000a04e40bb81570eda386409e4005800a1dd401d80070ee223da002ca55156a00140648aa2801b005400180090032003452a8a29023e1eb4345400d801a0f4c00c800911662c5a001c0090032003c005800d000600544248863003a055c3b685110d2620043f9877100c20042004c019001e002c000800d002a00240ba8015002e14440398020802f00540ba800302be01cc0018865004206c405a801180060042004c003001204e400b835103620da401181fd00361fec3b8801187a612740088df480472bd410a8b1c802f1dd400b400982ae151436686a31792055c2a286cd0d4600243678661004a0d3c011402582ae000c3fa830703ce1dc41e98b16803300040018015003206cc0cc802102ae1514367866100460c1c0f380bb10d5008e2a286cf0cc2000c00287750f1e1ffc3f6806310b90086001885b000a219200ec00310be00144364019800600644248335000a298a00cc1750eea05d4007800b0002000c00b8351066a0dec0d880f10ee20f4c24e83a6802f001447c80bb14c10056000800d00060d7400b80b7000a258c4a281b302ae151400a86cd0d4604443db8936802f1444001851b0002003400c815f12c21d4400b40198a22000c28d80010102030c4a18111002f06c41e9849d013a) (ReplayFast.packedGroup 0 0xf80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22535 : (runProg 6 (evenMask 217) (s22535,get4 s22535 0) p22535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 46] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h116 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u60 := (R u124 Z3071 124)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s22535 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4781 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R (R (R Z5681 u45 45) u100 100) u114 114),Z779,Z779⟩,⟨Z1829,(R Z6972 u28 28),Z1829,Z1829⟩,⟨Z3384,Z7823,Z3384,Z3384⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4948 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R (R (R Z5811 u53 53) u107 107) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2019 71),Z7181,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3649⟩,⟨⟨(R u1 Z392 1),(R (R Z5282 u107 107) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R u61 (R Z6495 u28 28) 61),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2441,Z7422,Z2441,Z2441⟩,Z3986⟩,⟨⟨Z593,(R (R Z5469 u53 53) u106 106),Z593,Z593⟩,⟨(R u93 Z1592 93),Z6821,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2872 u115 115) u120 120),Z7640,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4832 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R Z5718 u107 107),Z804,Z804⟩,⟨Z1909,Z7009,Z1909,Z1909⟩,Z3452⟩,⟨⟨Z290,(R (R Z4999 u100 100) u120 120),Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5839 u53 53) u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2080 u120 120),Z7223,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3712⟩,⟨⟨Z459,(R Z5356 u100 100),Z459,Z459⟩,⟨Z1373,Z6718,Z1373,Z1373⟩,⟨Z2485,Z7464,Z2485,Z2485⟩,(R Z4082 u106 106)⟩,⟨⟨(R u93 Z644 93),(R (R Z5595 u100 100) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1653 u94 94),(R Z6845 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7705,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4860 u45 45) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R (R (R Z5762 u45 45) u106 106) u114 114),Z859,Z859⟩,⟨Z1951,(R Z7085 u28 28),Z1951,Z1951⟩,Z3519⟩,⟨⟨(R u71 Z322 71),(R Z5198 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R u61 Z6003 61),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2210 u41 41) u59 59),Z7268,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3763⟩,⟨⟨Z514,(R (R Z5378 u53 53) u106 106),Z514,Z514⟩,⟨(R u84 Z1428 84),Z6756,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2551 121),(R Z7523 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4267 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5628 u45 45) u53 53),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z6871,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z3258 u125 125),(R Z7747 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R (R Z4628 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4888 u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5785 u53 53) u63 63) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R Z7134 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R (R Z5254 u53 53) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R u61 (R Z6195 u28 28) 61),Z1182,Z1182⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),Z7338,(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,Z3831⟩,⟨⟨Z557,(R (R Z5405 u114 114) u120 120),Z557,Z557⟩,⟨(R u93 Z1490 93),Z6793,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2761,(R Z7590 u28 28),Z2761,Z2761⟩,(R Z4430 u106 106)⟩,⟨⟨(R u71 Z739 71),(R (R Z5658 u100 100) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1771,Z6920,Z1771,Z1771⟩,⟨Z3325,Z7777,Z3325,Z3325⟩,(R (R Z4719 u53 53) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4790 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R (R Z5687 u100 100) u114 114),Z788,Z788⟩,⟨(R Z1839 u52 52),Z6978,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3390,Z7834,Z3390,Z3390⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z5819 u45 45) u53 53),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2030,Z7194,Z2030,Z2030⟩,Z3658⟩,⟨⟨(R u65 Z421 65),(R Z5297 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6543 u28 28) 61),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2450 u107 107),(R Z7446 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R Z4010 u106 106)⟩,⟨⟨Z597,(R (R Z5482 u45 45) u114 114),Z597,Z597⟩,⟨Z1604,(R Z6829 u28 28),Z1604,Z1604⟩,⟨Z2888,Z7660,Z2888,Z2888⟩,(R (R Z4499 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4840 u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R (R Z5740 u114 114) u120 120),Z808,Z808⟩,⟨Z1920,Z7018,Z1920,Z1920⟩,Z3458⟩,⟨⟨Z294,(R (R Z5018 u106 106) u120 120),Z294,Z294⟩,⟨Z1108,(R (R Z5847 u53 53) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z7248 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3718⟩,⟨⟨Z478,(R (R Z5362 u63 63) u100 100),Z478,Z478⟩,⟨Z1388,Z6724,Z1388,Z1388⟩,⟨Z2489,Z7471,Z2489,Z2489⟩,(R Z4206 u100 100)⟩,⟨⟨Z654,(R (R Z5608 u106 106) u107 107),Z654,Z654⟩,⟨(R Z1658 u94 94),Z6852,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7714,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R (R Z4578 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4865 u106 106) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,Z7102,Z1957,Z1957⟩,Z3531⟩,⟨⟨(R u71 Z327 71),(R Z5205 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R u61 Z6039 61),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,Z7274,Z2243,Z2243⟩,Z3778⟩,⟨⟨Z540,(R Z5383 u107 107),Z540,Z540⟩,⟨Z1432,Z6761,Z1432,Z1432⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7530 u28 28),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4279 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5638 u114 114) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,Z6880,Z1715,Z1715⟩,⟨(R Z3263 u125 125),(R Z7751 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R Z4898 u53 53) u120 120),Z141,Z141⟩,⟨(R u84 Z1002 84),(R (R (R Z5791 u45 45) u107 107) u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z7147,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5263 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R u61 Z6275 61),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7357 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z573,(R (R Z5411 u63 63) u115 115),Z573,Z573⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6799,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2769 u125 125),Z7605,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4455 u53 53)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z6929,Z1788,Z1788⟩,⟨Z3335,Z7797,Z3335,Z3335⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4795 u53 53),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,(R (R (R Z5694 u53 53) u100 100) u114 114),Z796,Z796⟩,⟨(R Z1893 u45 45),Z6988,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3427⟩,⟨⟨Z247,(R Z4987 u53 53),Z247,Z247⟩,⟨Z1072,(R (R (R Z5824 u45 45) u53 53) u114 114),Z1072,Z1072⟩,⟨Z2042,Z7198,Z2042,Z2042⟩,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5340 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R u61 (R Z6567 u28 28) 61),Z1328,Z1328⟩,⟨Z2454,(R Z7450 u28 28),Z2454,Z2454⟩,(R Z4030 u115 115)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5505 u53 53) u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6835,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2955 121),Z7668,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4512 u63 63) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4845 u53 53) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5751 u63 63) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z7043 u28 28),Z1924,Z1924⟩,Z3472⟩,⟨⟨Z298,(R Z5036 u114 114),Z298,Z298⟩,⟨(R Z1123 u94 94),(R (R (R Z5857 u53 53) u114 114) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z7252 u28 28),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3753⟩,⟨⟨(R Z488 u106 106),(R Z5367 u114 114),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1392,(R Z6738 u28 28),Z1392,Z1392⟩,⟨Z2499,Z7482,Z2499,Z2499⟩,(R Z4223 u45 45)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5613 u53 53) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6859,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7733 u28 28),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4875 u63 63) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1966,Z7123,Z1966,Z1966⟩,Z3546⟩,⟨⟨(R u71 Z331 71),(R Z5238 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R u61 Z6103 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,Z7294,Z2249,Z2249⟩,Z3784⟩,⟨⟨(R Z545 u107 107),(R (R Z5391 u45 45) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u124 Z1436 124),Z6780,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z7543,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,(R Z4300 u53 53)⟩,⟨⟨(R u7 Z716 7),(R (R Z5644 u115 115) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z6904,Z1729,Z1729⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7759 u28 28),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩,(R Z4671 u63 63)⟩⟩,⟨⟨⟨Z163,(R Z4925 u100 100),Z163,Z163⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5798 u53 53) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),Z7154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3617⟩,⟨⟨(R u71 Z363 71),(R (R Z5271 u106 106) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R u61 Z6323 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2347 u125 125),Z7378,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3895⟩,⟨⟨Z581,(R Z5437 u114 114),Z581,Z581⟩,⟨(R (R Z1579 u29 29) u63 63),Z6807,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u126 Z2807 126),Z7613,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4470 u100 100)⟩,⟨⟨Z758,(R (R (R Z5668 u53 53) u100 100) u106 106),Z758,Z758⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6937,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z3353,Z7802,Z3353,Z3353⟩,(R Z4747 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4812 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R (R (R Z5704 u53 53) u63 63) u100 100),Z800,Z800⟩,⟨Z1902,(R Z6995 u28 28),Z1902,Z1902⟩,Z3437⟩,⟨⟨Z270,(R (R Z4994 u45 45) u100 100),Z270,Z270⟩,⟨Z1082,(R (R (R Z5832 u45 45) u53 53) u120 120),Z1082,Z1082⟩,⟨Z2058,Z7208,Z2058,Z2058⟩,Z3679⟩,⟨⟨Z440,(R Z5352 u100 100),Z440,Z440⟩,⟨(R (R Z1340 u94 94) u122 122),(R u61 Z6627 61),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7456,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4058⟩,⟨⟨Z632,(R (R Z5590 u45 45) u100 100),Z632,Z632⟩,⟨Z1640,(R Z6841 u28 28),Z1640,Z1640⟩,⟨(R u121 Z2962 121),(R Z7692 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4539 u53 53)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5756 u106 106) u107 107) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R Z7058 u28 28),Z1937,Z1937⟩,Z3501⟩,⟨⟨(R u7 Z317 7),(R (R Z5046 u63 63) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5867 u63 63) u115 115) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,Z7259,Z2194,Z2194⟩,Z3759⟩,⟨⟨(R Z492 u106 106),(R (R Z5374 u45 45) u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1423,Z6744,Z1423,Z1423⟩,⟨(R Z2503 u110 110),(R Z7502 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R Z4243 u120 120)⟩,⟨⟨Z680,(R (R Z5621 u53 53) u107 107),Z680,Z680⟩,⟨(R u65 Z1695 65),Z6864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3245,(R Z7742 u28 28),Z3245,Z3245⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4880 u45 45) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R (R Z5779 u53 53) u106 106) u115 115),Z935,Z935⟩,⟨(R Z1974 u110 110),(R Z7130 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3564⟩,⟨⟨(R u7 Z335 7),(R (R Z5248 u100 100) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R u61 Z6151 61),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,Z7301,Z2257,Z2257⟩,Z3827⟩,⟨⟨Z550,(R Z5397 u114 114),Z550,Z550⟩,⟨(R u124 (R u84 Z1440 84) 124),Z6786,(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨Z2752,Z7557,Z2752,Z2752⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5653 u100 100) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6910,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z3318,(R Z7765 u28 28),Z3318,Z3318⟩,(R (R Z4683 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4940 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5803 u53 53) u107 107) u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2012 71),Z7166,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3642⟩,⟨⟨(R u71 Z368 71),(R (R Z5276 u63 63) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u61 Z6375 61),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2429,(R Z7413 u28 28),Z2429,Z2429⟩,Z3947⟩,⟨⟨Z587,(R (R Z5450 u53 53) u100 100),Z587,Z587⟩,⟨(R u93 Z1583 93),Z6813,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2831,Z7627,Z2831,Z2831⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z771,(R (R Z5673 u100 100) u107 107),Z771,Z771⟩,⟨Z1822,Z6945,Z1822,Z1822⟩,⟨Z3373,Z7812,Z3373,Z3373⟩,(R Z4772 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4783 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R (R (R Z5683 u45 45) u53 53) u100 100),Z780,Z780⟩,⟨Z1831,Z6975,Z1831,Z1831⟩,⟨Z3385,Z7824,Z3385,Z3385⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4949 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5813 u53 53) u63 63) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2021 71),Z7182,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3651⟩,⟨⟨(R u1 Z398 1),(R (R Z5286 u45 45) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u61 Z6503 61),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2443,(R Z7434 u28 28),Z2443,Z2443⟩,Z3990⟩,⟨⟨Z594,(R (R Z5470 u106 106) u120 120),Z594,Z594⟩,⟨(R u93 Z1594 93),Z6823,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2873 u115 115) u120 120),(R Z7644 u28 28),(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4834 u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,(R (R Z5722 u107 107) u120 120),Z805,Z805⟩,⟨Z1911,Z7012,Z1911,Z1911⟩,Z3454⟩,⟨⟨Z291,(R (R Z5001 u63 63) u100 100),Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5840 u114 114) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7240,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3713⟩,⟨⟨Z469,(R (R Z5357 u100 100) u114 114),Z469,Z469⟩,⟨Z1379,Z6719,Z1379,Z1379⟩,⟨Z2486,Z7465,Z2486,Z2486⟩,(R Z4107 u53 53)⟩,⟨⟨Z647,(R (R Z5597 u63 63) u100 100),Z647,Z647⟩,⟨(R Z1654 u94 94),(R Z6847 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z3057 121),Z7707,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4861 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R (R Z5763 u45 45) u106 106) u115 115),Z864,Z864⟩,⟨Z1953,Z7090,Z1953,Z1953⟩,Z3521⟩,⟨⟨(R u71 Z324 71),(R Z5200 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R u61 Z6011 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7269,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3764⟩,⟨⟨Z515,(R (R Z5379 u106 106) u120 120),Z515,Z515⟩,⟨(R u124 (R u84 Z1429 84) 124),Z6757,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7524 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z4271⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5632 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z6874,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z3259 u125 125),(R Z7748 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R (R Z4634 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4891 u114 114) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u115 115),(R (R (R Z5787 u63 63) u106 106) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1984 7),(R Z7136 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3572⟩,⟨⟨(R u7 Z340 7),(R (R Z5255 u100 100) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R u61 Z6203 61),Z1197,Z1197⟩,⟨Z2334,Z7346,Z2334,Z2334⟩,Z3832⟩,⟨⟨Z561,(R (R Z5407 u63 63) u114 114),Z561,Z561⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6794,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2764,(R Z7592 u28 28),Z2764,Z2764⟩,(R Z4434 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5659 u53 53) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R Z6922 u28 28),Z1773,Z1773⟩,⟨Z3326,Z7778,Z3326,Z3326⟩,(R (R Z4726 u63 63) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,(R (R Z5689 u53 53) u100 100),Z790,Z790⟩,⟨(R Z1842 u52 52),Z6979,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3422,Z7837,Z3422,Z3422⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4979 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5820 u45 45) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2035,Z7195,Z2035,Z2035⟩,Z3661⟩,⟨⟨(R u65 Z422 65),(R (R Z5309 u53 53) u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 (R Z6547 u28 28) 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2451,(R Z7447 u28 28),Z2451,Z2451⟩,(R Z4014 u107 107)⟩,⟨⟨Z598,(R Z5493 u63 63),Z598,Z598⟩,⟨Z1606,Z6831,Z1606,Z1606⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7662,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4500 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4841 u45 45) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,(R (R Z5742 u63 63) u114 114),Z809,Z809⟩,⟨Z1921,Z7019,Z1921,Z1921⟩,Z3469⟩,⟨⟨Z295,(R (R Z5020 u63 63) u106 106),Z295,Z295⟩,⟨Z1112,(R (R Z5849 u53 53) u63 63),Z1112,Z1112⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7249 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3719⟩,⟨⟨Z480,(R Z5363 u106 106),Z480,Z480⟩,⟨Z1389,Z6726,Z1389,Z1389⟩,⟨Z2490,Z7474,Z2490,Z2490⟩,Z4211⟩,⟨⟨Z657,(R (R Z5609 u45 45) u106 106),Z657,Z657⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7715,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R (R Z4579 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4867 u63 63) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R (R Z5768 u106 106) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1960,Z7111,Z1960,Z1960⟩,Z3533⟩,⟨⟨(R u71 Z328 71),(R Z5210 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R u61 Z6071 61),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,Z7275,Z2244,Z2244⟩,Z3780⟩,⟨⟨(R Z541 u107 107),(R (R Z5386 u53 53) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u124 Z1433 124),(R Z6769 u28 28),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7539,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u7 Z710 7),(R (R Z5639 u53 53) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R Z6891 u28 28),Z1723,Z1723⟩,⟨(R u126 (R u124 Z3291 124) 126),(R Z7753 u28 28),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨Z156,(R (R Z4900 u53 53) u63 63),Z156,Z156⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5795 u45 45) u63 63) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1992 7),Z7148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3613⟩,⟨⟨(R u7 Z344 7),(R (R Z5268 u106 106) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),(R u61 Z6307 61),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7361 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3868⟩,⟨⟨Z576,(R (R Z5412 u53 53) u120 120),Z576,Z576⟩,⟨Z1553,Z6801,Z1553,Z1553⟩,⟨(R Z2770 u125 125),Z7607,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4458 u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5664 u45 45) u100 100) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z6933,Z1790,Z1790⟩,⟨Z3337,Z7798,Z3337,Z3337⟩,(R Z4741 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4796 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z797,(R (R (R Z5695 u100 100) u114 114) u120 120),Z797,Z797⟩,⟨(R (R Z1895 u45 45) u53 53),(R Z6992 u28 28),(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,Z3428⟩,⟨⟨Z267,(R Z4991 u100 100),Z267,Z267⟩,⟨Z1076,(R (R (R Z5825 u45 45) u114 114) u120 120),Z1076,Z1076⟩,⟨Z2044,Z7201,Z2044,Z2044⟩,Z3674⟩,⟨⟨(R u65 Z430 65),(R Z5342 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u61 Z6603 61),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2459,(R Z7452 u28 28),Z2459,Z2459⟩,(R Z4038 u120 120)⟩,⟨⟨Z626,(R Z5587 u100 100),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),Z6836,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2956 121),Z7669,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4846 u100 100) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z7046,Z1925,Z1925⟩,Z3489⟩,⟨⟨(R u7 Z302 7),(R Z5038 u53 53),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5859 u53 53) u63 63) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z7253 u28 28),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3754⟩,⟨⟨(R Z489 u106 106),(R Z5368 u115 115),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1393,Z6740,Z1393,Z1393⟩,⟨Z2500,Z7483,Z2500,Z2500⟩,Z4227⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5616 u63 63) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6860,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 (R Z3120 u122 122) 124),(R Z7734 u28 28),(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩,(R (R Z4598 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u114 114),(R (R (R Z5775 u53 53) u106 106) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1969,Z7124,Z1969,Z1969⟩,Z3547⟩,⟨⟨(R u71 Z332 71),(R Z5243 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R u61 Z6111 61),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2251,(R Z7297 u28 28),Z2251,Z2251⟩,Z3789⟩,⟨⟨Z546,(R (R Z5392 u45 45) u115 115),Z546,Z546⟩,⟨(R u84 Z1437 84),(R Z6783 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z7547,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z719 7),(R (R Z5646 u63 63) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z6905,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7760 u28 28),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩,(R Z4672 u63 63)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4927 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5799 u107 107) u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),Z7155,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3618⟩,⟨⟨(R u71 Z364 71),(R (R Z5272 u106 106) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),(R u61 Z6331 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z7379,Z2401,Z2401⟩,Z3923⟩,⟨⟨Z583,(R Z5439 u53 53),Z583,Z583⟩,⟨(R u93 Z1580 93),(R Z6808 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2818 126),Z7614,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨Z761,(R (R (R Z5669 u100 100) u106 106) u120 120),Z761,Z761⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6939,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z3355,Z7804,Z3355,Z3355⟩,(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4826 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,(R (R (R Z5706 u63 63) u100 100) u120 120),Z801,Z801⟩,⟨Z1903,(R Z6996 u28 28),Z1903,Z1903⟩,Z3441⟩,⟨⟨Z287,(R Z4995 u100 100),Z287,Z287⟩,⟨Z1088,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1088,Z1088⟩,⟨Z2071,Z7211,Z2071,Z2071⟩,Z3707⟩,⟨⟨Z452,(R (R Z5353 u100 100) u106 106),Z452,Z452⟩,⟨Z1341,(R u61 Z6635 61),Z1341,Z1341⟩,⟨(R (R Z2477 u46 46) u64 64),Z7460,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z4059⟩,⟨⟨(R u93 Z635 93),(R Z5591 u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1641,(R Z6842 u28 28),Z1641,Z1641⟩,⟨(R u121 Z2963 121),(R Z7693 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4551 u63 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4853 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5757 u53 53) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7072 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3503⟩,⟨⟨(R u71 Z319 71),(R (R Z5050 u63 63) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R (R Z5870 u53 53) u63 63) u120 120),Z1129,Z1129⟩,⟨Z2196,Z7260,Z2196,Z2196⟩,Z3760⟩,⟨⟨Z499,(R Z5375 u106 106),Z499,Z499⟩,⟨(R u124 Z1424 124),Z6749,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2504 u110 110),Z7508,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R Z4251 u63 63)⟩,⟨⟨Z683,(R (R Z5622 u107 107) u120 120),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3246,(R Z7743 u28 28),Z3246,Z3246⟩,(R (R Z4618 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4883 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z5780 u106 106) u115 115) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u110 110),(R Z7131 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3566⟩,⟨⟨(R u7 Z336 7),(R (R Z5249 u100 100) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R u61 Z6155 61),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,Z7302,Z2260,Z2260⟩,Z3828⟩,⟨⟨Z551,(R Z5399 u53 53),Z551,Z551⟩,⟨(R u93 Z1484 93),Z6788,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2755,Z7561,Z2755,Z2755⟩,Z4342⟩,⟨⟨(R u7 Z725 7),(R (R Z5655 u45 45) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z6913,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨Z3319,(R Z7767 u28 28),Z3319,Z3319⟩,(R (R Z4690 u63 63) u114 114)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4942 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2013 71),Z7173,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3644⟩,⟨⟨(R u71 Z369 71),(R (R Z5277 u45 45) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),(R u61 Z6391 61),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2430,Z7414,Z2430,Z2430⟩,(R Z3971 u63 63)⟩,⟨⟨Z588,(R (R Z5453 u63 63) u100 100),Z588,Z588⟩,⟨Z1586,Z6814,Z1586,Z1586⟩,⟨Z2832,(R Z7633 u28 28),Z2832,Z2832⟩,(R (R Z4482 u45 45) u100 100)⟩,⟨⟨Z774,(R (R (R Z5676 u53 53) u100 100) u107 107),Z774,Z774⟩,⟨Z1823,(R Z6949 u28 28),Z1823,Z1823⟩,⟨Z3375,Z7818,Z3375,Z3375⟩,(R Z4774 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4787 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R (R (R Z5684 u45 45) u100 100) u120 120),Z783,Z783⟩,⟨Z1833,Z6976,Z1833,Z1833⟩,⟨Z3386,Z7827,Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4951 u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R (R (R Z5815 u63 63) u107 107) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2022 71),(R Z7192 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3653⟩,⟨⟨(R u65 Z415 65),(R (R Z5288 u45 45) u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R u61 Z6519 61),Z1288,Z1288⟩,⟨(R Z2448 u107 107),(R Z7444 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3998⟩,⟨⟨Z595,(R (R Z5472 u63 63) u106 106),Z595,Z595⟩,⟨(R u93 Z1595 93),Z6824,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z7645 u28 28),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4838 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z806,(R (R Z5729 u45 45) u120 120),Z806,Z806⟩,⟨Z1914,Z7013,Z1914,Z1914⟩,Z3455⟩,⟨⟨Z292,(R (R Z5015 u106 106) u114 114),Z292,Z292⟩,⟨Z1103,(R (R Z5842 u63 63) u114 114),Z1103,Z1103⟩,⟨(R (R Z2082 u100 100) u120 120),Z7241,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3715⟩,⟨⟨Z472,(R (R Z5359 u53 53) u100 100),Z472,Z472⟩,⟨Z1381,(R Z6721 u28 28),Z1381,Z1381⟩,⟨Z2487,Z7469,Z2487,Z2487⟩,(R Z4119 u63 63)⟩,⟨⟨Z652,(R Z5598 u106 106),Z652,Z652⟩,⟨(R Z1655 u94 94),Z6849,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u124 (R u116 Z3102 116) 124),Z7708,(R u124 (R u116 Z3102 116) 124),(R u124 (R u116 Z3102 116) 124)⟩,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4862 u106 106) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R (R (R Z5764 u45 45) u53 53) u106 106),Z882,Z882⟩,⟨Z1954,Z7091,Z1954,Z1954⟩,Z3528⟩,⟨⟨(R u71 Z325 71),(R Z5203 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R u61 Z6015 61),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2213 u41 41) u59 59),Z7272,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3775⟩,⟨⟨Z518,(R (R Z5381 u63 63) u106 106),Z518,Z518⟩,⟨(R u124 Z1430 124),Z6759,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z7526 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4274 u106 106)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5633 u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1706,Z6875,Z1706,Z1706⟩,⟨(R Z3260 u125 125),(R Z7749 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩,(R (R Z4635 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4893 u63 63) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5789 u45 45) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),Z7140,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3575⟩,⟨⟨(R u7 Z341 7),(R (R Z5257 u63 63) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R u61 Z6247 61),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,(R Z7354 u28 28),Z2336,Z2336⟩,Z3854⟩,⟨⟨Z564,(R (R Z5408 u53 53) u115 115),Z564,Z564⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6796 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2766 u125 125),(R Z7593 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4439 u45 45)⟩,⟨⟨(R u71 Z742 71),(R (R Z5660 u100 100) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,Z6925,Z1779,Z1779⟩,⟨Z3328,Z7779,Z3328,Z3328⟩,(R (R Z4727 u63 63) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4793 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R (R Z5692 u63 63) u100 100),Z791,Z791⟩,⟨(R Z1843 u52 52),(R Z6982 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3424,Z7843,Z3424,Z3424⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4981 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5822 u45 45) u63 63),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2036,Z7196,Z2036,Z2036⟩,Z3663⟩,⟨⟨(R u65 Z424 65),(R Z5321 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u61 (R Z6551 u28 28) 61),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u107 107),(R Z7448 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z4022⟩,⟨⟨Z599,(R (R Z5498 u63 63) u114 114),Z599,Z599⟩,⟨Z1614,Z6832,Z1614,Z1614⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7663,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4842 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z810,(R (R Z5746 u63 63) u115 115),Z810,Z810⟩,⟨Z1922,Z7027,Z1922,Z1922⟩,Z3470⟩,⟨⟨Z296,(R (R Z5023 u107 107) u114 114),Z296,Z296⟩,⟨Z1114,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1114,Z1114⟩,⟨Z2151,(R Z7250 u28 28),Z2151,Z2151⟩,Z3732⟩,⟨⟨Z483,(R Z5364 u107 107),Z483,Z483⟩,⟨Z1390,Z6727,Z1390,Z1390⟩,⟨Z2497,Z7478,Z2497,Z2497⟩,(R Z4214 u106 106)⟩,⟨⟨Z663,(R (R Z5611 u106 106) u114 114),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6857,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7723,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R (R Z4586 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4869 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R (R Z5770 u53 53) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1962,(R Z7118 u28 28),Z1962,Z1962⟩,Z3534⟩,⟨⟨(R u71 Z329 71),(R Z5221 u63 63),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R u61 Z6075 61),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2246,Z7283,Z2246,Z2246⟩,Z3782⟩,⟨⟨(R Z543 u107 107),(R (R Z5387 u107 107) u120 120),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1434 84),Z6771,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2632,Z7541,Z2632,Z2632⟩,(R Z4298 u53 53)⟩,⟨⟨(R u7 Z713 7),(R (R Z5640 u114 114) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z6901,Z1724,Z1724⟩,⟨(R u126 Z3293 126),(R Z7754 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4659 u53 53)⟩⟩,⟨⟨⟨Z159,(R (R Z4902 u63 63) u120 120),Z159,Z159⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5796 u107 107) u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1993 7),Z7149,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3615⟩,⟨⟨(R u71 Z361 71),(R (R Z5269 u45 45) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R u61 (R Z6311 u28 28) 61),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7370,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3875⟩,⟨⟨Z577,(R (R Z5414 u53 53) u63 63),Z577,Z577⟩,⟨(R Z1574 u29 29),Z6802,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2771 u125 125),Z7608,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4466 u63 63)⟩,⟨⟨(R u71 Z749 71),(R (R Z5665 u100 100) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6934,Z1791,Z1791⟩,⟨Z3351,Z7799,Z3351,Z3351⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4798 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,(R (R (R Z5697 u63 63) u100 100) u114 114),Z798,Z798⟩,⟨Z1899,(R Z6993 u28 28),Z1899,Z1899⟩,Z3430⟩,⟨⟨Z268,(R (R Z4992 u100 100) u106 106),Z268,Z268⟩,⟨Z1077,(R (R (R Z5827 u45 45) u63 63) u114 114),Z1077,Z1077⟩,⟨Z2047,(R Z7205 u28 28),Z2047,Z2047⟩,Z3675⟩,⟨⟨(R u65 Z431 65),(R Z5343 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u61 Z6611 61),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2461,Z7454,Z2461,Z2461⟩,(R Z4046 u63 63)⟩,⟨⟨(R u93 Z628 93),(R (R Z5588 u100 100) u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2957 121),(R Z7689 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4848 u63 63) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5754 u106 106) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z7048,Z1928,Z1928⟩,Z3498⟩,⟨⟨(R u7 Z314 7),(R Z5041 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5861 u63 63) u114 114) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z7254 u28 28),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3756⟩,⟨⟨(R Z490 u106 106),(R Z5369 u53 53),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1421,Z6741,Z1421,Z1421⟩,⟨(R Z2501 u110 110),(R Z7491 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R Z4230 u114 114)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5617 u45 45) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6862,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z3201 126),(R Z7737 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4602 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4877 u45 45) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R (R (R Z5776 u106 106) u114 114) u120 120),Z917,Z917⟩,⟨(R Z1971 u110 110),(R Z7128 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3550⟩,⟨⟨(R u71 Z333 71),(R Z5244 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R u61 (R Z6131 u28 28) 61),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z7298,Z2253,Z2253⟩,Z3823⟩,⟨⟨Z547,(R (R Z5393 u45 45) u53 53),Z547,Z547⟩,⟨(R u124 (R u84 Z1438 84) 124),Z6784,(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2748,Z7548,Z2748,Z2748⟩,(R Z4311 u63 63)⟩,⟨⟨(R u7 Z720 7),(R (R Z5647 u53 53) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6908,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u126 Z3306 126),(R Z7762 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4674 u114 114) u115 115)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4928 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5801 u63 63) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),Z7163,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3619⟩,⟨⟨(R u71 Z365 71),(R (R Z5273 u53 53) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u120 120),(R u61 Z6335 61),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2425 u45 45) u63 63),Z7388,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,(R Z3927 u100 100)⟩,⟨⟨Z584,(R (R Z5444 u100 100) u106 106),Z584,Z584⟩,⟨(R u93 Z1581 93),Z6810,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2821 u114 114) u120 120),Z7615,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,(R (R Z4475 u100 100) u106 106)⟩,⟨⟨Z768,(R (R (R Z5671 u63 63) u100 100) u106 106),Z768,Z768⟩,⟨Z1819,Z6940,Z1819,Z1819⟩,⟨Z3357,Z7808,Z3357,Z3357⟩,(R Z4750 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,(R (R Z5714 u106 106) u120 120),Z802,Z802⟩,⟨Z1905,(R Z6997 u28 28),Z1905,Z1905⟩,Z3443⟩,⟨⟨Z288,(R (R Z4996 u100 100) u114 114),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5836 u45 45) u63 63) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7219,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3708⟩,⟨⟨Z453,(R (R Z5354 u100 100) u107 107),Z453,Z453⟩,⟨Z1358,(R u61 Z6675 61),Z1358,Z1358⟩,⟨(R (R Z2478 u46 46) u64 64),Z7461,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u93 Z637 93),(R (R Z5592 u100 100) u114 114),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1642,(R Z6843 u28 28),Z1642,Z1642⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7696 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4856 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5758 u106 106) u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7077,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3505⟩,⟨⟨(R u71 Z320 71),(R (R Z5055 u63 63) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R u61 Z5959 61),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z7265,Z2198,Z2198⟩,Z3761⟩,⟨⟨Z500,(R (R Z5376 u106 106) u114 114),Z500,Z500⟩,⟨(R u84 Z1425 84),Z6751,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2506 u110 110),(R Z7512 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z4263⟩,⟨⟨Z689,(R (R Z5624 u63 63) u107 107),Z689,Z689⟩,⟨(R u65 Z1700 65),Z6866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3256,(R Z7744 u28 28),Z3256,Z3256⟩,(R (R Z4619 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4885 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R (R (R Z5782 u63 63) u106 106) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1976 u110 110),(R Z7132 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3568⟩,⟨⟨(R u7 Z337 7),(R (R Z5250 u45 45) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R u61 Z6175 61),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2265 u60 60),Z7325,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3829⟩,⟨⟨Z553,(R (R Z5403 u114 114) u115 115),Z553,Z553⟩,⟨(R u93 Z1485 93),Z6789,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2757,Z7581,Z2757,Z2757⟩,(R Z4368 u63 63)⟩,⟨⟨(R u71 Z733 71),(R Z5656 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,Z6916,Z1768,Z1768⟩,⟨Z3321,Z7769,Z3321,Z3321⟩,(R (R Z4691 u63 63) u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4946 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1017 84),(R (R (R Z5806 u63 63) u107 107) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),(R Z7178 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3645⟩,⟨⟨(R u71 Z370 71),(R Z5278 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R u61 (R Z6411 u28 28) 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2435,Z7418,Z2435,Z2435⟩,Z3974⟩,⟨⟨Z590,(R (R Z5465 u45 45) u106 106),Z590,Z590⟩,⟨(R u93 Z1590 93),Z6815,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2865,Z7636,Z2865,Z2865⟩,(R (R Z4484 u45 45) u100 100)⟩,⟨⟨Z777,(R (R (R Z5679 u63 63) u100 100) u107 107),Z777,Z777⟩,⟨Z1825,Z6955,Z1825,Z1825⟩,⟨Z3380,Z7819,Z3380,Z3380⟩,(R Z4776 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4789 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z785,(R (R (R Z5686 u45 45) u63 63) u100 100),Z785,Z785⟩,⟨Z1836,Z6977,Z1836,Z1836⟩,⟨Z3388,Z7829,Z3388,Z3388⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4956 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5817 u45 45) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2023 71),Z7193,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3656⟩,⟨⟨(R u65 Z418 65),(R Z5294 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u61 (R Z6539 u28 28) 61),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u107 107),(R Z7445 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4002 u100 100)⟩,⟨⟨Z596,(R (R Z5480 u63 63) u107 107),Z596,Z596⟩,⟨Z1598,Z6826,Z1598,Z1598⟩,⟨(R (R Z2876 u115 115) u120 120),(R Z7648 u28 28),(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩,(R (R Z4498 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4839 u100 100) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,(R (R Z5731 u45 45) u63 63),Z807,Z807⟩,⟨Z1919,Z7017,Z1919,Z1919⟩,Z3456⟩,⟨⟨Z293,(R (R Z5017 u53 53) u106 106),Z293,Z293⟩,⟨Z1105,(R (R Z5846 u63 63) u115 115),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z7244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3716⟩,⟨⟨Z477,(R (R Z5360 u100 100) u120 120),Z477,Z477⟩,⟨Z1384,Z6723,Z1384,Z1384⟩,⟨Z2488,Z7470,Z2488,Z2488⟩,Z4203⟩,⟨⟨Z653,(R Z5599 u107 107),Z653,Z653⟩,⟨(R Z1656 u94 94),Z6851,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7713,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R (R Z4575 u53 53) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4864 u53 53) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5765 u45 45) u106 106) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1956,Z7099,Z1956,Z1956⟩,Z3530⟩,⟨⟨(R u71 Z326 71),(R Z5204 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R u61 Z6031 61),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z7273,Z2242,Z2242⟩,Z3776⟩,⟨⟨Z525,(R (R Z5382 u45 45) u107 107),Z525,Z525⟩,⟨(R u84 Z1431 84),Z6760,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z7527 u28 28),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4275 u106 106)⟩,⟨⟨Z705,(R Z5634 u53 53),Z705,Z705⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,⟨(R Z3261 u125 125),(R Z7750 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R (R Z4647 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4897 u63 63) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5790 u45 45) u107 107) u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1987 7),Z7145,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3609⟩,⟨⟨(R u7 Z342 7),(R Z5259 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R u61 Z6271 61),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2339,(R Z7355 u28 28),Z2339,Z2339⟩,Z3861⟩,⟨⟨(R Z569 u28 28),(R (R Z5409 u115 115) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6798,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2767 u125 125),Z7598,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4447 u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z5662 u63 63) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z6926,Z1787,Z1787⟩,⟨Z3333,Z7787,Z3333,Z3333⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4794 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z795,(R (R (R Z5693 u100 100) u114 114) u115 115),Z795,Z795⟩,⟨Z1871,Z6987,Z1871,Z1871⟩,⟨Z3425,Z7845,Z3425,Z3425⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),(R (R (R Z5823 u45 45) u114 114) u115 115),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2041,Z7197,Z2041,Z2041⟩,Z3665⟩,⟨⟨(R u65 Z427 65),(R Z5323 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R u61 (R Z6555 u28 28) 61),Z1322,Z1322⟩,⟨(R Z2453 u107 107),(R Z7449 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4026 u114 114)⟩,⟨⟨(R Z621 u45 45),(R (R Z5502 u63 63) u115 115),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6834,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7667,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4510 u63 63) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4843 u100 100) u114 114),Z35,Z35⟩,⟨(R u1 Z814 1),(R (R Z5749 u53 53) u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z7031,Z1923,Z1923⟩,Z3471⟩,⟨⟨Z297,(R (R Z5028 u63 63) u107 107),Z297,Z297⟩,⟨Z1121,(R (R (R Z5856 u63 63) u114 114) u115 115),Z1121,Z1121⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7251 u28 28),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3752⟩,⟨⟨Z487,(R Z5365 u45 45),Z487,Z487⟩,⟨Z1391,Z6728,Z1391,Z1391⟩,⟨Z2498,Z7479,Z2498,Z2498⟩,(R Z4218 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5612 u106 106) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u124 Z3116 124),Z7727,(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R (R Z4587 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4872 u53 53) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R (R Z5773 u63 63) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1963,Z7120,Z1963,Z1963⟩,Z3545⟩,⟨⟨(R u71 Z330 71),(R Z5235 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R u61 Z6079 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2247,Z7287,Z2247,Z2247⟩,Z3783⟩,⟨⟨(R Z544 u107 107),(R (R Z5389 u63 63) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6775,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7542,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,(R Z4299 u53 53)⟩,⟨⟨(R u7 Z714 7),(R (R Z5642 u63 63) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z6902,Z1726,Z1726⟩,⟨(R u126 Z3294 126),(R Z7755 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4921,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5797 u107 107) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z7153,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3616⟩,⟨⟨(R u71 Z362 71),(R Z5270 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R u61 Z6319 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7377,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3881⟩,⟨⟨Z579,(R Z5431 u100 100),Z579,Z579⟩,⟨(R Z1578 u63 63),Z6806,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2806 126),Z7612,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4467 u63 63)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6936 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3352,Z7800,Z3352,Z3352⟩,(R Z4745 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R (R (R Z5702 u53 53) u100 100) u120 120),Z799,Z799⟩,⟨Z1900,(R Z6994 u28 28),Z1900,Z1900⟩,Z3433⟩,⟨⟨Z269,(R (R Z4993 u100 100) u107 107),Z269,Z269⟩,⟨Z1079,(R (R (R Z5831 u45 45) u63 63) u115 115),Z1079,Z1079⟩,⟨Z2050,Z7207,Z2050,Z2050⟩,Z3677⟩,⟨⟨Z436,(R Z5348 u53 53),Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),(R u61 Z6615 61),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2463,Z7455,Z2463,Z2463⟩,Z4055⟩,⟨⟨(R u93 Z631 93),(R (R Z5589 u100 100) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1638,(R Z6840 u28 28),Z1638,Z1638⟩,⟨(R u121 Z2961 121),(R Z7690 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4849 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5755 u106 106) u107 107) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z7049,Z1931,Z1931⟩,Z3500⟩,⟨⟨(R u7 Z315 7),(R (R Z5042 u114 114) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5865 u53 53) u63 63) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7256 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3757⟩,⟨⟨(R Z491 u106 106),(R Z5372 u63 63),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1422 84),Z6743,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2502 u110 110),Z7494,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z4239 u53 53)⟩,⟨⟨Z679,(R (R Z5619 u107 107) u114 114),Z679,Z679⟩,⟨(R u65 Z1694 65),Z6863,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z7741 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,(R (R Z4607 u53 53) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z4879 u45 45) u53 53),Z88,Z88⟩,⟨Z932,(R (R (R Z5778 u63 63) u106 106) u114 114),Z932,Z932⟩,⟨(R Z1972 u110 110),(R Z7129 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3563⟩,⟨⟨Z334,(R Z5247 u100 100),Z334,Z334⟩,⟨(R u71 Z1169 71),(R u61 Z6139 61),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z7300,Z2255,Z2255⟩,Z3826⟩,⟨⟨Z548,(R (R Z5394 u45 45) u120 120),Z548,Z548⟩,⟨(R u124 Z1439 124),Z6785,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2749,Z7549,Z2749,Z2749⟩,Z4318⟩,⟨⟨(R u7 Z722 7),(R (R Z5649 u53 53) u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6909,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩,(R (R Z4679 u53 53) u114 114)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4932 u115 115),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2010 71),Z7164,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3620⟩,⟨⟨(R u71 Z367 71),(R (R Z5274 u106 106) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R u61 (R Z6363 u28 28) 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2426 u63 63),(R Z7401 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R Z3939 u107 107)⟩,⟨⟨Z585,(R (R Z5446 u45 45) u100 100),Z585,Z585⟩,⟨(R u93 Z1582 93),Z6811,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2825,Z7623,Z2825,Z2825⟩,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z770,(R (R (R Z5672 u45 45) u100 100) u107 107),Z770,Z770⟩,⟨Z1820,Z6941,Z1820,Z1820⟩,⟨Z3372,Z7809,Z3372,Z3372⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4828 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z803,(R (R Z5716 u63 63) u106 106),Z803,Z803⟩,⟨Z1908,(R Z7000 u28 28),Z1908,Z1908⟩,Z3445⟩,⟨⟨Z289,(R (R Z4998 u53 53) u100 100),Z289,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5838 u114 114) u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7220,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3710⟩,⟨⟨Z456,(R (R Z5355 u45 45) u100 100),Z456,Z456⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 Z6699 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7463,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u93 Z641 93),(R (R Z5594 u53 53) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1652,(R Z6844 u28 28),Z1652,Z1652⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7698,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩,(R (R Z4559 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4859 u106 106) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7078,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3517⟩,⟨⟨(R u71 Z321 71),(R Z5196 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R u61 (R Z5991 u28 28) 61),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7267,Z2207,Z2207⟩,Z3762⟩,⟨⟨Z503,(R (R Z5377 u106 106) u115 115),Z503,Z503⟩,⟨(R u124 Z1427 124),(R Z6754 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u121 Z2550 121),Z7518,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4266 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5626 u45 45) u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6870,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3257,(R Z7745 u28 28),Z3257,Z3257⟩,(R (R Z4627 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4886 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5783 u53 53) u106 106) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z7133 u28 28),Z1977,Z1977⟩,Z3569⟩,⟨⟨(R u7 Z338 7),(R Z5251 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R u61 Z6179 61),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u124 Z2287 124),Z7336,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3830⟩,⟨⟨Z555,(R (R Z5404 u53 53) u114 114),Z555,Z555⟩,⟨(R u93 Z1487 93),Z6790,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2758,(R Z7589 u28 28),Z2758,Z2758⟩,(R Z4422 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5657 u100 100) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1770,Z6917,Z1770,Z1770⟩,⟨Z3323,Z7776,Z3323,Z3323⟩,(R (R Z4711 u53 53) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4947 u115 115),Z194,Z194⟩,⟨Z1023,(R (R (R Z5810 u63 63) u107 107) u115 115),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z7179,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R (R Z5281 u53 53) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u61 Z6471 61),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2437,Z7419,Z2437,Z2437⟩,Z3982⟩,⟨⟨Z591,(R (R Z5467 u106 106) u114 114),Z591,Z591⟩,⟨(R u93 Z1591 93),(R Z6819 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2866,Z7639,Z2866,Z2866⟩,(R Z4486 u100 100)⟩,⟨⟨Z778,(R (R Z5680 u45 45) u100 100),Z778,Z778⟩,⟨Z1827,Z6964,Z1827,Z1827⟩,⟨Z3382,Z7820,Z3382,Z3382⟩,Z4777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22535 ok22535)
