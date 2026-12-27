import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s21365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026904286380720152) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 8412724221582542372950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1098999269653250196) (lf 108863060230186) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473785)) (node (node (lf 614411) (lf 1026915281496997932) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 16443490398) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101304993) (lf 954862086109429812)) (node (node (lf 7822230218758660702340) (lf 9150422830154240180278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 9395634188) (lf 12685058221) (lf 12685058221)) (lf 8523800663) (lf 109960491941960)) (node (node (lf 156132798791692) (lf 1116994970625966138) (lf 156132798791692) (lf 156132798791692)) (node (lf 117661100425350) (lf 101165136478230) (lf 117661100425350) (lf 117661100425350)) (lf 3260711) (lf 136347898544139))) (node (node (node (lf 1204363) (lf 7896026213243641315372) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 9150612004428334268512) (lf 12550758563) (lf 12550758563)) (node (lf 9076798001593970114710) (lf 1507432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 810731505138958360)) (node (node (lf 647199) (lf 9150422829054728552500) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 91268592222216) (lf 105015777091735) (lf 105015777091735)) (lf 13134550210374361710628) (lf 1116991672963498036)) (node (node (lf 118208171532435) (lf 8043735279319965663286) (lf 118208171532435) (lf 118208171532435)) (node (lf 4765294659) (lf 5903633724897170210836) (lf 4765294659) (lf 4765294659)) (lf 136905708437688) (lf 1117009263874179083)) (node (node (lf 12819095707) (lf 8412697192288196706376) (lf 12819095707) (lf 12819095707)) (node (lf 981896882577490058) (lf 7305631313796454940698) (lf 981896882577490058) (lf 981896882577490058)) (lf 3506491) (lf 8264952076524132401176))) (node (node (node (lf 11074084997) (lf 8265042159511796252716) (lf 11074084997) (lf 11074084997)) (node (lf 95119165653132) (lf 1103475377126588436) (lf 95119165653132) (lf 95119165653132)) (lf 999920078253801626) (lf 83572212678680)) (node (node (lf 1187981) (lf 9150503893848021368884) (lf 1187981) (lf 1187981)) (node (lf 16711622839) (lf 6272559594774731063308) (lf 16711622839) (lf 16711622839)) (lf 1859787) (lf 1116992772206690358)) (node (node (lf 101715094462613) (lf 100064014680118) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 87970862596116) (lf 46734412161093) (lf 46734412161093)) (lf 3547567) (lf 1008926172627337306)) (node (node (lf 2617548835) (lf 8412679180088710447180) (lf 2617548835) (lf 2617548835)) (node (lf 1679505) (lf 882790196339834906) (lf 1679505) (lf 1679505)) (lf 3539285) (lf 837753100420202520))) (node (node (node (lf 1630343) (lf 9150539918246993887276) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 134701314867238) (lf 3691421747) (lf 3691421747)) (lf 123710025195735) (lf 1008900883591462956)) (node (node (lf 14161240211) (lf 9150566944242804670516) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 6272613637970259607564) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2023635) (lf 1116994971498381370)) (node (node (lf 102815008776339) (lf 8412670162993851039802) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840311429) (lf 107762072190996) (lf 125907840311429) (lf 125907840311429)) (lf 3293463) (lf 1117015860944044043)) (node (node (lf 11611185315) (lf 8265123246295321624660) (lf 11611185315) (lf 11611185315)) (node (lf 14698602707) (lf 90166933192740) (lf 14698602707) (lf 14698602707)) (lf 3514795) (lf 8043735262827291246616)))) (node (node (node (node (lf 548883) (lf 7527082324569524437036) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 1117010363385954390) (lf 11208532105) (lf 11208532105)) (node (lf 12618104422856248672326) (lf 12348882992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 1663115) (lf 6863008549512073887796) (lf 1663115) (lf 1663115)) (node (lf 103916265447573) (lf 828743704423596040) (lf 103916265447573) (lf 103916265447573)) (lf 6778806339) (lf 981883683873701940)) (node (node (lf 30238650343447) (lf 8043681236124437119030) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 101164465848332) (lf 12819325111) (lf 12819325111)) (lf 7986667575) (lf 112157031759883)) (node (node (lf 4228128799) (lf 918844283602698312) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 101165136936982) (lf 57729259986953) (lf 57729259986953)) (lf 3211569) (lf 7379472332187444281368))) (node (node (node (lf 1597587) (lf 9150404810258172526636) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1117018059967348836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1558297154224275482) (lf 108864805060676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 837753102903230488)) (node (node (lf 1302673) (lf 7896107282434980642868) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 999900281473581064) (lf 105015642742935) (lf 105015642742935)) (lf 1099004218327990436) (lf 837769595577647158)) (node (node (lf 7895918115861830975622) (lf 954863185017077814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13356277955) (lf 82473304375316) (lf 13356277955) (lf 13356277955)) (lf 1810621) (lf 981902375571374166)) (node (node (lf 14966841503) (lf 9150593976835685220424) (lf 14966841503) (lf 14966841503)) (node (lf 13758980237) (lf 6272640667264605274138) (lf 13758980237) (lf 13758980237)) (lf 3547567) (lf 810731504266543128))) (node (node (node (lf 13221601413) (lf 7822338316140471222316) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 16442884116) (lf 3288719403) (lf 3288719403)) (lf 14832853205) (lf 83571944439832)) (node (node (lf 1204243) (lf 8412670159695316156468) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 5682272791614206427148) (lf 1515701) (lf 1515701)) (lf 827469) (lf 900822189384204346)) (node (node (lf 88520954912905) (lf 7896107285733515526202) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853827) (lf 828752501322055700) (lf 117111478853827) (lf 117111478853827)) (lf 3227913) (lf 119856096395354)) (node (node (lf 6644097059) (lf 981896877409255500) (lf 6644097059) (lf 6644097059)) (node (lf 1843345) (lf 122056126218266) (lf 1843345) (lf 1843345)) (lf 3359067) (lf 8412616101106624823320))) (node (node (node (lf 9740205138888510980100) (lf 8412679162496524402732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550840499) (lf 16443064362) (lf 12550840499) (lf 12550840499)) (lf 123160269373654) (lf 94564845453323)) (node (node (lf 5704458261) (lf 1008905281033994292) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 828752500785184780) (lf 103916399583387) (lf 103916399583387)) (lf 1728691) (lf 963880280748900424)) (node (node (lf 837756402512576650) (lf 8412679170193105797178) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412634141899923931268) (lf 9932963860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3162395) (lf 125351171489803)) (node (node (lf 12148121765) (lf 8412724220483030745172) (lf 12148121765) (lf 12148121765)) (node (lf 14698569875) (lf 12349390886) (lf 14698569875) (lf 14698569875)) (lf 3342697) (lf 954846692342661144)))) (node (node (node (node (lf 1138821) (lf 8264952087519248678956) (lf 1138821) (lf 1138821)) (node (lf 11141415048) (lf 9150593986731289870426) (lf 11141415048) (lf 11141415048)) (node (lf 122609976533143) (lf 12752191550) (lf 122609976533143) (lf 122609976533143)) (lf 3408255)) (node (node (lf 112711552868493) (lf 8043600170231632674868) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 82472499068936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1859779) (lf 1026919680147488820)) (node (node (lf 84023517546408279848181766) (lf 900819989488533558) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819341497) (lf 107761535320076) (lf 12819341497) (lf 12819341497)) (lf 136356019486902) (lf 1117004867103031372)) (node (node (lf 4228112407) (lf 954873080621727816) (lf 4228112407) (lf 4228112407)) (node (lf 13490512009) (lf 8191246163922941165590) (lf 13490512009) (lf 13490512009)) (lf 3391797) (lf 774702705636900888))) (node (node (node (lf 872488965) (lf 8043618180232095678508) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 16442785800) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610379350171) (lf 999906876395864132) (lf 122610379350171) (lf 122610379350171)) (lf 954846693215076376)) (node (node (lf 1140957193) (lf 9150485879449511854132) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 111059801817096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13208400238713586335814) (lf 954863182198259723)) (node (node (lf 18143619768341) (lf 8412697182392592056374) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 693635709696950292) (lf 13624729795) (lf 13624729795)) (lf 1720444884563509310) (lf 117656804704342)) (node (node (lf 10625756950164884619280) (lf 1117002666804559944) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14832738445) (lf 7010528444612839030810) (lf 14832738445) (lf 14832738445)) (lf 3457353) (lf 9150404799263056248856))) (node (node (node (lf 1105927) (lf 8412634126500250615852) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 16442900502) (lf 4228243499) (lf 4228243499)) (lf 14832804045) (lf 837764092583575563)) (node (node (lf 10134659219) (lf 8043744285419708792884) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280857) (lf 6051225687487578062860) (lf 136901614280857) (lf 136901614280857)) (lf 974899) (lf 981886979388424203)) (node (node (lf 6789122479188201341064) (lf 9150485882748046737466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182403) (lf 765693303735009300) (lf 125908377182403) (lf 125908377182403)) (lf 3244301) (lf 119855828156506)) (node (node (lf 15235063971) (lf 1026932872072429644) (lf 15235063971) (lf 15235063971)) (node (lf 6107603027) (lf 108862389141536) (lf 6107603027) (lf 6107603027)) (lf 3490139) (lf 7822338305145354944536))) (node (node (node (lf 10268844169) (lf 8412697176895033917484) (lf 10268844169) (lf 10268844169)) (node (lf 12282388643) (lf 16442523696) (lf 12282388643) (lf 12282388643)) (lf 122610177982622) (lf 819754097288069172)) (node (node (lf 117108257235091) (lf 1116991671688282164) (lf 117108257235091) (lf 117108257235091)) (node (lf 855787295844155546) (lf 7305658327697637818380) (lf 855787295844155546) (lf 855787295844155546)) (lf 2007253) (lf 1026930675263766600)) (node (node (lf 8043618172539877081226) (lf 9150566947541339553850) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 47834058006599) (lf 84672461881366) (lf 47834058006599) (lf 47834058006599)) (lf 3490077) (lf 1117018061242564708)) (node (node (lf 15369281669) (lf 1026937270118940756) (lf 15369281669) (lf 15369281669)) (node (lf 1531270608053633044) (lf 8191246172719034187814) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391859) (lf 8265123213309972791320)))) (node (node (node (node (lf 1138823) (lf 6863008545114027376684) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1026940570264436826) (lf 1400875) (lf 1400875)) (node (lf 999917328870719638) (lf 13289062470) (lf 999917328870719638) (lf 999917328870719638)) (lf 117656804573195)) (node (node (lf 7527046280383705464964) (lf 7379535397975390371892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 693629116385280008) (lf 30239992635415) (lf 30239992635415)) (lf 6778806309) (lf 98962892029963)) (node (node (lf 100615985504407) (lf 8412634131997808754742) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466222612640) (lf 111060070252556) (lf 104466222612640) (lf 104466222612640)) (lf 25233924214) (lf 1026937272601968724)) (node (node (lf 10805829783) (lf 963880278265872456) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 10067181590) (lf 120410282221763) (lf 120410282221763)) (lf 3522871) (lf 7379508360984463310872))) (node (node (node (lf 2483134469) (lf 837764097147093036) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 16442818572) (lf 103915460059301) (lf 103915460059301)) (node (lf 122610245001371) (lf 13556842570) (lf 122610245001371) (lf 122610245001371)) (lf 1026904286984699928)) (node (node (lf 3288473609) (lf 8043699249423435006004) (lf 3288473609) (lf 3288473609)) (node (lf 12416639157) (lf 999873891047030792) (lf 12416639157) (lf 12416639157)) (lf 57731273498697) (lf 1026920779659116598)) (node (node (lf 1261025489527685140) (lf 9150593966940080570422) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235375299) (lf 6272613642368306118676) (lf 15235375299) (lf 15235375299)) (lf 3260675) (lf 1117010364661170262)) (node (node (lf 15100813465) (lf 8412670172889455689804) (lf 15100813465) (lf 15100813465)) (node (lf 6375989319) (lf 12349292570) (lf 6375989319) (lf 6375989319)) (lf 3375445) (lf 7896044216647034552344))) (node (node (node (lf 581639) (lf 7896161321232462676012) (lf 581639) (lf 581639)) (node (lf 1369121227842879504) (lf 16442982432) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 69825498701915) (lf 918828891043889196)) (node (node (lf 10403111059) (lf 963869284760207412) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 7305604284502109274124) (lf 16711622809) (lf 16711622809)) (lf 2007267) (lf 1026922978950807610)) (node (node (lf 828750302635278472) (lf 8412634134196832010298) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117111478853765) (lf 9932505108) (lf 117111478853765) (lf 117111478853765)) (lf 3293455) (lf 123154362843232)) (node (node (lf 15235113123) (lf 1117004866230616140) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 93469494558756) (lf 14430150867) (lf 14430150867)) (lf 3375457) (lf 8412634115505134338072))) (node (node (node (lf 1138699) (lf 9150593961442522431532) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 16443277380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 193520556818464) (lf 837768490630152203)) (node (node (lf 117110136283269) (lf 7527109351664846848054) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107381) (lf 7305676342096147333132) (lf 12685107381) (lf 12685107381)) (lf 8121147495) (lf 109960491745352)) (node (node (lf 2214764557) (lf 9150593969139103825978) (lf 2214764557) (lf 2214764557)) (node (lf 118210990497987) (lf 90170020102166) (lf 118210990497987) (lf 118210990497987)) (lf 3293473) (lf 136347495743499)) (node (node (lf 8412526040113556504708) (lf 1117009264277127252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1098999269653364932) (lf 11408900138) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3375481) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 286725) (lf 1116976278525493272) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 9150593984532266614870) (lf 12282290339) (lf 12282290339)) (node (lf 1761367) (lf 111062083518506) (lf 1761367) (lf 1761367)) (lf 3506553)) (node (node (lf 1155211) (lf 1116987273641771052) (lf 1155211) (lf 1155211)) (node (lf 169328347742228) (lf 2007144) (lf 169328347742228) (lf 169328347742228)) (lf 123709958095008) (lf 954862082686615563)) (node (node (lf 954862087049461892) (lf 7527172402059630149686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 76972793659404) (lf 1564735) (lf 1564735)) (lf 8523800631) (lf 1026932874287022156)) (node (node (lf 1302559) (lf 8265060189303468556360) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 10066722838) (lf 1646665) (lf 1646665)) (lf 3309863) (lf 136348771008632))) (node (node (node (lf 1335435) (lf 8043600165833586163756) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1026943868799320160) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1794139) (lf 107764890763326) (lf 1794139) (lf 1794139)) (lf 819738704125280280)) (node (node (lf 81605370723245044590002182) (lf 837768495193604148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 93467615510536) (lf 101717107859607) (lf 101717107859607)) (lf 125909316706469) (lf 98965107228724)) (node (node (lf 118209782145171) (lf 8265096208204882935862) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 6272568606372032331796) (lf 5033730115) (lf 5033730115)) (lf 16712106168) (lf 1117009265149542484)) (node (node (lf 14966579355) (lf 9150566955237920948296) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 87971265249306) (lf 1679437) (lf 1679437)) (lf 3522875) (lf 8412526029114077249560))) (node (node (node (lf 13221568645) (lf 8412616112101741101100) (lf 13221568645) (lf 13221568645)) (node (lf 103365704237196) (lf 134700106907668) (lf 103365704237196) (lf 103365704237196)) (lf 990912328639266970) (lf 1116976279532273688)) (node (node (lf 10805715081) (lf 918833288486420532) (lf 10805715081) (lf 10805715081)) (node (lf 12416639129) (lf 7010429357724455305228) (lf 12416639129) (lf 12416639129)) (lf 1859755) (lf 1116992771199516683)) (node (node (lf 88520954929289) (lf 1116992771602710582) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530505183301) (lf 720657311219318804) (lf 55530505183301) (lf 55530505183301)) (lf 3383707) (lf 1026940568519524363)) (node (node (lf 2885984291) (lf 8265123241897275113548) (lf 2885984291) (lf 2885984291)) (node (lf 1843401) (lf 7453376403172240179226) (lf 1843401) (lf 1843401)) (lf 3359063) (lf 9150422813661565763608))) (node (node (node (lf 1122313) (lf 954857687458938924) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 1103489671985922086) (lf 3959857203) (lf 3959857203)) (lf 123710025195679) (lf 1026915282100977708)) (node (node (lf 7748434236364146507923) (lf 981883683269722164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 7010483400919983849484) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2023603) (lf 102263642112058)) (node (node (lf 120407194820755) (lf 954865384040333370) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377182341) (lf 108861583835156) (lf 125908377182341) (lf 125908377182341)) (lf 3326231) (lf 123154363039840)) (node (node (lf 15369281699) (lf 8412697198885266473044) (lf 15369281699) (lf 15369281699)) (node (lf 14430134467) (lf 101166076461092) (lf 14430134467) (lf 14430134467)) (lf 3539297) (lf 8412670144302153367576)))) (node (node (node (node (lf 548899) (lf 7822230229749414133804) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 117656200724566) (lf 12416508041) (lf 12416508041)) (node (lf 12618104422856248672278) (lf 13288128560) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3416479)) (node (node (lf 1155085) (lf 7379517383576880857140) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 81372987424776) (lf 101716973625493) (lf 101716973625493)) (lf 1876195) (lf 981883680853491723)) (node (node (lf 47832447000599) (lf 8265042165009354391606) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 7231979437793722482700) (lf 12819325087) (lf 12819325087)) (lf 16712130775) (lf 112159515000908)) (node (node (lf 6375612447) (lf 8265096218100487585864) (lf 6375612447) (lf 6375612447)) (node (lf 57729259970569) (lf 7305766419586253045782) (lf 57729259970569) (lf 57729259970569)) (lf 3244337) (lf 7527046284777389129752))) (node (node (node (lf 1597603) (lf 819749698637578284) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 125352782119012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224209946) (lf 909834883848290372) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 900803497418096664)) (node (node (lf 1302667) (lf 8043681235024925491252) (lf 1302667) (lf 1302667)) (node (lf 135802505322663) (lf 104462731952136) (lf 135802505322663) (lf 135802505322663)) (lf 134155788124324) (lf 900819990092513334)) (node (node (lf 7896026202252887867526) (lf 8412679167994082541622) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13624713411) (lf 675621314945531924) (lf 13624713411) (lf 13624713411)) (lf 16376365244) (lf 981902375839809622)) (node (node (lf 8191210140627843104918) (lf 1008916276150272072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121509793849541) (lf 7305658335394219212826) (lf 121509793849541) (lf 121509793849541)) (lf 3162439) (lf 6863008534118911098904))) (node (node (node (lf 11074183301) (lf 7896125292435443646508) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 134700107366420) (lf 3288719399) (lf 3288719399)) (lf 14832853197) (lf 810742494416699403)) (node (node (lf 1543675923) (lf 954862083894837300) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 7305586270103599759372) (lf 12416622745) (lf 12416622745)) (lf 827437) (lf 918836583665713163)) (node (node (lf 101715631349909) (lf 8043681238323460374586) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907571876035) (lf 90169885884436) (lf 125907571876035) (lf 125907571876035)) (lf 3293449) (lf 1117012563415990362)) (node (node (lf 11208532131) (lf 8412724216084984234060) (lf 11208532131) (lf 11208532131)) (node (lf 123158994157712) (lf 93469226123296) (lf 123158994157712) (lf 123158994157712)) (lf 3391835) (lf 900803495203504152))) (node (node (node (lf 9740205143287027277830) (lf 9150548925446248644652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148170915) (lf 134703328297008) (lf 12148170915) (lf 12148170915)) (lf 1008928926708973726) (lf 1116987273641295883)) (node (node (lf 46732801155093) (lf 1026919677932896308) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 90169349013516) (lf 105015911211163) (lf 105015911211163)) (lf 1108019663920054450) (lf 981894679258415176)) (node (node (lf 981871590588432522) (lf 9150548933142830039098) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 6272586621870053474326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3375389) (lf 125353654534244)) (node (node (lf 11611185285) (lf 1008922871609426004) (lf 11611185285) (lf 11611185285)) (node (lf 1744981) (lf 104464745218086) (lf 1744981) (lf 1744981)) (lf 3285391) (lf 8043744270026546003992)))) (node (node (node (node (lf 1204357) (lf 8412526040109193527340) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 1008926171754922074) (lf 101166211170440) (lf 101166211170440)) (node (lf 135804653068439) (lf 999903583229689918) (lf 135804653068439) (lf 135804653068439)) (lf 3441023)) (node (node (lf 112711552835717) (lf 8412535051706494795828) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 675614717875765256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1859747) (lf 1026919677798285323)) (node (node (lf 87421443301523) (lf 7822338321638029361206) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819308705) (lf 7453376395475658784780) (lf 12819308705) (lf 12819308705)) (lf 2039929) (lf 963886877550231636)) (node (node (lf 6375596055) (lf 8043744296414825070664) (lf 6375596055) (lf 6375596055)) (node (lf 13490495625) (lf 891795196571336726) (lf 13490495625) (lf 13490495625)) (lf 3424565) (lf 9150359763266782461976))) (node (node (node (lf 1409359877) (lf 8264979109117012951084) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 1103473177566429196) (lf 3288703013) (lf 3288703013)) (node (lf 121510733373595) (lf 111063962566726) (lf 121510733373595) (lf 121510733373595)) (lf 963853892201398296)) (node (node (lf 2214731789) (lf 900818889976905780) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 909801898499457032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13208400238713586335782) (lf 963870384875814966)) (node (node (lf 13745439023113) (lf 9150566945342316298294) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 7305604288900155785236) (lf 14161600707) (lf 14161600707)) (lf 1720444884563509310) (lf 117654589980683)) (node (node (lf 10805829785) (lf 109959619330120) (lf 10805829785) (lf 10805829785)) (node (lf 990904631520952460) (lf 7305676349792728727578) (lf 990904631520952460) (lf 990904631520952460)) (lf 3391821) (lf 7379535382582227583000))) (node (node (node (lf 73735) (lf 918828888829296684) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 134700241584150) (lf 4228243495) (lf 4228243495)) (lf 1008927827197329612) (lf 837764098019508268)) (node (node (lf 10403094675) (lf 8265105214304626065460) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 6125012663782550487052) (lf 1515673) (lf 1515673)) (lf 679987) (lf 1008908580172857402)) (node (node (lf 720660063086346376) (lf 900822188511789114) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747322053) (lf 7010528441314304147476) (lf 117111747322053) (lf 117111747322053)) (lf 3162383) (lf 119856096591962)) (node (node (lf 11476983971) (lf 9150611993433217990732) (lf 11476983971) (lf 11476983971)) (node (lf 6107619411) (lf 111061412429856) (lf 6107619411) (lf 6107619411)) (lf 3539291) (lf 7896125281440327368728))) (node (node (node (lf 13490069641) (lf 9150566939844758159404) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 2007224) (lf 12282388627) (lf 12282388627)) (lf 1843297) (lf 819754091852234763)) (node (node (lf 117110136283283) (lf 98964503052340) (lf 117110136283283) (lf 117110136283283)) (node (lf 846779546229620890) (lf 7453232280287582666764) (lf 846779546229620890) (lf 846779546229620890)) (lf 2007221) (lf 1026930675532202056)) (node (node (lf 2214813717) (lf 981886981804605498) (lf 2214813717) (lf 2214813717)) (node (lf 56630687899719) (lf 828750302432985110) (lf 56630687899719) (lf 56630687899719)) (lf 3522845) (lf 125352782102539)) (node (node (lf 125906229502117) (lf 9150611997831264501844) (lf 125906229502117) (lf 125906229502117)) (node (lf 186922681532436) (lf 122056931524646) (lf 186922681532436) (lf 186922681532436)) (lf 3424627) (lf 8412697165899917639704)))) (node (node (node (node (lf 1204359) (lf 7379517379178834346028) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 1117012562409209946) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1108007568553951382) (lf 999907981276201030) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136348502523915)) (node (node (lf 918828891648401546) (lf 8043618184630142189620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307581975) (lf 828750301493461000) (lf 34638307581975) (lf 34638307581975)) (lf 7047258149) (lf 98965375467572)) (node (node (lf 118208171548823) (lf 918834386387435574) (lf 118208171548823) (lf 118208171548823)) (node (lf 12752224416) (lf 909804097522712588) (lf 12752224416) (lf 12752224416)) (lf 25233924200) (lf 116557293076564)) (node (node (lf 12819112095) (lf 9150548940839411433544) (lf 12819112095) (lf 12819112095)) (node (lf 13758980291) (lf 6125039693076896153626) (lf 13758980291) (lf 13758980291)) (lf 3359035) (lf 7527082313574408159256))) (node (node (node (lf 2483200005) (lf 7527172396562072010796) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 134699570495500) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410684874907) (lf 14899019870) (lf 120410684874907) (lf 120410684874907)) (lf 1026904287253135384)) (node (node (lf 3288604689) (lf 8265060178308352278580) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 5534689831825006821388) (lf 12416639157) (lf 12416639157)) (lf 66527500755017) (lf 1026920777309929483)) (node (node (lf 1261025489527668744) (lf 9150611981338590085174) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8338874188302428700867) (lf 828750302298767380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3293443) (lf 117656804900950)) (node (node (lf 15100813457) (lf 9150539935839179931724) (lf 15100813457) (lf 15100813457)) (node (lf 15101173961) (lf 999900282681540634) (lf 15101173961) (lf 15101173961)) (lf 3391829) (lf 8043618169236979400728))) (node (node (node (lf 1122439) (lf 8043735273822407524396) (lf 1122439) (lf 1122439)) (node (lf 1369121227842879504) (lf 1103492970386636836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 69825498701911) (lf 918828891312324652)) (node (node (lf 12013723795) (lf 8265123228703135580212) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 84671790792716) (lf 1531963) (lf 1531963)) (lf 2007251) (lf 102261426962443)) (node (node (lf 1269787) (lf 9150503897146556252218) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 12349243412) (lf 125907571875973) (lf 125907571875973)) (lf 3162391) (lf 123152148201483)) (node (node (lf 1351717) (lf 8043744303011894837332) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 765702103586127908) (lf 14698586323) (lf 14698586323)) (lf 3408225) (lf 918817893713018904))) (node (node (node (lf 106507) (lf 1008900882987483180) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 1103503967650562116) (lf 1482805) (lf 1482805)) (lf 23623114784) (lf 837768496066019380)) (node (node (lf 810731505810817156) (lf 7822257256844736544822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107373) (lf 93467883945996) (lf 12685107373) (lf 12685107373)) (lf 8121147479) (lf 1117002667811340360)) (node (node (lf 156132798840852) (lf 9150611983537613340730) (lf 156132798840852) (lf 156132798840852)) (node (lf 963880284776317062) (lf 91269531746326) (lf 963880284776317062) (lf 963880284776317062)) (lf 3195173) (lf 136348770959462)) (node (node (lf 1368103) (lf 8412697199984778100822) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364884) (lf 93465468076074) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3408249) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 548869) (lf 1116976278928293912) (lf 548869) (lf 548869)) (node (lf 100066766635142) (lf 9150611998930776129622) (lf 100066766635142) (lf 100066766635142)) (node (lf 47834326425623) (lf 1507376) (lf 47834326425623) (lf 47834326425623)) (lf 3539321)) (node (node (lf 1269899) (lf 94566456541228) (lf 1269899) (lf 1269899)) (node (lf 99517816152213) (lf 134705073422430) (lf 99517816152213) (lf 99517816152213)) (lf 1859683) (lf 954862086377865268)) (node (node (lf 954862087250813060) (lf 7822320307239519846454) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216705591) (lf 12349177868) (lf 69823216705591) (lf 69823216705591)) (lf 7986798679) (lf 1026932874555457612)) (node (node (lf 2214846491) (lf 8412634141893413404744) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 891813891356016662) (lf 57729259987013) (lf 57729259987013)) (lf 3195179) (lf 6641602569237720039448))) (node (node (node (lf 1597579) (lf 8264961094718503436332) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1117015860944093280) (lf 1417261) (lf 1417261)) (node (lf 52232909840411) (lf 108864402407486) (lf 52232909840411) (lf 52232909840411)) (lf 819738704393715736)) (node (node (lf 1187979) (lf 7527172400960118521908) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 9127198728) (lf 105015642841255) (lf 105015642841255)) (lf 134155788370116) (lf 98964502642699)) (node (node (lf 118209782210711) (lf 8412670160794827784246) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033746499) (lf 828744804740546580) (lf 5033746499) (lf 5033746499)) (lf 2007261) (lf 116557293273172)) (node (node (lf 12819095703) (lf 981894678385999944) (lf 12819095703) (lf 12819095703)) (node (lf 1495237412451287052) (lf 6272631660065350516762) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162431) (lf 810731502655930392))) (node (node (node (lf 10000375941) (lf 9150485875051465343020) (lf 10000375941) (lf 10000375941)) (node (lf 846771849111306380) (lf 1103489670777962516) (lf 846771849111306380) (lf 846771849111306380)) (lf 999919527894007962) (lf 1116976278524854283)) (node (node (lf 1187977) (lf 8043735278220454035508) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 7305577262904345001996) (lf 16711622839) (lf 16711622839)) (lf 1663147) (lf 1116992772475125814)) (node (node (lf 101715631349911) (lf 7527172404258653405242) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042054213) (lf 6272631656766815633428) (lf 55531042054213) (lf 55531042054213)) (lf 3178761) (lf 1026940571136852058)) (node (node (lf 2886000675) (lf 8412697194487219961932) (lf 2886000675) (lf 2886000675)) (node (lf 15101141137) (lf 108861986488346) (lf 15101141137) (lf 15101141137)) (lf 3424599) (lf 837753102030815256))) (node (node (node (lf 9739988966106397196292) (lf 8043744281021662281772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 16443031590) (lf 3959873587) (lf 3959873587)) (lf 123710025162911) (lf 1026915282369413164)) (node (node (lf 1220629) (lf 8412724202890844700724) (lf 1220629) (lf 1220629)) (node (lf 1414162721943142426) (lf 7305631306099873546252) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859795) (lf 102263037575179)) (node (node (lf 120409073901723) (lf 8043744288718243676218) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412670172896167502018) (lf 111060607123476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3408153) (lf 123154631475296)) (node (node (lf 125905692565667) (lf 9150566961834990714964) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 108862657576996) (lf 14430134419) (lf 14430134419)) (lf 3391845) (lf 954846690732048408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896017206044386557996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1117010363788755030) (lf 12416491657) (lf 12416491657)) (node (lf 118211661586583) (lf 13556596784) (lf 118211661586583) (lf 118211661586583)) (lf 3359103)) (node (node (lf 5167751181) (lf 7527091336166825705524) (lf 5167751181) (lf 5167751181)) (node (lf 103915996881045) (lf 666607518621007880) (lf 103915996881045) (lf 103915996881045)) (lf 15369789635) (lf 981883684142137396)) (node (node (lf 84022336846697872777953286) (lf 8412616117599299239990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292319) (lf 104463000387596) (lf 12819292319) (lf 12819292319)) (lf 16712130743) (lf 1117004866834595916)) (node (node (lf 2080595991) (lf 8412670170690432434248) (lf 2080595991) (lf 2080595991)) (node (lf 1477237857281671176) (lf 7305793441184017317910) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3309873) (lf 7822194189957278826520))) (node (node (node (lf 7158066364012550996100) (lf 7379535393577343860780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 1117018060370149476) (lf 3020251173) (lf 3020251173)) (node (lf 1558295504352788506) (lf 122058944790596) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 900803497686532120)) (node (node (lf 1302663) (lf 8265042163909842763828) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 107761266884616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731273252903) (lf 918834388602028086)) (node (node (lf 7896026205551422750854) (lf 9150548930943806783542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161584323) (lf 6125012668180596998164) (lf 14161584323) (lf 14161584323)) (lf 210015244697694) (lf 1008923973335646294)) (node (node (lf 1318945) (lf 9150611991234194735176) (lf 1318945) (lf 1318945)) (node (lf 14832738501) (lf 765696602269892634) (lf 14832738501) (lf 14832738501)) (lf 3227975) (lf 7822239225953552613400))) (node (node (node (lf 13221666949) (lf 8043699245025388494892) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 134700241125398) (lf 4228259887) (lf 4228259887)) (lf 15101305045) (lf 810742500255236140)) (node (node (lf 1812111379) (lf 9150539922645040398388) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 82472767504396) (lf 12416622745) (lf 12416622745)) (lf 630829) (lf 954865381221548043)) (node (node (lf 101715094446217) (lf 8265042167208377647162) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 6272640663966070390804) (lf 117111747289283) (lf 117111747289283)) (lf 3326217) (lf 1117012562409111563)) (node (node (lf 11476967587) (lf 9150593979034708475980) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 10737811488) (lf 1728595) (lf 1728595)) (lf 3440987) (lf 9150485864056349065240))) (node (node (node (lf 10268778629) (lf 963864886713696300) (lf 10268778629) (lf 10268778629)) (node (lf 12148170899) (lf 2007088) (lf 12148170899) (lf 12148170899)) (lf 123160269373598) (lf 1116987274916986924)) (node (node (lf 5704687637) (lf 9150611980239078457396) (lf 5704687637) (lf 5704687637)) (node (lf 855787295844221098) (lf 738667311682322444) (lf 855787295844221098) (lf 855787295844221098)) (lf 2040053) (lf 1008916276754251848)) (node (node (lf 981886983952621706) (lf 8265123232001670463546) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8412670172895966150788) (lf 828747003898052630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3391773) (lf 1117018060974129252)) (node (node (lf 15369347237) (lf 9150593983432754987092) (lf 15369347237) (lf 15369347237)) (node (lf 186922681647172) (lf 107763280150566) (lf 186922681647172) (lf 186922681647172)) (lf 3482023) (lf 8265105198911463276568)))) (node (node (node (node (lf 1335429) (lf 9150395803058917769260) (lf 1335429) (lf 1335429)) (node (lf 12349390984) (lf 1026940568653824090) (lf 12349390984) (lf 12349390984)) (node (lf 135804116066455) (lf 13154844740) (lf 135804116066455) (lf 135804116066455)) (lf 3506559)) (node (node (lf 774698310208405636) (lf 9150404814656219037748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424645268) (lf 7305604282303086018568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1876069) (lf 1026919680415924276)) (node (node (lf 100615582834835) (lf 8043699250522946633782) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685090977) (lf 108861046964236) (lf 12685090977) (lf 12685090977)) (lf 206716307161192) (lf 1008922873824018516)) (node (node (lf 6375858207) (lf 8265105225299742343240) (lf 6375858207) (lf 6375858207)) (node (lf 110514207752328) (lf 111060741341206) (lf 110514207752328) (lf 110514207752328)) (lf 3506485) (lf 774702707247513624))) (node (node (node (lf 2483101701) (lf 8412553061706957799468) (lf 2483101701) (lf 2483101701)) (node (lf 3288702989) (lf 1103475376589717516) (lf 3288702989) (lf 3288702989)) (node (lf 122610245066955) (lf 122059079008326) (lf 122610245066955) (lf 122610245066955)) (lf 981868290979348504)) (node (node (lf 3288473613) (lf 7822338320538517733428) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 122054918258696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 108203214755541699262988326) (lf 981884783653765174)) (node (node (lf 18143619768329) (lf 981884782781349942) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235342531) (lf 84672327663636) (lf 15235342531) (lf 15235342531)) (lf 3187075) (lf 1117010364392734806)) (node (node (lf 15100813471) (lf 1117002667207360584) (lf 15100813471) (lf 15100813471)) (node (lf 5302214727) (lf 93468823470106) (lf 5302214727) (lf 5302214727)) (lf 3440973) (lf 7527109335172172431384))) (node (node (node (lf 188423) (lf 9150503889449974857772) (lf 188423) (lf 188423)) (node (lf 1369121227842879504) (lf 16442933274) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1826911) (lf 900814492534374444)) (node (node (lf 12013707411) (lf 8412679166894570913844) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 6272586616372495335436) (lf 2039993) (lf 2039993)) (lf 1666396739890462770) (lf 1008908580441292858)) (node (node (lf 828750302635278484) (lf 7822338323837052616762) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125907840344261) (lf 93468420816916) (lf 125907840344261) (lf 125907840344261)) (lf 3244303) (lf 1026943869403299936)) (node (node (lf 15235080355) (lf 1026932873683042380) (lf 15235080355) (lf 15235080355)) (node (lf 5839151171) (lf 10738270240) (lf 5839151171) (lf 5839151171)) (lf 3318163) (lf 8043699234030272217112))) (node (node (node (lf 13490135177) (lf 981879285223211052) (lf 13490135177) (lf 13490135177)) (node (lf 12550824099) (lf 16443228222) (lf 12550824099) (lf 12550824099)) (lf 23623114846) (lf 819754097556504628)) (node (node (lf 117108257235077) (lf 1116991672091082804) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 765688905688498188) (lf 855786745484361882) (lf 855786745484361882)) (lf 2023543) (lf 109960223309896)) (node (node (lf 2214813709) (lf 8412724206189379584058) (lf 2214813709) (lf 2214813709)) (node (lf 98530627489893313900199942) (lf 87970996813846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3244321) (lf 125353654730852)) (node (node (lf 125905692565637) (lf 1026937271729553492) (lf 125905692565637) (lf 125905692565637)) (node (lf 117112149942421) (lf 11140923430) (lf 117112149942421) (lf 117112149942421)) (lf 3506547) (lf 9150566928849641881624)))) (node (node (node (node (lf 1335431) (lf 7527091331768779194412) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 119855223980122) (lf 11611234467) (lf 11611234467)) (node (lf 1108003719927611542) (lf 13557497930) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 774702708119928856)) (node (node (lf 918828891447050372) (lf 8264979113515059462196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 87970057289736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731139018789) (lf 1116991672695062580)) (node (node (lf 118209782161559) (lf 9150503894947532996662) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752191648) (lf 9396092940) (lf 12752191648) (lf 12752191648)) (lf 16712122612) (lf 116555078336523)) (node (node (lf 14966595743) (lf 963880279876485192) (lf 14966595743) (lf 14966595743)) (node (lf 14698520779) (lf 6272613645666841002010) (lf 14698520779) (lf 14698520779)) (lf 3391803) (lf 7896017195049270280216))) (node (node (node (lf 9463472261) (lf 7822320301741961707564) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 1103464382010146836) (lf 103915460010125) (lf 103915460010125)) (lf 999920078253867210) (lf 83571944243224)) (node (node (lf 9731940489) (lf 8412634130898297126964) (lf 9731940489) (lf 9731940489)) (node (lf 1515703) (lf 5682263784414951669772) (lf 1515703) (lf 1515703)) (lf 66527500738633) (lf 1026920779927552054)) (node (node (lf 88520954929301) (lf 1026920779055136822) (lf 88520954929301) (lf 88520954929301)) (node (lf 1613893) (lf 7010483405318030360596) (lf 1613893) (lf 1613893)) (lf 3318163) (lf 117657073336406)) (node (node (lf 1008894837821472912) (lf 954875279644983372) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679561) (lf 104463939911706) (lf 1679561) (lf 1679561)) (lf 3424597) (lf 8264979098121896673304))) (node (node (node (lf 1237127) (lf 8265096202707324796972) (lf 1237127) (lf 1237127)) (node (lf 167129056133136) (lf 16443015204) (lf 167129056133136) (lf 167129056133136)) (lf 69825364451415) (lf 954857688331354156)) (node (node (lf 14161207443) (lf 8412697181293080428596) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 693631315408535564) (lf 34638576050203) (lf 34638576050203)) (lf 2007219) (lf 1116994971229945914)) (node (node (lf 6107389979) (lf 8043735281518988918842) (lf 6107389979) (lf 6107389979)) (node (lf 125908377247941) (lf 101165002719252) (lf 125908377247941) (lf 125908377247941)) (lf 3227927) (lf 123154631278688)) (node (node (lf 55528894341157) (lf 8265105231896812109908) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 101166076002340) (lf 14295916739) (lf 14295916739)) (lf 3440993) (lf 9150503878454858579992))) (node (node (node (lf 221195) (lf 1026915279886385196) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 16443293766) (lf 169328347856932) (lf 169328347856932)) (lf 15101321437) (lf 900818890580885556)) (node (node (lf 954846693886673028) (lf 8264979114614571089974) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548469) (lf 765688909446594572) (lf 1548469) (lf 1548469)) (lf 8121147447) (lf 1117002666804314123)) (node (node (lf 156132798840844) (lf 1026922978078392378) (lf 156132798840844) (lf 156132798840844)) (node (lf 109964519030918) (lf 828755799991205910) (lf 109964519030918) (lf 109964519030918)) (lf 3162407) (lf 8456552459)) (node (node (lf 10846928735012479320070) (lf 9150566962934502342742) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1098995421161226388) (lf 12349423658) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3424633) (lf 1008889887871205400))))) (node (node (node (node (node (lf 286739) (lf 7379508371979579588652) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 1026938371241181270) (lf 12416508069) (lf 12416508069)) (node (lf 52232641372183) (lf 122058139484208) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 1400971) (lf 1116987274044571692) (lf 1400971) (lf 1400971)) (node (lf 103916265447589) (lf 76974940848136) (lf 103916265447589) (lf 103916265447589)) (lf 6913040483) (lf 963869285364187188)) (node (node (lf 1237015) (lf 7896107283534492270646) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 999900281742016524) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 7986798647) (lf 112159246565452)) (node (node (lf 2214846487) (lf 9150503904843137646664) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 12349259798) (lf 40136939708425) (lf 40136939708425)) (lf 3178801) (lf 6862963498122637312024))) (node (node (node (lf 1335443) (lf 8412535047308448284716) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1117015861346893920) (lf 26941055131685) (lf 26941055131685)) (node (lf 1558297154224275530) (lf 12751536190) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 837753102634795032)) (node (node (lf 1187975) (lf 7822320306140008218676) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 12349145096) (lf 105015642841239) (lf 105015642841239)) (lf 134155788370084) (lf 837769590141796363)) (node (node (lf 6715326495144419672198) (lf 9150539923744552026166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6644392003) (lf 7010438369321756573716) (lf 6644392003) (lf 6644392003)) (lf 2007229) (lf 116556688949259)) (node (node (lf 14966579351) (lf 8412724213885960978504) (lf 14966579351) (lf 14966579351)) (node (lf 13758980293) (lf 7305649328194964455450) (lf 13758980293) (lf 13758980293)) (lf 3350935) (lf 9150395792063801491480))) (node (node (node (lf 11074117765) (lf 900814491930394668) (lf 11074117765) (lf 11074117765)) (node (lf 103365704188044) (lf 1103492969312894996) (lf 103365704188044) (lf 103365704188044)) (lf 15101305051) (lf 1116976279800709144)) (node (node (lf 1319057) (lf 8265096207105371308084) (lf 1319057) (lf 1319057)) (node (lf 136901614297241) (lf 81373255860236) (lf 136901614297241) (lf 136901614297241)) (lf 15168258218) (lf 100064618856502)) (node (node (lf 101715094462601) (lf 7822320309438543102010) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 738671705970737172) (lf 55531042086981) (lf 55531042086981)) (lf 3211529) (lf 119853613269003)) (node (node (lf 3422871587) (lf 9150566957436944203852) (lf 3422871587) (lf 3422871587)) (node (lf 1646737) (lf 111061009776666) (lf 1646737) (lf 1646737)) (lf 3490135) (lf 7822320290746845429784))) (node (node (node (lf 79791760533807327459983364) (lf 8265105209906579554348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282405043) (lf 134701315325990) (lf 12282405043) (lf 12282405043)) (lf 122610245099679) (lf 94567060521004)) (node (node (lf 3556974613) (lf 9150593965840568942644) (lf 3556974613) (lf 3556974613)) (node (lf 105016045559963) (lf 87970325725196) (lf 105016045559963) (lf 105016045559963)) (lf 1859763) (lf 954873081494143048)) (node (node (lf 120409073868947) (lf 8265105217603160948794) (lf 120409073868947) (lf 120409073868947)) (node (lf 7822338331541218279556) (lf 122055723565076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3522841) (lf 125353386098788)) (node (node (lf 125906229436579) (lf 981901275455766612) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698569923) (lf 111061680865316) (lf 14698569923) (lf 14698569923)) (lf 3457383) (lf 9150539907251877609496)))) (node (node (node (node (lf 1106053) (lf 8043591158634331406380) (lf 1106053) (lf 1106053)) (node (lf 12349391012) (lf 8412724223781565628506) (lf 12349391012) (lf 12349391012)) (node (lf 135804653068487) (lf 852016) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 7822239241346715402292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 828744803935240200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15369789603) (lf 1008905281637974068)) (node (node (lf 84023517438318590189256710) (lf 9150485880549023481910) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015844192414) (lf 7305793435686459179020) (lf 105015844192414) (lf 105015844192414)) (lf 16577650871) (lf 1117004865827602443)) (node (node (lf 4228112411) (lf 9150539933640156676168) (lf 4228112411) (lf 4228112411)) (node (lf 13490512069) (lf 108861718052886) (lf 13490512069) (lf 13490512069)) (lf 3375413) (lf 8412490000317058220056))) (node (node (node (lf 1089541) (lf 7527109346167288709164) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 136347898544230) (lf 3020251149) (lf 3020251149)) (node (lf 122610379350219) (lf 13154189380) (lf 122610379350219) (lf 122610379350219)) (lf 954846692946640920)) (node (node (lf 86871083401350) (lf 8412616116499787612212) (lf 86871083401350) (lf 86871083401350)) (node (lf 9076653869361651925158) (lf 108860778528776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 65427854647335) (lf 954863185621057590)) (node (node (lf 1253401) (lf 963870384271835190) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 6272586620770541846548) (lf 15235326147) (lf 15235326147)) (lf 210015244697662) (lf 1008923973604081750)) (node (node (lf 6509830169) (lf 1026930674659786824) (lf 6509830169) (lf 6509830169)) (node (lf 13758931085) (lf 828755800259641370) (lf 13758931085) (lf 13758931085)) (lf 3293511) (lf 8412535036313332006936))) (node (node (node (lf 13221798021) (lf 8265060173910305767468) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1103490770423824406) (lf 3154468903) (lf 3154468903)) (lf 15101305037) (lf 819749699509993516)) (node (node (lf 1812127763) (lf 954862085505450036) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 5903651734897633214476) (lf 16711622837) (lf 16711622837)) (lf 974931) (lf 963872583899070522)) (node (node (lf 101715631349897) (lf 8412616119798322495546) (lf 101715631349897) (lf 101715631349897)) (node (lf 125907840311491) (lf 91269397528596) (lf 125907840311491) (lf 125907840311491)) (lf 3195149) (lf 1117012563684425818)) (node (node (lf 12013838499) (lf 1008918475173527628) (lf 12013838499) (lf 12013838499)) (node (lf 5839167571) (lf 12349341728) (lf 5839167571) (lf 5839167571)) (lf 3473755) (lf 900803496814116888))) (node (node (node (lf 13490004101) (lf 8265123224305089069100) (lf 13490004101) (lf 13490004101)) (node (lf 12550856883) (lf 134705073340464) (lf 12550856883) (lf 12550856883)) (lf 123160269340830) (lf 94566456066059)) (node (node (lf 99516071190675) (lf 1026919679543509044) (lf 99516071190675) (lf 99516071190675)) (node (lf 855787295844221082) (lf 6272640659568023879692) (lf 855787295844221082) (lf 855787295844221082)) (lf 2007269) (lf 1008916277022687304)) (node (node (lf 981886983751221386) (lf 8412697184591615311930) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8412670172896167501956) (lf 7305604289999667413014) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3440925) (lf 1117018059967332363)) (node (node (lf 15369412773) (lf 1008922873220038740) (lf 15369412773) (lf 15369412773)) (node (lf 186922681647124) (lf 108862791794726) (lf 186922681647124) (lf 186922681647124)) (lf 3359091) (lf 963853891597418520)))) (node (node (node (node (lf 1597573) (lf 810742499382820908) (lf 1597573) (lf 1597573)) (node (lf 12349374600) (lf 9150612001129799385178) (lf 12349374600) (lf 12349374600)) (node (lf 1108007568553951430) (lf 999906881764573252) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3539327)) (node (node (lf 918813498284261508) (lf 819754096684089396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 84671522357256) (lf 1499191) (lf 1499191)) (lf 6778806341) (lf 98965107032116)) (node (node (lf 118207768879251) (lf 8265060179407863906358) (lf 118207768879251) (lf 118207768879251)) (node (lf 12752224440) (lf 891789699013197836) (lf 12752224440) (lf 12752224440)) (lf 206716307161192) (lf 1026937269984591883)) (node (node (lf 10805829787) (lf 8412679177889687191624) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 122055857782806) (lf 1663051) (lf 1663051)) (lf 3522869) (lf 6715425574329711493144))) (node (node (node (lf 4630585349) (lf 9150422824656682041388) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 1103490769752735756) (lf 3020201997) (lf 3020201997)) (node (lf 122610245066907) (lf 13288407110) (lf 122610245066907) (lf 122610245066907)) (lf 1008889888475185176)) (node (node (lf 2214731785) (lf 7896125296833490157620) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 9127657480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500755045) (lf 1008906381149601846)) (node (node (lf 18143619751945) (lf 8412724203990356328502) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161633475) (lf 6125039689778361270292) (lf 14161633475) (lf 14161633475)) (lf 3195139) (lf 1117010363385823243)) (node (node (lf 10805780625) (lf 8265096220299510841420) (lf 10805780625) (lf 10805780625)) (node (lf 6375989323) (lf 10335158298) (lf 6375989323) (lf 6375989323)) (lf 3457357) (lf 7822257240352062128152))) (node (node (node (lf 319495) (lf 918828890439909420) (lf 319495) (lf 319495)) (node (lf 167129056133164) (lf 1103486373048336416) (lf 167129056133164) (lf 167129056133164)) (lf 53332690034775) (lf 900814492802809900)) (node (node (lf 14161191059) (lf 9150548929844295155764) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 828747003226963980) (lf 16711622809) (lf 16711622809)) (lf 2023669) (lf 1026922976333217803)) (node (node (lf 828746454143238280) (lf 8265060181606887161914) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377215173) (lf 855765297221992468) (lf 125908377215173) (lf 125908377215173)) (lf 3260687) (lf 1026943867054456843)) (node (node (lf 12013887651) (lf 1117004865827815500) (lf 12013887651) (lf 12013887651)) (node (lf 6107586627) (lf 828755800930730020) (lf 6107586627) (lf 6107586627)) (lf 3342687) (lf 8265060162915189489688))) (node (node (node (lf 7379382255801213173892) (lf 8412724198492798189612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550824083) (lf 1103503967247908926) (lf 12550824083) (lf 12550824083)) (lf 193520556818464) (lf 837768495797583924)) (node (node (lf 117110136316053) (lf 7379535399074901999670) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548475) (lf 828755799320117260) (lf 1548475) (lf 1548475)) (lf 8523817079) (lf 109958008471563)) (node (node (lf 1812111373) (lf 1008908577958264890) (lf 1812111373) (lf 1812111373)) (node (lf 98531217785703672605851654) (lf 720658410730946582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3277089) (lf 136348502524006)) (node (node (lf 125906229436549) (lf 1117009263874326612) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510330671253) (lf 101166478655530) (lf 121510330671253) (lf 121510330671253)) (lf 3252619) (lf 981868290106933272)))) (node (node (node (node (lf 1597575) (lf 7822239236948668891180) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1117012562812010586) (lf 12550774955) (lf 12550774955)) (node (lf 1108007568553853078) (lf 14899675230) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 810731504870522904)) (node (node (lf 647185) (lf 8412553066105004310580) (lf 647185) (lf 647185)) (node (lf 101717107957911) (lf 720650714149552136) (lf 101717107957911) (lf 101717107957911)) (lf 6778560549) (lf 1116991671687872523)) (node (node (lf 100615985488019) (lf 918834387998048310) (lf 100615985488019) (lf 100615985488019)) (node (lf 12617973920) (lf 5682272796012252938260) (lf 12617973920) (lf 12617973920)) (lf 136905708437688) (lf 1117009264881107028)) (node (node (lf 10671579287) (lf 8265123239698251857992) (lf 10671579287) (lf 10671579287)) (node (lf 14698504387) (lf 720660605996105754) (lf 14698504387) (lf 14698504387)) (lf 3440955) (lf 8043591147639215128600))) (node (node (node (lf 10000343173) (lf 7896107278036934131756) (lf 10000343173) (lf 10000343173)) (node (lf 103365704237220) (lf 1103472078591655956) (lf 103365704237220) (lf 103365704237220)) (lf 999920078253867162) (lf 83569729011723)) (node (node (lf 10805715085) (lf 918833286875807796) (lf 10805715085) (lf 10805715085)) (node (lf 12416639129) (lf 6124985642184786214924) (lf 12416639129) (lf 12416639129)) (lf 1621361843598295112) (lf 100062403674123)) (node (node (lf 84122774184073) (lf 1116992771199909942) (lf 84122774184073) (lf 84122774184073)) (node (lf 46734143692867) (lf 7305631310497920057364) (lf 46734143692867) (lf 46734143692867)) (lf 3514795) (lf 1008926172358901850)) (node (node (lf 1335331) (lf 8043744298613848326220) (lf 1335331) (lf 1335331)) (node (lf 1843405) (lf 7305793443383040573466) (lf 1843405) (lf 1843405)) (lf 3490133) (lf 8412553050711841521688))) (node (node (node (lf 1368199) (lf 8412670155297269645356) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 134701181108260) (lf 1466419) (lf 1466419)) (lf 105784551419033653416149022) (lf 981879286095626284)) (node (node (lf 12013756563) (lf 981883681659109428) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 6125039685380314759180) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2023651) (lf 1116994970222805003)) (node (node (lf 85232590957989897410068490) (lf 8265096210403906191418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 104463537258516) (lf 117111747289221) (lf 117111747289221)) (lf 3277079) (lf 1117015861950873696)) (node (node (lf 10773348923200854310916) (lf 963886876946251860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295916691) (lf 11006246948) (lf 14295916691) (lf 14295916691)) (lf 3490145) (lf 918817895323631640))) (node (node (node (lf 352267) (lf 9150611975841031946284) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 16443326538) (lf 169328347856916) (lf 169328347856916)) (lf 15101321377) (lf 918833289090400308)) (node (node (lf 954862087250813074) (lf 8412553067204515938358) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548461) (lf 101164465389580) (lf 1548461) (lf 1548461)) (lf 8523800679) (lf 1117002668079775816)) (node (node (lf 156132396138508) (lf 1116994970223165498) (lf 156132396138508) (lf 156132396138508)) (node (lf 117661167575174) (lf 93468555034646) (lf 117661167575174) (lf 117661167575174)) (lf 3211559) (lf 136348502573176)) (node (node (lf 10847144907794593103878) (lf 981902374967394390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002017000365523092) (lf 101166479114282) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251) (lf 9150611964845915668504))))))
set_option maxRecDepth 524288 in
private def p21365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c0de432d865e0cb427545ff8172070e12482270386096612c821a8beb177c23a45f3818e0f2a2f7c3d106820fb22c5c0b50496162a15ac135019d0ab615684e3056914d602c85348bdb061c66d45eb830e33822f4c07b1a15179e0258c5e80d3014c034406580a60192033c05300cd07f602b81fc811f01ec047421b80fe086a0afc07d02bd0dde02c837686eb01641ba420180ae0802087c055021d044602a8110821b015408642a3828a0a8a2f0c5ff0be517162ff85c48b67182c2d9456d8c1615b22d4c60719a9168e2d485a28b2f16a42cb45738b5215ca2b3c5a90acd177e2f085de8ba317842e845c78bc2171a2dfc5e10b7d15c62f085708baf17b42f345b78bda16da2d8c5ed0b6114e630785388b4f169c2f4457b8b4e175a2bbc5eb0aed14de30485368aab18242bd44d58bea135229cc5ef09a9003629c800c8a6f14dc006418d80ae1552067c0cf00aa0632142c04b050908e60438238813b020c04e409981060262253c4ef094d0a4e2798292840b017c1024223810e088a0e9c08703a50fee27883fa824f0174093412d80ba04b203bc05b00ed025e0418096812b020c04a409b8106026a095c05d025504a602e8128895713bc25544a989de12a2200c4f108010ff627883fc87f313c41fc43ff89e20ffa148c4f305210a562798294851f13cc1474c45810a31120b5c08502d505a6042816882df02140b7437f80c20dfa61fc05f187d344e02e8199028a049a2c0c19900ba04f42c04d05892200b22fbc24d04b9050e02e81990286049a2c5c057038208c463581fc831f063c02b829b1a0915262a485f70b1609721c0c06107013446236846f1a1f0f842214d0d8a520c5a2c1c45b10c915a630385688a77003429d858299b7032c098810c999f00a41b642a380be0664151812698a7066405745578086314a0ffc05703fd028e2ab80a28b5b16ac2a24555849e333a2a9c0a319b6043a002c0a30aa6155430385f70a8a16b41ba800500d1001e14d80069a1700c40474d0985520852683c0a30aa6181c2a2806899c3014c09a810e99ab154c05145f18c1617c426a403580a600d22eac135016e01ae029806a806b00d4032400780a633842ea858303fa001c0018cd499c3014c2a5856119c1154667485509a0b033c0864d0387a6115c2144d0188ae288a2cec60b0b3914ee2ea853a998f0f44663453f8a7e16fa67fcc7b08ed33f627b851699f718442e5c60b0b9517f62ff85fc8ab3156405145bb8c1616ea67cc26304fd33de656827c99eb140422d853099e7098c13e4cf183420c3a677c265060a0b82306c60f0c1a32c229ec0bd0a79332e05480ab199533b602e81a50542049a673c26319cd33ae2ba8ce98bee1522673c27d19220b822cdc60f0b35162613e8585995a145a12cc5850b120962633c03f18cd150e2a1860d0a61338e2bf86090b09336602b8ce28b5f020c06080948afb02d411882588a7b020c01e80948a6b15f42c185350a7a15142d78cd900d133962c6825899c707140ff4ce180ca0004086454f8a9e1626304858899bf02240574cdd99b6028a2aec5f70ab9336e2ae85f70aa9163629e858c99b300141bb455b8c0e156a666c065014633342a2418d831a043266bc6070af916ae30385aa8b030344093455f8abe17ac2c04cd5821a0194669c55b0c0e1512668c53d0b0505b6042816c999f07140fe425584aa028c2c38ccd8c0e154a665c04501293326054830e9897312c28a4171810a05c2627c4f7189d1666278835308a20fe22a0c5410b313246648859a998f0fbc662c5bf0a3214fe29f86029987325c655ccab0c1933060388158997f06bc23b4cbd85c232ee2698428997304741594cb789f212ec28a4cb582ba05ea659c5bf04c614fc2ca827e996313dc2984c899912166a657c27f195b17ec2c8c60b0b21329e2798ca69957150c2fc851899530f3c1f744098a0a0dcc2044ca784ce0a42652c53f0bbe11da290c50d09da0b04290451f89da147a651c50f0a393286269827e993f13dc28c4c9d83a200b264dc4ed05a2148264cc5bd07dd325e2818530992b16ec30585da99270f4c2144c918c1e163a647c26104fd3236225852a9917142c28e45f38be613522dec5ff0b79172630785c89913183c2fc451d89da1472643c409190b16e42e1c60f0b85320e2b785938bfe164a640c50918ff042c2054c7d88ea31ee2fe85ff0bb9129627784a498f30f3c1f64c77802600a41b34239839a08e41114c758a5211340de819b062d0a1614280d501f531ce17f82f7105d31c619883a098df13cc16482fd051d31b606880fa98d709642d2c57d0c0e161a183c2fb05e5096e126825b060e161c30385a498d30bfc295437d80c20df2633c05b0186052403b4c658bd6157a0e8c1cf03a213aa1bdc06106f5318e14580fa88f3116423c4c61818606640a181bc98bf052c14581048a4704f406880fc883f13b429143a181120e8220cc41f09c2106262ec4810a55316e23e852a98b313cc0f784aa98af315420c41f781120cac0fb4c5580c20e3c194837c98a7016c062839300ed07de1d383a083cf07dc0f3802c83a7074c11145e58c161792628c44f0a550f161e280ae989f145c626c52f189717e4624c60f0c19311e27d8518988b03840b54c4389fa1462620c3dd07be00b261fc1d3040930f622b83d3084d) (ReplayFast.packedGroup 6 0x362a6cec603188535f60448087099635f2214c4590851343e04480851a1d35f668c86bc9adf17843094cd39ade334c6be4d8985fe0c7a6c1c529063d35f6041808517722c140ba8bce99a735bc04180850b02334a6bac50b0a3d35be01080ab05a6049a6b6c17302ea2b0a6aec17715cd334e5ad8bb902ee2c1211bccd3021907662c882370505075e0eb81d909d5156603f82490ab1103604083b70b510cce20683330701356e27f852e9aaf066c0574041808201da67dca2919bb132c441460d8c1a17e2207c3e3081e0cd4275477980ba1de2661cc3f0421326e3ad80af010a0bca3beccfb08511de603084188ed3012c080475b810e02ba3a3c0b900c9154e02a85528e67013c016409185fe0244121471d830e337408845fd88ea176c2ee85bb0bfa0fcc1f78385099e1452384c30904de0bb237bc30519851b6e624852c8d7f06e418f4669879e19a234cc4770bbe1852334ccf507de16f4309463f85aa107a2f1c0f705960a422dac44d0a550b5e22683f885a30f8421f410581a605a207fc105002603fa162c5b50e3a0b143ad82d10ae6178c16b45cf891616ce1aa84a485af16cc3bc877d083e322c399845b1aae32fc31f42d18b661de403e807b02fe05f407280ed01d20b5c34c863f09c60b446c442c587860b122dac2c50b6a11446ba45b58b9e16d43b445cf858a0d5c1fc85b789ca12922dac4cb0e110b5e2d98779035e18fc16b851e874b0cc41be42c5858a039437b877d00fa020403d85b70eb616d41d2871d08921d1c21585d30ae605fa2dbc6f70b6e16d62da85ce8b6f11341d2871c8b6b1afc37b85290db613841fc871d0b6a16dc33446db8b6614743bc46bf8db61c7416283f70d7e1c2633485b30ef213b463446db8d7e19a42da86f68d7f1bdc35f87090db61c72384c35d1ab51afe38484cd099219a43b4836f83da354a1b2c365002e0dba162c6f7058a1c7464d85b58b6a1afa6adc4cb0ed1326e37b82c50e3a19a436dc5b70d7f0e942e7c5b30ef213b429545cd86560d9a2e2c1db1aa516de2d9877909961da4245851d083e1294253850b0a1a0cf40ed82870e661afc63c86990b8209842cb827c8b6b01f403d86db0602356a1d2c5b30ef201f4040807b0b6e351c3a3844b0e120d041d285b50b7a31e41f9873301da03a42858699193618fa2dbc08100f6173c2db85c50e8e112c3848341074917162e685bd0b661de41e883ed067a0d143b484a509be1472162c77d00fa020403d8d390e8e0b14228844d0e121d6c21585cf0b6e0e94264833d1a521da2162cd390e8e1df41fd83cd07b2357439985cd0a0211742e2840b09c216cc3bc851f0b661de46ab863f02160b1435f4d578b660b5c3bc4d3988920f6c1fd4a47873a34e22d9c77d0b6617ec64f45b38b9616cc3b4877d00fa02042648709148e355c2258d6f0eb5291e2ce85b30ed2132c33486db0b9635b40408d9d0e8e35f46c1871d0a5613cc52380ed0d31360e2d987690b3a132c33486db1b05367603e80811a8e360c38e4d9b84d20bca6b0c3cf0b760fb22d9c5b30eb635841df87089ad70f6c1ff4d619ad617ec6b085cb0b661d6c6ab8d629ac3167436d8d608b6716cc6c8c33d1a5116ce0408d6b0bf6172c03e8d6d0b66366c38e8d470e8e17e462485bb0efa0fb41e68d9d0e12112c27b839d1b2210f26cecd6d1ad617ec2d985cb1b361c742dd83ed09a6164426686690916129c0ed81f304fa1a626cdc77d00fa020403d8d5d08561d1c22483ff067a0d741d287089b330d741ff44218a1e10826cbc50f056136561ec83fc9b27116c23b4d9188aa14b26c7c44d1b1b0f641fd4d8b85fa14aa6c4c2fd0521361e1ae84a89b0b167c2c98cf89b0713c42954d818a1e04741584d7f843e0c1a6bec4c9073a1c226bdc44b073a10f26bcc5db08e935de287811d083531ee63d85189aeb1c2426487691ae7122c6b8c357094935be3a3842b88b210aa6aec07d01020f341ed8d5c99330f4464c85cc9adb039403e807b1ad617ec2b6817e9ad7327c3be4d698bb617742dd85fd07de133c28c4d67891e12340164d6587b610f26b1c4ef0a551b6e03e807f05f60c0436d4d61899a19a26afc2fb0a55357621687469ab7168434c85711ab303b40bf4d5780fa0204223844d0e8e351c38e4d558b3615aa6a9c48b094d354610f82ec8db71b6c34c8d4f84c60b922b7cd4b0add353668185cd1a9717f428c4d49879202ba6a3c3d1085933c61758cf09a8b112c22145ad8092025a1bbc3770b5a01a26a1c03701720e2c0344d41807a025a69fc01b02d534f60cf80d902d1311621b8c449a77064414d810c9a730f842238461087934de069819702d11046194841106f534d60b4816d01c210f2682c4931a0934ce19a833309d534c61ec83f89a5f099c1474d2d80960344145814101f534ae0d381269a53122c2524c5380ba314a693c0b11a4b00c40324d23861602ba690c1a9015d347e1ec85989a3b069402e80ae9a370cb41b54d198916131a68bc26305bd34566798c9105bd319622883fa8abf2c4c2568b1a8403157c100400d98ca0032685c0c10762025a672c02703f13386263848b092607e266dc32907013356228852a98bf07440fc460f86520df2305c0d70b31171e11e809484b3092412c44d58b8e135204cc0c1075e0262304c32906d5181e672854a865f)) (q (ReplayFast.packedGroup 6 0x2cc43af84af0a2a17e436d87629afb12b43ac4d3f87120e1c6174c1398520e2c61b4bff876a2cc43af8061186e12ec3ac4b6b8bf61c6e2c88c8e8bfb0ebc04b41c997fe304c02d8a8a838f07240e38538876b11cc1da806100b62abc1da83831662029c02f805b15422dac1e58385095a2ab43bb85fd1a7e0d7438d4b6b876a2daa69fc4bb097a1d9a667c4e509be10725cfc05b04211c7600d800f01f90ed66678bbb00c20ed45cf8d3f0e3a2f4269fcb3100c201745c7813505a6190c25d863c97430b3408143b5870e0e246178389199e2eec1da8bd50e3b052c59743b596620e0c5dd8389014e0f2c1d78b1d01620e9c61c83b501020eb4541805f17ea01745cc8051026a2e841b9871d184e343e188852a97432e843bb4ccf97fe304e1c48b68981316441414bff80c22d8a5ddc061176330641c48c20974331f428d4ae597622e840bb8ae4976305e456cc17315b12eb609a8b2897530f642288d98974b13dc296471d8536094c38e4b9f80c230da5b9c05b00c22aba5b5c05b156d2d5e67f851a86ef02b469f400b8b2209f2001c00b00060dda5a9c44b1b152d4616c841e967302b4030805d08de2ce42364b4d80c201741ec841c96630b545984b3b80b62ad2598cb31183d2ce61f0841c966302b46ba846e951f04c45474b25966204d409b8b2496632cec0998b72965f02b405381bc964f018460d45f58bea18523c1c59104fd17762c985dc8d030bdc18d44d58d021e0a204c50509aa1022585c0eb195114d629a81fe807b00f405e807695eb005c00f8025005631041fe4ae386560e8221bc43702e104f609e812895c30d8c02584a895af056c170470985ee1c22568cad101ce03b43f14ad18f4603a44644ac980ba016c0dc81528f0718bc076861e8d0303a407386808ecb0bdc295475389f2145239ec3d90e5f143c275472b87020e52391c50f0835133e26784d11b6d1c460cd875a8e0b08e468c45cd894e129402785cc8d8b143c20b442788b2109a1adc34b06b600b235ec013199d1aa6024809c8d0b11ac33dc083010e35b232fc075042d194e5ff8b0904523022235c46b0cf6194a30ec5c3081511ae30e846b0a3e022404384df098d15060748ca888d711ac6cf85410c3a19b41df80890106021c0428711011a3464342865f0e9d1a163b887110156020c01280110e721c8c1b6830f0f060d1c1828b0a8cbf057456b446b8a8211ac3368089010e34642658770851f0bf4147465d84622bda235c65f0d0a187432e8d7501560214395846b0d51197630e865c8cbf187435e865d8cba197a35ec61d0d0a147c285872b0e5e116439e46858806187405580850d0a11ac18786bd1776304c0ae8da48d7b1af43a0845b0ea51af622b845d0ec91aa60ae8bba8d0b100c30e865f8a3e02ac044808509c211bc222465d8c3a35d21ddc089010e3464041802500220eea327c4cd0e0915062a0864d1afa13f428c85f91892132c3ba86bd0a5d193604480871a311506327864d0cba099427e8089010e14642fd8abd0cb615040448085079a0f446a2865e8c9b187439c865f010a05745dc4625957a196a30ec2d50d8a18943548da90c9e0b2432682d30c3a099434243bb87660eec1b54abd8112021c55e4ac384fe2b062cb86050a312af62648d190cc91aa63128da90ca518a613080e704fd189616a86c50c4a18a4354467b8112021c2658d190db118a616982c90c5219ec35ac2610d0b039c33ac27f0b2e18d63028c428c4b0b241698cd301560294010801101f62b241898315037a189431a8abd0c6216d627885b48c6b008400880fb0106057416e8635158608a45ab4625815602940de83150626008400880fb010e021434286750c4a039c5208b2f02ba1ad4346c4470a551a16010801101f6020c043808515a2057457a8635158208c434246358c621ce431a80e70d191a163428b53168a0a6c1038b4c95a32b545b58bad17620a6c1188ba9040e2e92564c02105a6004416480fb044a334c0448083010e008c0428ae115c62af45938ac9159e04c43108d1903f218ec0ee8ad095c70b4c1648021002203ec57080ab01060b741878ae2964f08a40bc8b9e957b020c0428abd04522cc2591c305189d1af635e83050ee92bd6041808715ea05dc5a84b1f8bf616446794ae1810e369c570817502ee2ce2570cda70106021c560817315c11c16044808709961c1255dc3d107dd1ce60448085089236c2342c73915760c4c59346318d0a188407686308d0b03a4073868495772c7c55d817516411ce659182dd163d1b1637086c51b5e05743a78d0f08921c8c6d6826501120214076827f0b1e165462485bf19521ce41f08783088a0c146d54d0f8dc236bc0ae874f0d8a099404480851a1e1104221873908aa0f341ed8723190a191c16586a101da09fc6dcc5950b7e32a2642c509021603a42058c8507dd36de1f78db584fe36ce2cb85c09b630f6c22142458106021c1224daf9b5e020c0108011010e021416982c90c8e03ec35080e7157a2cc41148b2e9b5f36a43364dad85921a826b6c3011ad936ae22a8c969b530bfc6d04da78106021c0428ad5173a05e45974da58ea60c1435a4da38a52368604180870485367e6be864e8e0b34643824d6d83d2091259ecb5f02ee2c32571cd6d167a05dc57145418be21214263429d853a15043024d8b89e6) (q (ReplayFast.packedGroup 6 0x66409e457b85fa178a2b1c0c1012d154e05885e881c3068c0704547899a2af229fc1a3188914de0228d0a8a6b1b5c282c07d00fe353a257c53f188d11f6270851c8007000c29a445f835211b221bcb3d17790a6614c8d5d1745102622683fa87ab141427d8501145d0ed645780ed13190dde076866881c3038421b43678382094c0fe40bd817a3502193c3db087d0c8e0d1810485d313dc625852c85cf0c3c17b82f285270364676428980661d1a0efc1cb040900d610f823e8003017401a800103be0e245cc41df80ba016c54840b787a20fb204ac23d0c05007e655852c8003007c01a8389070e30bc01a80950002007c099805b01ca017414481530526077c1c183871b320e2405b8c5b17aa016c072805d02a604cc14c83771a720b9c31382f909a90b9e056801b05b605a214cc17902e62b6a149c455080e1de43194289812a00d400f8001026611fc3bc82890c66101c0ef428980020394564809483bf00d41c48c3a812b000400f8133006a077c144829308aa101c3bc80950c650a4e01a8289003e000409981df01ca017402d8b310c86054c18a8b3107060e1c6cc80a7079614ac02f83ad06260afc5f68c2305361b02144c03505120a4c257801e8527115420387790e590a2601a801f00020e2428d86030bbe34fc05b8b1d02f211ea0c9c05d00c210640568192847b177c23d41939a7211b204ac2d90e69007e02d8001003e2a7401a8ab7070a2ab405b8179150d007e00f805b1462017c55081df006a00041c180a7012a0f2c189831515562cbc295829b057e0b2c22886af01da19c204ac0cb015a029c02d801b001e11cc23f8ab503260ee420380650ac615ec22f842302d62a5c0bb8425150e2ac41d48096803f016c0ef8001025e04c454e801f01ca2cbc24084010129007e02d800102622a7409780ad014e007c0de423b89c213a415b401f870600040ef805b02622a74518801f062a14aa11cc05d170d07ce14d86b283bf016c5dd8aa680cb064c203810e806b018460c8061181600d4000806516e5062e11981de80cb062c099831300c9062e030805d171d02de053800f0bf902560dc82c909a9019605c806100be01745c78bef184a092c6d64035806a01845e84035815a018402e801b006a061c0c2818916de2e2c1448035030e0174030818b1722293c5b9800118b601740308383014e0f2c5c9838b171a0ebc0bc8aca806b00041c180ad014e018400d80350796019404a80b70a56112c0b58ae4816f01840bc8a36812b029c1c183cb00c20ec453e852a80cb02545b9800100c201941c58179162d019604a800100c2017c032817915e1019604a8383014e00d41e58b73000201840bc80b7161e0e9c03240b780c202dc1748ad8816f017c02d82390421019609b80b70066018402e805100ca15142a3855b19ae05e45658b1315f2032c2f585ed049e0b9c66c8299081a0f541938408812b029c00785c7154900d60008b73006a05e40308b14806b05cc09b8061015a029c00d800f012e0ebc1d48035047605ac614806114fa029c007809707520ebc227809501ca017402d8c5b087a054c20084e909aa18bc149834503e618e211dc061178900d6053800f012a05cc09b80b7006602b4030805f00ba014400d823b047a0bec0b48bc3174e2ecc5df8bab16de0c8c01a80cb0a8e0b9e03f81c50a6d0a261738168803f007c007844d173d095627283fe811f08c404741c98b82001e2cb828280030ed40008383003e006c0078007089e11341b381c902060b3407e400780020e0c05383cb075a001c0e4c06100b62a2c5b1838716c1001e0008383014e0f2c228801b001e2e8438e400180ba0a2423e838917320e0c0038289076a095423e83870712154c6cc84550ef22da460781c90002317409a8bd48aa7017c5fa447d8512001c1da825508aa01845b18a7d039214aa000c3b900a2064c20386190172092c2d485530a8a000403242558706029c1e5805f00ba016c028801b001e09541c48d3f16d2303c5fa8b99074e0ebc05c824b032630e458e840d006208442a2828b00ca04bc07d42558706029c1e5806100be0174028801b001e2d8c6058b8f17de304c05c819304960e9c1d78c33162a02041db840d006209542a2823100ca2f940978c62876b2eec144c00700c2016c557805d1522101c02f8aa108aa1de455b84ad0e6107261448482800f0e0c0e483b50cce36bc1c380071b4a11f4616400783920ed43338daf1b6236dc1c4806100be01745d88bd517ea2e6460780b7026a061c12580070622309a6dbc47f0512307a6d8c383070e14ac6cccd9914f136be1da86671b5e018402f805d08fa11fc60c8b8f17de2f4453e80b7026a061c2958c0b0496001c1888c249b5f018461a4dad8322001a6d5c60d19f90a260a5801b001e0a2407d4da5803e003c1fb8b9f889e0d9a333c3b503922cec6d28666954b017c5cf466780b636ac5438ab708fa36b423f805b153a02b433382fb020a36ba333c05b08fa36b423f8a9d154a017c02d8aa100c22abc256801d0cce08a4551822305d236be0ba8a969b5b016c518852a9b57029c0078096954b016c5524da785a603ea6d2c3bf0769367e27e8585191d366600f800f09e213bc1b54bff958233e21dacbff076a3664257c3890eb2017c2578bf49b330ed4598875f00b61d6425d8ab6895f) (ReplayFast.packedGroup 6 0x2cc422a87790e5a2e14030805f080e2fba5c2cb850a421ada5c2cb851662115403087790e5a101c085863705b230625c4c05f00b608525c2c2d500c201745c48d7d170938fe39684a5067a0d5c63c87149ac335842fd4d5185f635426fac357194114ee0e0853b06cd2a3e17e8df4806b0bec01a4039816a00e2286c447151d04f6068813c858f14341634e0d8a1e382c1598a0b1c1936d658582631b6938f601f80769c771294655835a9c7303b467c4e37860214aa136c12d04da0a4271ac0c7015d38ce65a8e31990633e2717c2631c5b039c5614e2b96b62a9c0998b86955b116464b43b3810602241d945eb810a022422143858bd62ab41c28ab69c53048c1be841c840f0ac410382b69557380c5554e2784120aca712c4e109c6038a1b0c3611b7d388e2468351094938861b18dbe9c3f139c26f82b087e30f441f84e1d8a1e047420e4e1b891617345eb4e199046133448a4e01809a04026e4c27302e12fde69f8e0114212c9605383ca9417143c6e443d587aa282a54dc8c7016e236a547c46105a12a265928a9b151e2a225ebcaaf1aa519765fb865d17ad2fe65fe8c0504522c1254ec08915392f7e0d482ee97b32f645fc8b0104562f7a5eccbd9044e08c457d4bd995d608a45ec4e179c061cbe1f0872e9c2b34442204e1381520f2a708c19f02512eb602784a496eb11b43624127833e03640934a9d865600b2548ca9116822eb45454a91953a2a4409b8b74953b04c40998a9c866f0cdc1d04e0f85660abc0d281289c1b01740164aaf8916131c0e68e08870b0e14557429d89ee0a7464f4e0b856603742754aab8a1e2aaa704c223098d381e135826d0059380e1388e028133012404c4e0590f621d422b886c9c0709cc0164c4d89ee313200fc4f7003d380622d89fc8fdb276c3f647638ec61d4422b873a9bff143c1f2827309d532e622a82e893c3143c65c49dd92c633cc46747f189d20aba3f6c9dd08ba278228fc51f0fe211743f64dfd8fee115c3f740d581aa035c2754df389ee37ca6fdc19d08dd1b4e369845b0d9d34ae58f8cfc941713e450548f38a2e33f44794417883a34ac20b4df9910607744784df784060aca64dc3c9193531fe22e8c7e9beb0b2418f4c7f87a631fa6f8c3471be137ce280850312591df6280845d07a61df42964df1868a261a6f7c4cb10e5150e22a85429bdb06b467f4deb899221326f4c4c910ad219e22e88669bcf0d341ff4de58bf2180c62485df196211dc18181ad0635183627b860c9bc70af418b4b8d99ea2e34309461d8c3a17e26f0c2610a0617826efc2d3063d377622c87f49bb736cc1f84dd98a020f4c22e877d0a611a6634c85309baf012c672458388b2160a28fc45908b61faa163c2c70a3d37561a280b68acb16442b24dd388ae11da6e8c46d083536d60758db49b9f03ac61c4c4d989a14626a6c4fb1a9930de1b98c369b9b0f8c1bc833a9b9718446174dc987c613aa617c501185d371e1ad84a49b8b13fc4cc4c2581d63092259c6010bae12ca6e1c45508e9360615f8d80959712145654c7d98fa14626e0c0eb0f9910a61e884289b7f07c425545818b02315a479c4f911e518ae000862a9b7b09d4176494189ee13f427c89409b7736ec471845711b136ee22d845911a136de17782f1010e09d26d8c085010e0bc213ac27504ee00b26d7c2ed098613aa6d6c4f7158536962778275091e13aa5b1c45716c630f26ccc45b0bea2e926bcc45b05d135760ed858880170984297800b0c21352e0d7817a9a830d742524b9388b22e4a69fc45d08b2280a685c4f108a21d9267bc26f0bd1280622e8a0099b3139c1764cd799fe1462663c44907b60fe469c832b195b01341b44cab891e078c2534ca187b611241fc4abd8a32076c55e4c9188920f6c0278c8580960ffa631cc7d19f9316e1a283ec9897013c1b54c4581d62b6261dc0e90f5130e66da83f2985f116c29644b186e612ec2584b0f961e0fb2258c5190c02175c258450784c2141c29c4c2d8bbe116c23a4a37946e32a25d5cbab188530a61308cf70a31309e0458180984b36d45854c23808e0272609c1b90905303e130827c97eb0bdc137830905dd2fb60768ad897a3011c04b4bbb84c22eea5e2c4b70ea52b662678ad8978708fc12181eb0ac52efe07684cf173d2eee0ed827c976732841f84bb1860e0bb40d0816a9757098467b4ba79ab21b325d1ccf904fe098447f4ba185fe091a5cfcabd0a312dbe2288b6e973303c40164b7381122dcc1fc4b9388b627ea5b9c32b16e600b25c6c4f71a952e2e15e82ac96e7034c1fd4b6f86ba0fe237dc0010df52dae0ae8d4e96c7172c6bc4b3d81d6331a58bccf9195a33f219cc33906561292589c4e509be105a587c33d09492bc60cf80d902d52b6628c86198bf616442dd86189597076c19e84a8959303b414149db88b2116c4ed4abd981217ea558c02d04ee2aae1f284ea839307241f84aa581d2331a550cd4f192233ca306c60d0a31293e5b58c42946f17042cb8c8e8ceb098407686748e8f065c057473d895a0ba2398c2bf05591c76000867c8def07b425546d783da129a357c0ed0ccf07241f9463980ea054a30ccca107dd17f627b84fd112d17b628186f6811f0f846bb40398072023a2f5cd3f182517a6278873c8bc70f3c64245c7817617da0c9cd8f03250eee22783ba827b)))) (q (q (ReplayFast.packedGroup 6 0x55c7158239183d003600780ad08de0064030805f00ba006c00684f7193e17e4624805108b633d459d8c3517e62e5c5b384d504a6101439e80cb032204cc08681c704010146006801b001e1a1c00f82cd1a721c4c3118ad8801b006c00780ad08de017402d800d0d0e1cd459882cd1a721c4c16c863301d62ca4548805f0c6603ac18982c116be07cc5a7400d8032018402f805d00b6014422d850116622cec61a8bf3172e2d9c30d8033080a04cc065864302a606b4067871f1a721d2c23b85db0bb2172c62481c7187a340c67a8325001a063a067c4050a02116c23b85db0bb216ec62481c718f233d4190800d1a75006e007805d00b61a8c00d8153035a033c16c877e819f1cec00c8095188d006e39d801900ba016c3248a91035a0b543bf8c470bf6180c2dd85df16161c9469c82cd08ed003e00d800f019e1a8c08080fb0e76039416c877f09f62b0c13082bf0d8d0406067873b015a11bc0808c1e819f006c0078103015a11bc00e8193059a2cc406786870e6a0adc359836701ca32c438d861086cf0adc26a86b2856f13dc072805f00ba183418182b704de2ffc36740cf83260b34056846f088a033c056846f1662017460f83670c862e5c08582bd0d810d9e056846f183e140459880e5057e1b0464786db0b1d033e222850101ca02b4030805f00ba006c0078c3517e62e5c202861d01f605ac0978bc9019e1584668860d06ce2e7a222c5011662017c34e868907a62fcc30e86710d1202b400d816b179205745fa8676832702b423781928817098c6d6419387b6112421f80ad003605a427887648263323c641817a8203018402e8c19080e2e1a053c26515ad007627a8019003a029c30f819302021114317873b0ea219241e98c471a9a17ec2fc860302b616442e185df1902102c23b86c702622fd467c86e28c5f064c00f80a6888b0074056846f03260b4c60f410182021114056801b02d2112426b876489ab017c02e8bf305362e5a080c445003a02b423781930c3e029c00d84d50c5e0404331830902d10406030805f00ba016c00d800f02022fcc5cb8ab5186a2d9c099873d0c7918be289851089ab2fb43924445803a02b423784e309c210fc222852909aa131417944d5803a029c0c980ad08de138421f844909aa19fc18782bf0c5d19fe28985110cc7017c02e873089ab006c007810309aa2d9a330c15d1a0519560768c8e8c6f0984716462784c60b820c9c61f014e007416686370e76064c369826309ea19820c9c019003a18dc166861f014e13d432a8627032519863118ac28cab017c02e8b2e8c6f006422d80a7003a0b3430f8c470bf6164432a86e30c6e33e232ac0a70032311c2fd85bb003a116c166861f09ae18dc654872508921d9231bc0e501da34e4392462f80ba016c00d800f02ae056469b8103089210fa313c5190bf61644647862381da039469c87128c3f029c00c801d0d0e02b4030805d08de1a8c22d86231722189c30f810b164e0af4338462780be01845f8805d1722183460d829b057e19c2311c019003a1a1c351845b015a11bc053805f17e61cf434b461d8c1a0a6c30e8c46814f007400c80a70d3a1a1c598845b0d45019e6758066859b00643b1845b08b21ca211cc64908b618ca053c63f003a1cd45c482bd05a61b04321810b0c86006405680a700ba006c00780fb037a06bc0738b2083271acc22d86c6803b00740c9850b015a1bec68f87790e1a11b4650835709921db20c9c01d015a00040c986f51a3e1de4383846d19420d5c26487668327138400e8239059a064c18ac45107f1064e00e823903262c92166c19309ae029c1e5800106ba114437884cb18d219520c9c50f015a347c3bc819308da03946508357059a098418a8703195e2f1218ac44909ae13242668c690cc50b3635684c90d7108e6056877908da328438e8d1f06ae19fc2648690803b142c27a801900ba016c00d800f0ef2115400e869d059a08e430f42cd89ea017402d801b001e335c0d6810302a5007600c801d059a017402d801b001e0c543118159020218bc0768b5a8c471de422a850f09ea0b4c31186490c1a1464182862705ee379218ac3150ef112160d68cd6862b06b422a84f519ad0b3600c801d0ef2115427a805d00b6006c007812f0473040428c8ded15210076056877908da142c053805d00b61c7c11c801d0c8606f4548401d8a16143c3bb877909ae138c02e805b02a6055c189831501da007417784310a5508e600d800f0205084e169815883d303b41f9401d8d821dfc36e8cf9060a163c6248d5a8033084c35b81e90e5a143c5bd875f0eb213e4030805f00ba003c00c801d199e10745a684db09d20f8438a8e0d0e7e0b0c15d8637167a1a3a109c05f00b62e2410882c90d1e076c5bd8bab0ebd07a63ac8b7b0ebe13ec2428d7d0d6e07a4347826100be016c2c481db042107a611c8d7d0d6e042c31b805f00b60b3410981ef03d21d542658660890b08e46be86b7021618dc5bd875f00be016c25b8755090a1a3c0f782cd042512166be86b716f61d7c25d86ed096e1d546fa840309f6098428c85fb0bf216ec71f84850a7137d61e783d30e2a37d439f4d7d857a2e2254fc13302622a7a5f7c2630a712cbe1848b8a847308e41698239059218dc02d805d165e2a44007801b01f52e16224852a96f7017c02e8b8516f6) (q (ReplayFast.packedGroup 6 0x12f414c87448c5b0efc1de864105f21c940418087010a1cb431686c9035e05745ce8acf045e35b432b472d8e3a1c9425d84bd0ed60a6604180210022021439480fd02eb0a640ba46418e3a1bbc25d875c8c7718ec008802104f603ec3928083010a039c0ba463b8e3a193431d84b70c811ca6228835d07651c9605580a5037a193439280a50022008c6d481f90e521c4c1898217078601da394cda908d60044392864d004636a40fc80a5078601dc15e82168a8f193c2a382ce8e4b0bf41b8818f0e4a362a37cc71d097a12dc37c4725815602940108011037a113407e46858e72008400880fc8b4f1394363454d815602240428e14897f08ac1148b4686e30be43424031806212fc1b885a70a991c7e0bb8ade8e3b193438e41d795ca075a38ec71d0e3e14846d484cb0cd91c7e29087708e3b02ac04380850d8e139c173871b8106021c389846b05fe090a389c087010a1c4a38ac2ff062d1c4e17b82f085f3021c04282f91b351c36015802904f10956228835d04aa361a2bcc02907ce35142bc843c8e1300b40b38db68e0f00a410f82771a320c1c0b383a08aa7123c0f28d868aa315442a947038186010237ac4551af51bc63cb80ed0f591bb66d4846a8dc713f42c28c0e8dbb13243ee458b94e2297c51d858b14cd1b4e10f870883ff092c0ff46cf875e16b2283c4870a0d1ade0dc8dde8d471adc35180ae8d8f021c04484c68d831f1c07388a68c1313bc27886088d7313244c346b789ae136c0ce819908351ace3d381dd0ffd1ab626489d68d47135c26d805d00c2107228fc51f1bfa1ff234ec2c9062d1a5e1318d14855f13c415782b3034a382c2f481288d233514191843c8d1f05746734689818606f2343c0e51b1919fe555802c8cef068c5ef467187b23872331c4f11709196e22c8ba48cb314a4121464987b235da321cd8f089a18f602683f88c6731e41e78c868aef0c1413282de8aeb08c405a8c6a8abb034c06b843e8a7f021c71a444582f205cc569440589c21fc21b8c0b100d10c46228840083af075c56241b183622afa0bacac7166a05d45a041d7967e05d459941b1965a05d459b41878ee219b40ee86a082232a9c09a8b86821f035407d40c983ae088a059c1a105d634d2051c2bd0639019e22684f10eca113403381ad090616d4188840480cf06b418e844d035a120c0bc8175089a019c29f83fa80cf06b418d82f7064601340d68067016604440ba831b05fa369c23980c901a231545b880a3026a2a5a051c0b300f62dc402a8187036215d42bb8ce90aba043c2228371177a2edc12680a2888b349454a4003895a000a033c44d016604440d68633090613c43b283231b1611cc31e832302ea022c0d684450282019a31ec04d02ea03ec068806781662a5c5b88031030e04d403381b08c6710240d6817902ea1134241853f8a7e2cd2317c169030b004c0c2462384ca0b822bcc1a302d109262c685c682230314088418580520da209fc02b005209e41964111835a11342ab848305a6044435f82f71a7a0c8c3114111889a06b42ab812f08e618cc0c281b10af21634241862f1b1a04fc232811105a6016c3ad8b8116fa092412e4633889a155c3178d8d027e04bc08882d316d918be22681ad0aae120c169805b063a06a431983db08e1044622681ad0aae041c311818705a6120c02d8473036215d42ae862f0222100c18e83f5035218cc0428d23020918ce0d48633088611c2319c0891a4118be226855705a6120c02d8297063e0c7417f82f708d63482311c2d302a9187e3d0879d08b61ea230ec1a708d9186e06c8e108c1b0cc41c045db85fe08fa2b0c2ff09ab0b4c18b44af873a3512242c0d1025511165828bcf080b05e40ba8b5b06462ee21b3c11d02b10b3e31f8855059e0d9a192c0b90c0e01a2167c2cf101218fc42a8405064a212c32c865b088a214427784a50956139427384df03b60f1c62385fb0b2233cc4178c731a4636ba222c63f10aa12dc42944058c7e215442984b710a20d5c424833d064a212c1bcc4af18f10c9631f8855064a214c25b885109be129c0ed850f103a13d41678c2910110c96192863f10aa0d9e41d84bb10a50c9631f88550cb2196c42984b709f22144655832506f20d9c03a83c3109e1014242835b07ca1112242c075094a36fc272802d088b045c20d815308aa1212202c367064a0de431f885510a612dc4288cab0cb2196c20288491c422e62202c63f10aa214c25b8851059e202420284ab03b62efa202c63f10aa214c25b885109de32ac32c865b06b6122c06a4367864a18fc42a885309f212dc4288c55059e20243c58367109203ac31f8855157a12aa1b3c2cf101218fc42a83d906ae12ac1fe81db01ca2e7a192c63f10aa214c25b885119560b3c32c865b064a1e2c1b3884907b20d5c710841d18da0ff2192c075072a0d6c1f2832486cf0b3c40480eb0c7e2b6442a4321809e07e2167c32110aa0b3c20f40ef9c0e00b40778290864b045c20e432190a612dc42881ef1aa50b3607b83fc858335bc29842b7894a38241d38e1a847306cc100c30d063907ce17e810c838f0f9420e419385ee0bc418d81971c69063e15c8ca6821b0ae4697410185fe0c6a067c04f153902b66b08c9e80a3014c683401b833205140de401988920c9a007cdb919f10036056846f0032003c006805d00b6) (ReplayFast.packedGroup 6 0x17aa25fc4bf158d10c603f807b15f10386070832308620fea2ffc5ff13a6133443f45ff899617fa167c4cb09920b3a5d8c1db19e52e965b784e51b0d2e7626483bd138d14c627f84590a612e6626489c6972f048420e4b9181da2aea5c4cdb315752e160758b7a8afb0f641fc860f0ce1153e03a8366807300e42a7857c8f070f646c686710af20ca41fc44d189a21e0a47dc36f0f451ef6701802d092617a236cc0e70f79086e22c88fa838b093c0e2821a8cf7119436c44158cf6105407388ce95570df466748fb82ba2aaa444c88901da23ea3f0cc7706e91dfe3bf87e101da1e7a16bc3d905ad2e060ae80e71c6205ea5bece3313c92dee6598aba96ef2ddc07480e711992dde3f380ed0f4d2d0e5a18a9f16ed2dc607f817496db2fb44de45758caa25820fec24b038215d40fe4b679b660a025a6cbed13e904b606d812c82df05bc2214943860a33d2497c4fd09ee24ba284cdf30a12250a5a5c4fb09ee27fa548cbf7143d15e607880f50059094e1698a9083fb094c0fe4399873215e2035c0b900d52d1e2288de684730afc11c43d58a260f5259fc4491ac9190e1ec86428d9f03043674b3d84e6382a258c4fb09612cee2808c7e87ab13dc1ea499f9326269422d899e966f0bdc6db42bb857608522d6c0bf0b592cd61c783ca9667012c64e4b3181f603fc0268ca0965f06cc18e463b829a18ea596c04b01f52c3e1e684e5161d166623e8598964f33fc6234b2581ea0d641fe4b2186920fe22c0c58105ad2c2e2268c1296070a3407f427981b609e2576c2ff062e0c7c575c0c71aad16062c08482882f1074068841695cb042c09c4adf84c60a0256bc17315752b4e22c8cbe959f06dc18f479786061e5a562c2650be12086410852110d52b0e39f84e5095d2afe58f8c9e957b139c13982711b8d2ad61ed839d0d220ffa1aac35509552aae6588a9d8c2216742e58cbc82df05a40b781a308792a5e04582290cb9232e14587688fcb1f9407480ed0f491f963f280e711952a56029824b1999278610189e0952306dc660430186020b2c35f4a8b85f6087c3838bb0950f0bfc3314565817e025e02280968273039c09c8565191d229e1f483e703cd21ce2798e0709d5215626684c910e1214e4e384cd10e51fc65fb8a268fd300ac11147d99aa6013c69447ad83d6091a1adce3b1956359c1ad8dbe831f0bf40f9804b031d1e5e10c82de8f1700a400b80fa8eff03a407388c48e771cec5818aed044e2bf23bcc2f706311a260cb86888eef14a418c477584de37223b6c4e109d20ac23b5c2f702d104460888bce8ecf0f645b7476381da32cc1f9475f88960d4e2798e3686230d4c188475d86ae16dc1fe475989be35c23aac4c912ad1d4626489748e9706a42374749843e131a3a2c02d0926088439fc39d098d1cf6065829b0a751cee39d8bfb04562f8239dc23104522f6a39ac2fd031d1cce1d4809a8e630b0c18e41fd853607f234dc44d07fd04b60d2812c8b4b16940c64189831209342d4432d865a1cca120cd850c4d07560628216816302c41c0860d0d3502c605883a50d360df2058c0b109ca0f8412084c6816302c40d486d903a91cb626488c28e331c643c784cd0fb11c762658de88e33132c264878a8d2b1a5437c470b87b2106a0eac20503aa009c00a81df016206840d4819b0152131c1c88c55077a31c465082d10a52025c11f8ddf151e03ec38c469589962b4215dc1df042d02c634a870b0d2a1834058871d002a081415d812504ce365a38ec6950662183405880ab00be381c38e81df18dd1c96621893c8e3b0cc40558e07024a0ae46cb470b8c1a0e9468f8c7118aa3282176c2fb05d902c634a860d074a02c423382408bff132442a44158cf61fa212cc41509d502c634a83a5016209061de8c70837f380c6cb40b18d2a183405483e11af602c436c820503be005404b824081631a5430683e11af60e94054809b07221b6410281df002a009c0df8bd902061c6408d8153032e1c2c0588afb150e2c042ff8aea816302c40bb8bb4816302c40bb8a96816302c412c8177176d1c665ec86f90e172d545458b4b16b22b1c05881c28df31be407380e910151be63c680ed0f091b6609287228d2b1a541c0869b866a131a34ac4c709ce07541028125057a365a1b6c04f06d91826022810286eb0134081430780921822004c00906e90bb618381a105d91a1624085f28863068c218816c8cf703b461d42e789ce130c173465788da1534057463b818a38f2316c5011b89173626584c9107515be6c580fe8a8f132c40d442f8b9a0d921d5c3ab085e2b8a14cc64d05310be61c784a485331a5438e8299096e0ef432b429985f20a6400880231b520b4c0fc821700ea1a5217cc2f90db2151c38e863b151e03940d68775196a13dc2b745478c5a19ec2a386850e3a0ef437584bb0e911a5638e86f90de612ec3b5468588960efc2a6462d8c5a1c743268745096e1d22316c64d0c5a1a1439c871d17da1c62342c71d096e022404286c709ca351432bc4c90e150bc60448087010a0bc417a852909d2110a320c3d101d20fba316c71d0c9a190214cc72505321a14316463b85fa063c1b84299853218ec04180871ada151a31dc64d0c761c74320c695096e1a6a14cc725010600840088085053203ec0ba462d810602140ba42998e4a1c741de862d0dd6))) (q (ReplayFast.packedGroup 6 0x1c54686831d018e06f40cb819d03322e2c70f876d040610fc70481f707f215bc5ad87e5096e2b42657c81317da217a64bcc7d04720afc14c80af04a603146844c7d84720afc14c8c770639317e25d8a2a940328045074c3b827a0ab2317c5f3063914c6298862f003130961ed844902de034c22146f983ba1be25b9c0a908d92d9e1868ae8967b13c41ed84ea95d30f1c0574ad7808a091a07cc63d16e503ce07c80f2959f11bc0d184428c7b18f41fd4a9d89ee116463e49b18c860da416b495387b6252a079c0f3005906ee0dd80a28ef30c243bc494b89e2324462f494781a205d2488cb3d1c1d23de18680ae8ebf0f3c0768b6707dd19fe620867e8deb06ec18f45e184c235721a9cc6f18fd0b0618089b5135a243c4a8835313520b0447b8377860a2ab422c815d15390b0618089b5135a243c4a883531352263c2f088b1060a099416089a3136a0c144c7837713360f8432a8c250b1e312437a8c968bc30c1413282c1134609ec488875f0d710d4e4da89ad12a20d4c2f088f793462a1c56745e1860a057467785a10ae2019c6ec899a80cf363c16b80e500cd0d4e4c78acf0bc2268c22382ff0a56136c1a988b1060a140c32a858f1892166c677815b087e115429945e184ca140c0ae83d119de167c47b85e08583140c22c83d1058223de24389b0905b0f446ed8cf886a713242658987195e2112180c35311ee20b41804911899617345a98806905b2264416458187b211342c0482d993e180c2ef85f91892253c488894d099620b4543894b155a11e41818945835a0402488c44d09e2132c634882c8b0316046c7430191ee0d4c1808899860a3132180c35311ee327c30185df0bf6172c2dd8591129e251c32a8899099620b4180894d187625145a9894b0c8310a456b847886030c043d980e90c820fcc4a583470ebe251247bc35312a626bc47b84f10992132c4c4884712171144634406782f6019c0bf48f7935e13f44c885190bf613242c885bb131219544598b53134a125e1e884968d3b0bf434e416d837205b22a3c46115f10d4e488890d06a623dc2a3891091ef24444868353089a13c448684cb18d2206a1a9c8f7120a0d4c64f890b0bf6132426585911206206c71c8ae886a7241447b8c9f0bf6132426585911206206c71c844f06a6222a2a3c90d12162a1c2a3490b9216327c2fc8c490cb62422659c2190bb526564cf845908ba2652311c3051892166c64b84550c46056c00c4cb1889a31a2657c44f06a532765db86b88f13132c3c44ae5835e2b92598cc2907f515762ae8b3087eb331c59f400180020fd2505c00114150216000808497ff00045ff4bf380022fca1f3c00107cd19fe000867e97f700045fd4a238002288a5e4c0011791236e00088da8f0700043c147bd80021ef2599c001166515e60008578966f000459b4aeb80022baa576c00115d92af60008abc914f00044534873800221ca64dc00119bd0cb6000832c819f00040674c878002355a0dfc001037d1c260008708990300046b346578002195a558c001156114fe000853e98ff00046de4c77800238d21adc00106b5064e000819298e7000470b4c6f8002348a636c001193531060008e0284eb000413a4b7380022dca388c0010e211d6e000875a986300046a44c2b800234820f3c00103cd02be00080ae878b00041e2402d800200b2614c0011881309635c89ac93432aec4d04bc181da03a43cc400f81da003a421c4cd10852ce669a844095d31d7c4454ae1935a2b3e2658844958b30a44a74497958a125c05b42e186060b823a2cc31185610945e043618002122c1ce84c704421d141b083e68e8b000425781651af6112c1df8ae88df700046bd83c11a411aae10f8cd90e910ffe1b18ae107fd1aa604e86a9008e12aa33ec277022e2f7a059c44b073a1cfc05984408c57263c6f889ac8c1700041b484af02ce1d121a6c2eb09d50c5639c82eb800234120b6c2d3063905a6225839d1af611041f4816881ef03dc69c405f869a0c5202dc56501f6182c07f400d85d605b2000c63f000218ac1e1800c8003017c02d821500021bea315c05f00b60b2410a400180020b4c15e82c90c561aac35a867c8af7140c18286988a6311246b54061860614c202ec423074100761308c24801b0074030805d001a2ce420c44b3890e12ca135c2d3159d03be17e80f70596329c135837101dd09ae02d805d02ad03be07b857b09d20fec22882cb08120bf413580ef18d9032606484c698db377c635c1b7079530ee264894e92b3256426688349853132c4164b258992132c41742cd8ea2255a077cb2501de0d24166426b84d615ea574c3c10cad236e2778da515610fd627880d507ea2cca070c0e101c51d1e1398d80810b02143a348d39b76234c46d4775942e11645104435811a2b1a19bc22715d107a60f480ed16cd0bd621a833682e31dd417a81709827288450289f30cd228b25ffc50f083a333c274867e925f13ec4974a0b98820ffa33fca0b0cfd2fee2bc83fc859b31041664bf389d60f9e1f483e700592fc617d8be1843e090a17ac16b05e92f7e0b383e901c5181e05c86071a85288e2948d0d063e06dc6ab48d391d211744694a019402288a5edc45908ae26725e4c491092615e25decdc31af52c7e58f8514976f13c466a4af987c2106a2f5cac716aa08a45ac45a78b4e) (q (ReplayFast.packedGroup 6 0x207442b8cef105d261e26484cb103925ae413892d899a2462440c447087d21564278868838b28344b58377125906360c68ce30389213e26589c08423155c108484984120ab2315c3430c55210e1d08e088fe3087411f4251984614f404e8211002b0054102424f84a2093c5f547e9810a30823d7c71d11010bae39c82ea8dff1bfc704473d8992132c42747138432056c5614703998e3092380c85513890bae1758b3c8dff009c0b7428f8ffe0d143f34137826e0a3c54646ef874a0df4334c02b0cd1038e0b180e28dd70f2402046e789921ffa36ec3e7087d1b2624887e905651ade4d989b5096e26ba34ec9ef13be2d8c4f345cd9372132426588488a47173442143438686148c4f9466989223822327c4f30d19189632786248a470d041a289d286870d0c1a289ba870b086c441437189961e4a19ac02908920e7c0b743198dba1ffa17ecd0114310b2617e82c909e614ac66f82990cd1099e2348266862b30ec18e42b38736131a157c46f087d099e0a48c1e843713344eb414997ee1fc45488457141904364a0851681fb0b2454780fd05fa052418c40fd81fa0b2417e84f318ba0c7a07ec10d191603f2086c0fd062a143c133818f0e6a07cc15782c905fa13cc0868a8f0d3a2edc5a9852306060c2468d82b3004a086c1be8384862b0b2417e8d8b06e2337a10dc6ff0d921bbc375821b0e010abe16482fd063e31ac17e82c9062e0c7c0cd81bd014a03f427986b703e61cd40c782670a1e0acc291812305520f641578b33066a0c545ba42b38a1e0acc0e58bff1a660df235bc2c9057510962128ab2826f2d0c09b813516550c663818318852b0c7c5758316851f2a7c54940fd81fa0bf45db8a8f0b6a17ca135c19b061d04b63738d8881fb0bf427982c9025a09ac147829509c6139c01f8c671bbe03f2135c12d04d61c0c547426b829204b617e84f3025a2a3c34e81578336055a0a8c4cd130d04b617e84f30a562a3c34e86b704d606cc181812d079603941bf80af075a0e140a8431998ce0a52165c04d06d5055e62e832e82930b2c17e8149063e0c5c653837115d504b616582fd025a06cc0ab412d85960bf409683188dcf36a464b433b875a0d920abcca702ad09b61bf833a82af09b40ab466985923082148c995133e2f6c4d541518dce1bbc37486690e0104b6148812d02a11c265028a1708ba28b2355c6ab182905260a4831e8d572a9c1c38c188a8f143c08e85468aa703c407a8c80892f16ec24b425583b60952284c25506ba154c0fa8a0a89f72da455b813717a9119627d8508832f065c232400d834200321ccc2fb0d550d3e2258398854f12341a7412d854e04b202cc3dd168d001602c800480af015c39e453b80ae14ea0c9c71303251a8e05c8a9480070e24001418988962ad205dc0bb03110bc617887088d23112c34845a5818e1a8a242cdb118fd102607387ae87bf3224172412b825612141ef840885370994172425796b22d7c5948b4f16aa095c14d85a497370bfc35b4b93835e11ea590c357095528061fd8b210af11c7e5c98a008cef02f4108444582ca0f9422084e90ced0f960b2844284ef0bfc3f241d795a22d6a0b0c27707ca04840b080e28363075c25681b1088a1c7c5cd4bdf84ee2f7a674c07519cf0b4c15d41a58352069420c435385ee0d4a66fcd0d15d60c7a66cc2d30cbd335e7098c7699a303b461c4ccf817e090a666cccd079530966128d389363363c3c589b088cb11942c04ccd8182090a660c03d042132fe0608bd0996b0f64228805f0af2363262cc91f099a20aa581c4f70a5d22de5d588068fcb32fc11f476b85ee1ada07ec0d501f919ee1f2877883df0f7c08a410d83de043208accab03e200b2042c115010915be26688a4832f0f6433d41158fca1daa042c197010a15bc14c835b002632ac6148357116e045462c8cb507f922de0cb80850ade0a6455e835b00520d5c0098cab185235c426f84ab040e2c0c6988449116e106a63ec4ef091637fa581c4ab0e56083425284ab0e56137c713467f86b600a40098cab09de122c33f4aed83da085a0cbc56f010a0a641ad8abd057a354c1e38b67062e31f418e8b03037a06640cb876d01c5251e30d8946916f06a46e8480d916a133440542a5916e133440640858ade021415247798a1e38a2152c299057a2bb46a983cb0be60314051831f0ef208542458d290e0a386c15282ab167a2b8a65ac0d101f6012c65a4cbf97a2090a65ec303189932d614c84ab094e0d8c64040858ade16dc6558299057a2bb41e089910916080415b808517e92f3e5538b5b026e2f3a2dbc35d0b6e2dba1a7c34f0949325e575871493ab066c4c849d1891a2aaa4c8c3c1015d26165f689909087210c4c2487d93a221f2440c881099a27524dcc85f099a26e20afc0cd02bd2e2e26689ca938313344e049d1899a27424a5c08b048515be2b787c985ee0c246f1456f8ade1f243f2c30d053230c23e4c56f0ed70a6415e831d0e17031c0da80ae8adf0a643f2856f15d62a3a2b7cc970fca15bc14c82bd15da0c345b38aeb06fe02bc1e080c503aa08541548203059e044419083850f9115be14c82bd15da0c342b783d90a1e0a6405780c503aa08544a582a908be1c2a2b7c299057a2bb41868aeb015e0c7c06080c503aa14a42b78215040607e4009876b02e91f9664b869d057a) (ReplayFast.packedGroup 6 0xa40b5406183ae13241ea81d700c213f42f0806c80c302fc0eb84c900da245c0ed891b09f22fb42c48bc51226261c12f82630bf22a1c47c8c49122a3544030891e817f02fc0eb84c907ab01b425b81db1756246a05fc1d7099201b40ed86e300da076c48d8987178a2a7c2fd80bf1811075e26483d5096e075a1eac4c907aa01b40ed888d09fa145c2fd84cb1012179430185df0bf2312445f84870942230c45d83df19d22e4c3cd43df917622941a2865b116a2a1c45c43d5899201b40ed81d7096e2f14243884f153e22d42fd85e509420d141e188a4859f012c67280fa84d70e5c213416d8a8e1184128415581da0a0c24f8bb2817f03b4489407184d62392036c2c900da354c05f8155010a05b4477893d09fa09847168071100109ae3fc8629126d05b60aa80850b6213dc0aa808500da354c05f82c900e20f5428c80950e31055605f815502da354c16488ef0f5e0bfc01a823f150e25f451582191432098c3a9815d07bd05b60aa80bf00da354c13589cb02da354c54389c508b2318a0b6c26b1aa602fc42882c9117a01b44e58cfd0bf60b3c38c82d30cbe33f42fc8c49017e05540368d5302da196c3e482390e0226cc2378530859f15b40d780e703b307640c0426b84d60b3a1eac7f911ca1ad449b42cf80da354c05f815519fa133430188770bbe0b3c66c8b930f1d0b3e23a845508b20fd4438426b825a0af42d840bf817e12dc26481d7010a01b403887db0d6a246a0ebc2c9117d02fe0eb826b059e13241b382ff0fbe1ad448f8ba1047e0af405f42cf84d6354c3d7426b99fa17e462481d702aa132c264826b150e0b3c1b3c2d302590b3e5d085db059201b405f82bd006a0b3c32d87d4859f13dc3eb8e2f12ad09ae2648cfd0bf231240aa806d1aa61cf413582d30cbe05b411c89b3185e212a135c4c909ee13c441784490cb621320ebc155059201b439682c919fa17e4264884f189222ec5438a9482ab0554036807185a6197c03883ca832f00d4135415583ae065c15e80850592354c0aa869483af065c15e8d53059e0b2407f81d6859f0b240368197010a23cc2fd856d099222ec3cd88b5109e03a40d78c271741065e1648d53032e0d9c2d882cf078b2b445278ad912490d9e0cb82c91aa60d9c5688a4f099e24921b3cd530d2a176c10c8d530d2a13245b68cfd0bf616442ce80350b01065e164806d1aa616c42fe85190c06177c40e88e517261e8a0aacba1017e176a081c44d032e190c6c680fb00420f12036c67b010a07cc6a987110f921be411c83c302aa01b408183d50a2a277c2e685fb0b761d620aacb0b13821c0c2384103933e0c0c0428c4f0e3901b60dc82bd02aa0d9c232806d02051be66a9867b03e61c4437c885710aa2a3c1ea844d09e21c643b28e2f12b1215642a8d530cf607cc37c8857089a1c441ea84f1099620be26487190eca38bc4174857878626c237cc67b057a02140f98d5301fe1be45688b5c8df319ec0f98711057a021442a80ff17c61be45ae48558cf61c440f9884e8e230af42ed82ff0e2a362437a87108d2b1a5426785cc909f132c264880880e301c410b4759909e133465480ed117919ee6a9875905320f0c1e480af0e3606d433d475982da176c5d083c3173630fc660463d87f618f41fc818501f51cee4648c8f124919ee62689950cf51c6e28986b7097a317a33dc513189a0c0c18d82f7058212f425d887c86c319341b0454f8586153a19ac3db06691196014867a8807100c23242b389220aca02fc3dd00bd18de3ac851c80af00ec02b405b808a016a2d8c5db187e19dc5d045819566311442b89128abb20ac40b86370f290946224855d1a7105b66a9816d04a21ebc48c82e884a3354c12887af05a6313c181871b15d60c741c6c1b7015d09464a085150bf616441648d5304a20e3454982e90e322a3c22a8c451522173439d84c5167d0e366a982c9103905b66a9838d07860b242c0816d0606313c3d74581928214542fd85bb0b22207454985b105d21c0422a845d0b02215240ec7190992261c26586b510110e361e189410592354c40e82d302da1dac180830f03522c2c1c68063057520766a982c91282111c28a85fb0b7616742c885f90f5e16c417484f107b611543b2888102b6207248cc91916521c0422c887696531cf42648459109924662658b290e0116c629185cd0d2a24641f9438d8a2a17ec30085910b620e3448cc7af0b9a0d1448c4b2988b22e2a549c80111de18a449e491992322a4a40ec7af0e3220744ac86231c5e224a40ec4c909962072575c2d3165d14c600c81050a612ade1d08748817f362438a80bf0e212ad615f83090e292ace3da8e390fa12a7e2788cb0952b196c45c49df93be214248cccfd0bf616442e684cd117a195448c4a9390be204c32a8826952318a44134a8f9026133445e4a8d818a0f2a505c2f718de0c5a4f7c701099637aa4efc4c90b9a13345f6881293a70f645fd49c1889a15f43bc49bd89162b8c263496392c6233c5b589e68eff0fcc05b877e93730af438a49b38afa11244d5c3d90a1e04746e847799b1e190c1ec878b0ef203ea35fc2bf0d7d267e0dc873082ab06e408e815492db25b405b895e8c3303b4267c4cf0c3214524cac303020125560768ddb0ca9215e4de857712a902560d780948fab245445c86b50fa915462a88d26903b))))) (q (q (q (ReplayFast.packedGroup 6 0x3540ba425d8dae0612128c5e5020106f60de871f140d07360e682c903f1092e6bf84e70e9108de22c815d0a5a18442ce85cb19760b92104c2d31b1107be2fc80659892196a001c0b90496000a004c55b0b56101c1dc800900c906f638f82fc83772d54551813316fd032e61483fc80ab015406583c3057a04b40de40cb80aa06ec06586eb1aa506ee15e812d0bc1032e15e821500aa032c1048d528197015415e80cb15da0f0c0c2c2bd0379032e06580ff057a1fa402a818503230af41fa8c30830b148415e81ef0556099a09ec52919bd032e15e80cb16b61fa42908b7681970af402a80cb089a080c10b81f11661032e29082bd1a721fa413340b38b0a0a0a02ac0b307860152059c0b301fe0af429080b316b630840428b76816704f415e8055016601cc0c280cb16ce0c5209ec2bd00aa02cc039818501962d9c15e831d027a01bc1018c2900e606143c58dfb0d1210fc38a8bf5057a387c10183bd1085061615e8184819713c40378b310406032c1fd418598ea360a088c6b30f25032e27084a0816702cc5b3805481670af410a82bd00aa02cc0888c11180a2e1c0c880ff170e2a9c14b8e2b16b60a24065823682230af402a8715057a02cc3b682031a1a0c8410b40b3857a343418e83830c3604f40cc812901ba0abc23480b3183e30446028aa717722d6c0ca851f11a602e4126807d006603ac02887ed076e1a72059c2bd1a1a0c740cc812901ba04f41fd4055816601541868c3081670af418e8055036a06ea013c027002607e202ac0b300aa0c3406280ae80ab0af401e8b05180a0c7405a8c6104ba01545c340b3857a2a9c02987c9180a02e412e830d065e36242378c1f0dde044412880b301fe0d945e78b5b0d562f043e341118522147c355811113220614094440d810a313a12ecc0518220c741268dfb04ba0dfc60f85870b1a30640ca840d077230742ac84c517f918ce18187148bfb1f4c3e8875f0f35179617f85e48be31e2c57a45e5999e1f9223cc479192a2aea21ac53d1846085a04dc7930fba03fc5bb809b0869154e6b885530eb917861f181bd86b6004c65583c70f920ef41118b67063a34342f081bd1bf634a44de81630db9178611c8ae882df112c1ce816e87c732ac3e485b10f9217847118cab0b6e122c42140c98a1e13bc3e48d530bca0ce41f1848d0191179663e81148bc307bc155426981da326413445b189160ada155c7c9079616c431780c5055608520f7c05f174a07bc5b745b187b611242458b3d066a0ffc620432183f20c84642458991de03b44fa45818c2e33d22bec15d0ef9060664181808abb03b44fb454d81da2182156c30d024a0ab225fc0830022021c01181870cda07e425f8b448a8f039c3c9453187ea06ee0dd80ae89b3136456f81db048e08fc04582190302355468b44d98b1e16542cd85711a2e060410c894a899f37044584421824a06743b6842085631f9c0d789ec81670e742258d7b0882138427284e90c3602cc15840598f160162258c879035e1e4a081c2c902061de2250c4e509d2244224fc0470b5d126e27f837308b618ca24cc49115550d1e4ec834713f1125e22483db055d11c60b98d0288c3012c0fc444584e22782214cc2300d9109e68f84510af90fd60da8200876736240db827686d70044012836b07650f7e6148a0087ab07e40e68ce086030e6c01641d787c2075a159cc29069909a60ae842882d70bfc1a94093890e12c2030c2c9012612f414c8061092a05ac1de83c1060231bc0c9c21f032505ae04984bd00c212540b582691a160ef41804269812612f40308513092a09a41de86b684d30f54049829900c20f7c15984bd193e17ec30184cb093616442dd85cb0bbe09a4607880687bf0bdc225839d088a26421eac093097a1254159830081270b2404942b3877a0182049c09309e20f7c485806081270f7c04982b28733112c2a68398832f113c1dd8c6909ba0f52049c0611b52024c03082ff1b520d4c0cb842709fa0fd2213c61912510fd60cb85170bf618642ce859113ba258c0ed8cb286a7112c1ce8c8d09b610f46a281a313210ace1ef82ff00c2065c6d485fd112e233c28b85fb07ea228c049c21f17e20acc048809306a50fd62ce8265092e238c64684db09b212bc39f815b04320b921efc42707be01846858451032e12541fa84fd099615743718d9f0932076c0728cd91b1a0c0444284b110d9109e1ef819709962fb443143f5899620aa1efc1970996205a1ccc39d0e920e6427286fa87ab087c6a8809118dd065e164819684d3209440f86411045065e134816b032e018417f83d5176e05ac67e85f9189217ec2dd859d0b220f7c37181db093e176c01a82190aee25b432d865512b90f7e67e85f918920f7c32d861912450f7e5f68920832f018417f83d5176e33f42fc8c49032e231c32d88c4832f018417f8bb7077a0f5467e85f9189217ec2dd85e5032e196c6ea88ac832f0bfc46f88ab090e0d14250877f03b615840cb8dde87ab323426d81d684d3132c0b5806119fa17e462485fb0b2213dc13483d50dc6098432a8c8f093217c407283cd03ae319442d865b10b90f564128bed103e196c685882305db0e746124269877a33f42fc8c490bf616ec40888070cb6203c0eb83cd07b6316c40541d7997235ea0b5c3bf00c30b2403040bf84d2087c6bf8ab705da) (q (ReplayFast.packedGroup 6 0xb1c38242d98c9a0f24057870b05560f0c245844d0dae386a163c64d079202bc24584a5078600042178ae31856068419342ab86161a020b2c2ab0896169c561816513210abe29384dd05e50aae1ce844b0eca136c22583e507821d6a02cccb500b103e617b84ef01f107d607480e7111d0796245874903ca07d4383839f00590a5646a83cd148e2ef447242918056005c0fc42878c7e0a444f4828706de2172148c9ed00c20a3614687c912bd0a364f589ed09f2021428b85fb051a16742c8828710ba098c67981db0bb6086416f8289860626e2143c289124627ac31f89ed00c227a4245828685130b2446387c90a42257c14489ec851b0b244634289810a098c26589e913d613e428b85fb0b22171413e42878592231c25381db0dc612ec4c584cd0b6626da140c44f00d909e60a088ca84ef11fc1e540bb8b8e02ec2c34267959e11a20a4c14900c206f206bc0ff01f6035c1fc424f81a20b2407d423b949614aa109c2c9119107c60428daa83272f043604133826615420bdc3db02dd002e0f8821312fe064c16488f102f624fc517850306060bfc10f823f03b6002a111c2ff18de03045f0419383e2084c0c9897e843706bc23c421383e20dbc1098a1b02f624fc0ae8a2f0a060c1467785a30c2e14ba109c1f114521dec0b586ac83e3220c0f88213047616dc4eb418181ce18a40d781808427084c4fb817b127e098410d8a090ebe09ec6fc85c51451086e66e8a290aba27dc441821b049e28940bd893f145e140c12b8a1b04461164309852c84af122c225839d07c20d8437f424f877e0e12111c3d104c2164c2de8de105022b2c1f8417b8446275c0bd823b899a220a0bdc7c912fe0b24478826304460bfc0bd82bf0d7e0ecc11c8715145e289410c830305be167c2d185930c2e33e467a855d14122a1c4d5417b8f9225fc16488f104c6088c4eb880301ce33e42c785950b3615c42ef817b02b6057450d8a8713ee36d4504850d172628920bdc2e102f5088e16487c912fe23c411182ff0476286c5db89f70aba2dea11dc2230ef605aa111c12919f5032615e83bf019217820bdc17b02fe06b404681011105084e16488f083e3132c51441e795a201845bb4007800e170455d400783b6001a0e4c3d101da07220e8c45b0bea30ba0e7c38306fd06ee3d184c90f3506e627c84b3178906ae2658784832302140304187840a00ac1c04185884611a2094c36f0c9a02ac094867f030904a632680ab057a0f8a081c02d188237da055c19101560b2401180110042009432680fb1b5207e429083c3077e1b1c1b4806d09ca1a6c31884be815702ac18182bd05921f241638b9b037206443268023002207e46c183bf0b4e01b437081870e9e1a3c35040ab8206267c15e82c900aa021c0108089015604a470f84c682070af44cf85310592008c15e87150c9a00440fc80211aea040c31880fb07762d2403681868353153440a41639bba201208fc1a90eb5038e2dd859102a9033e07180ce8233039c0d78e3281c7038c4cb86e9133a04646a98cab03b6047c4838c0f0b1e165c624859b0c0a058c17b829505aa310c4cd41638c5a25241828cef0a66056c0ae84551326122c00c82b6823f038c4cb81191aa607c42d78cab107e1f2415e85210446266c04286528233038c1b7899681c7038c4a48263092a267431689990232266c16084b70a2e34ac26585fb03b620fc15e859d05fe0c5c3cb85da8233132c41f811385aa04b2071c6e901c6266c16a84ed05ee03e666f876481c7018426586d3107d033e16488a88137104c712404f899a230a018c1f503ca00b2000c089091634a46a9800115c60cac01883c3079210bc00c8c9b02c60452018cd291aa62b8c000848b0112125407c8d71078e2f4404d804f1956033c07180d101a62ba40d585e707260e0c6108aa7160a021401840e389c22af457480d5823e038a027cd291aa6013c27780890656122c55e83c71ae206ec2758bf307d210ec0e5823b015e04640cc876902e9026e044848b1aa634a4571832b009e044c0dd809b1a52354c027848b01a906ee453887281ab06ec13a80d4837713bc0f18bf281ab073c13c409b81f234a4089851d1aa6000457183c717a2122c6b8804f065602242778af901aa32ac06783e717e62f7c0ef8873098a34a41e3848b1ae20e4c674825f1aa6076c694833d04ee026c0dd824f03a2079c0738b7701d210546cc88c683cf17ac12b41d1854a1abc07385eb10b1026e04d85fd03a21ee43ce8abf0fdd07461bc84cd0f190356195848b011213bc06a81e706e9044e07c848b1ae234a46a9800103c60e3c1e38ae30112033c36781d115d2084c62981210226251a109c4190356389428885e7083d07460b18ae881f3354c0f180f880070ee400140f9891634a4571842f07b6000400c844901f1000604481d104ce30c41e580c5011207446188d2915c6122c133842f1a720cac0448d53000213d4072863f03a2013c0ed83ab08aa13bc2f9846f18e6104c1438d63051a0bfc1098815003e205a109c283173e165410984b1194a21e2143c0e503b614ac14684cd050e0a0c2c78c490a5a2764527891e850f230c00f88c084cf074412ec08915d107466948ae30872354c02783ab09160bd404484ef033a118c2338e131ae2358c2b1825d03a2107c14382d916e1074628881d1019e) (ReplayFast.packedGroup 6 0x192416b82c905fe2dcc1f18246847f0b2409182730092032c07d41c7841a2122092c125098e021c0168cb50f15049604483008197012402281248093032c0e380491b29081e1d084c6838f032c092c2ff0f59032e09184e70d8e048c13880cb024609c4139802d1b1e09bc19a81c70a1e0f64194841d024a11b20e3c649024609c4139802d05920f642f883290d89048e10385e90922124c28782ff09e236540e38123047e091401680490f5908fe6d0832c838f081c1ec8d950bd2143c17f84f10932071c1ac8da10699081e28782c90bd2124c248820705fe0f642788da10af208fa103c421040d08fe6d0878b16662b5c07d420784e60f642f48ca10246143c39182d705fe117c2618207047d108623281c78246143c1c781c6882f03fc14c863116b9104e2a388148807079c5ad44019be6100c506403f880200fc14442ef98de0bba1fdc5950bbe2e4a1f4c3fb07d10ff667c8c8f103107d60fa86f087f71e2c1be43e987d203fa1b6c36d0e550fd6076889287e31f7446089c71702256a1f4c3d9082d0f9e67980b287cb209c030882887c7020c3048059012d0b5631f81ee854f11c46e941ef83ae1ee43e287c305aa07bc1558d79016507be3df83e50f7e0f8c05587bf05aa07bc2fc8c490f8a1f0c059865b0f7605ac15343e589961e1a1f1c0610f850b563e1808505aa01843df42d58f86354c0ed82d483af1f0c1f187bf1aa6076c0eb82d5810a1eac1648bab0375075e0f785f918920f8c3df87c303ae354c3e284f70a5e0c0c000836f155d07be3e28cfd0f85075e1f187bf0f86122c0eb85b3022612ec3e041d78f8a1f0c67e82d5016607bc0eb87ba85ab0b541f1c2c90f8a1f0c1f18cfd0bf606ec265878705fe038c3db84f119aa0a9a1f1c4b70f810b5615587be8513035c200411382260b240dd83690592044c1118d5303b606ec1448bab0f990a2608982230a4234a416a85570575044e3c480fd03761f3c08987cd07c6018418a8cfd0f6617ec695859d03b60a221f1c4b70f950eee1ce82671af50bae07a80f1066a310417543b59712323a0f2c64d03c9086e074821a81ab0fa406a43ab833610820b5cda902d5065e54f8196873f03043994277818e09da1bcc72906f10e4e16184448703039c6a54369839204a411142db930a26d20e4c2230392354c69481ed155e206c26683a7120507266a9848b1a52076c0f6833d1036133448181651a8224240e4890484470e0407e88af06d214844868261072616542df82db129e03f41c0898d0446148c0b283b513410da64d789ad09ee2b0407e88af06d22434130838107270ed413f4385810a33f21c0c22305b6253c685852284471bcc16d894f006a2fc4023822309ce09d43a4839b197d088e1118d5086d30b6c3e4894e85b70da431f827b05b626bc4d682c1010a34ac58b81db01ca01b41da84511b1a0efc0678d79134d0a262ed82190512345a1b4c2c9115d0d561aa88e706220dbc472806106c30af4096435582260c42193c15d01650c46188863f11cd0c464088327062234a2193c4cb11c90c464088311067a23a427b835d064e331454d4327873a0d845eb4311899a22ea17acaaf06720e820f2c1e5006902ce05983271aa607b41c0883281670bd4042897709f2145c2fd859101660a1c164889d0622076c564431185922274059828706d20c441aa80e312e90c464ab8d530ea102ce164889d0a4225e418880b312ea0e142fd8c0906d214844bc81db077a01b21c2cbc512ed02ce1b4852112f20214164889d164225dc0ed84f901650c46164889d06d21b5418889750aa61b62188c0e506d20c443aa438186d213342e7895686d318fc1b48979050e25344bb84bb0592186444e437988a214221b4c63f12f20b344a682c9113a0da447e84fd12ee12ec28a85fb0b220dd65dd8d5286d318fc4bc8085129a25dc1b4896706fe30da1b4c2cd1aa61b54711846502290c8630c8286859b25d416684cb10650b364ba832112f2018415e82cd0daa36244ea8714864325d42908320864f25d4190c63f00c225e217ec2ff19990bd6290897885e720a440a895510c10bb65bb8b5c85b336a402a42b78bda1efa153c4c90f69074616481bb8f5207440d581bb0f460aac3d0832705b21e6415387a709ee14640f783690f3d0a9e0dd87a305560c9c16c84ef0c42142c153848b0fb21b5c6558ab1056d06ee19083bf064d06ae3d481ab03760aac17e41ab8f361e9c0d587a31aa6133417941d185da07443cd42ed85da0de43d342ed8b32322c3cc81d10f360efc30f879d0f4a0dcc02f837b186a11a40b282ec83a30e8c0e887a1055606ea0e8c7a905ea1e9c64581d10f390bd627b8c7b06ea0bd21bcc1ab0b6e1e8a1bac47508b22a1c3cf43698f4e06ac3d182ab0f420c9c1f087a5097632dc62782e90c060c0c22a85df1af61e6c266847b128a1e1217ecc8b064d0b6664587a703561e8c64f85cf0f360aac3d084ef0c42122c69481ef05b20d2c3cf8c7305fa0bd2195cd9118f10c9e3ce81d10f410c860d58c8b0f4d06ae0d587a900c2021467e85f918921884627830302021c2c3d084c90cb61e6c0b5879e862b1f2403042fd8f4e018447d42f5899a1e12179c1ed0f0901062ab804109550b8616488b085b32eb425342c7891a12a2155c3bf0c9a0f24057870b05560b646a984ef0a56))) (q (ReplayFast.packedGroup 6 0x1b942828aa10b3e076c2c98d531c7204f439381dd150e19ba074c16101d204aa086c0bf021a02c2095c36f1aa634a40ef860f01320b14095812482c302c403080e9017e088c35d84fd02c212ec16240e9877a03a209ec0b1017e0e143b940e9817e02c409e8085070a05f43b980e91aa505f626582bd025a19ba09ec0bf0162018409e8c430d75058628b80b0827b0f1c1558d5317a20dbc0f18d290916071c59a8e0903be04aa077c13d163503a603e808100f613bc1e38bd116362c2456e80010866343a05fc5fb031e03a4164859d017e13c4543844901de1d940cb40ef8b3a02c40b08060817f16742b6817d02fe02fc36685050d0502fe05880610b3a15b403e807f01de19e405f84cb05c60afc319864a81df15b403e80ee82ff0c54058417d80fa01ec3498d590e2d03a62fd85cb016201f404082c902fa05fc3e4806101d21d0a0bec5fb0b3a172c16481cf03b6164403e808103a61f240cb81d50b6a05f436886e5085602ca0e9c0b100c21aec6078692839f172c2ce80b1039e05fc0cb81f300c1065e29a869282ff172c2ce807d010205fc0e98505032d07ce05881cb03ab167417f8161899605820e9c5cb0b3a1b34282817e839f02c418a82f7016201f404087431a8e1c5c0e5cbb700d9063e164818e83370aac2458d730b66114a0c7c18f0bf61f241b782f70b9616442b681c702ca2edc0bf83750335071e24584ef0eca01f403d807f0d52071c19c81cb040e10cc56a41cb898a071e3548d5309160b140ef8d29024a0be4307419b80fa01ec6ac86b0831f17ec2e5856d00fa020403d818f055602cc164867903360bfc372842b0da2198c5d3419b859219e46a986510b96164403e808103b609f426684d30d9610b4557839d0da1063e16485fb031e0aac0bec5fb0b3a14141aa856d00fa01ec03f817d05c606b40d783030e6206ea0c7c59d0b2201f403f82c9031e141414d8672831f0b240c78678832f351c368417f80fa02040bf418f86ea1a9a0bfc6831a8e1a2a087c0ff09e2043a0b0c495016201f403d807f062a1944282864b031e0ae40f98735039a2bdc5d78ccb02090566265822282af0b24352412382ca17fa04ec3a9013903a66a3871681af168c2c040b18c7e02c205fc07d00f635640bf80e9037502c605f866b0162132c155876e817f02c403d807f05fe2a7c39080d70b42048c36f8197043e02fc34684f3055e28d434f81670c1203b452040bf8e1e01f4040807b0e9a351c2e985731ab21a7c05f848b09921dba091c2ff00fa01fc28282e305ca1a7c18182650d860ae418b40d7816201f4040807b0ae217446ac8d470d3e193c3a640b18c7e048c040807d01ae18fc3a680b10e42351c2e9857301df01ec6ac40b18c7e1e0406b80b10c7e055c32280ef0d3e1d3403e8081085611642e985d10b46185428286df0f921b0c281852c82af0b2405880d70c7e1d3434f878100fa020421585d30ae60e0206bc63f01ad04ae162807b00fe055c09584c515dd055e162812500f601fc09ec4c515f904ae25684c508610496040807b0abe2bca06bc0d702470b2434f40d78ec2035c3358781099a132c387876f04ae0ef469487370dfa0cf41ae82c509361c8206bc0d7150e1c8206bc07d00f635642b5859b0a0a1b7c0b2870f099207943b740b18c7e1d82037cd4d187a056c1cb824a807f2df44664015825e005401f82f7062e0c2c197831e807f005417b831706160c7c09782ab0dea31b41df8481078613a4505863d082d0056097803f01560f0c15d86eb079201dc00a820e807f04bc20f803f0252048c09687e900de1bbc610829900aa0494057899118ee0754062862f042a0aa41018461151101be09683bd086a01bc14c805515d20ab409281d3016101be095855700de0a2406b82ec8257085410b81cb03a61184329841316b904961d58200824714a42928d8302ae343201fc12f0dda107c15d813d0aae34a401f80ff0805048609581cf171d03860dd8cf905a9032e0268cad0c160e74348409786d222c2018c64d00621fc4016402185fe13c42958021012e0d641a48d1f08920384065802c81c3025c1fb8449089a008402483490246347c1ec815909c6049457480e10242315a0acc3c7071e2e5c0574125843e2adc0b0812480430b2404b8359024600846d180fb1b1902a60548ae8824b137c6e8812705ce0942070c61d01c1025e16486f70c7e0bfc6988da11b2a025c0258123050a076c072804907b20b5c6508d1f09e203ec0698537078e19641778219098613ac27a812502b20a0c2c785950b36177c0cd81ef0166260456989708337098c16f8303063606b41f88e330992285a0acc35511ea238411b88a0824b01845cf835511de227c11b88dc812f0bfc68f8d950092091c04b856501520c6c01a830e8247048c6ca8d1f1942049417f8da11792274c6e68d31098a14dc12141258056032e24980ca8247158468f8049041216b40cd8bf1061d032e10e82068113108407d40498592048c13882730092032c0928089005a0cc433880fa824b0b2409184e704e209cc02480cb07b2131c043802d024a0ca470e80fa824b032c091827104e6139c2638087005a0b24024812504de143c16b8dcd047e1924175878308be091408e82c3038e1a140ac4245847e048c27384c7010e032c1388273005a143c024826f05d6) (q (ReplayFast.packedGroup 6 0x88c055807d0bf60b2426480cf06aa260c0718bb7050d033e04b811302b2033c5c6845b060625145934159822601240ac82c901fe064c0b1c2bd16b505666d482bf0e2a36240db88f68227025c088822302b202ac18a807d0bf602141648807108e210456280e309922c5c41e883b01ce044c2138d79019d044609481630592125408885c5012e0dbc45b4163812e0b240b1822502e205de24584a5094e13bc0f183ad0eca16c20b8c48b094e076c04b82c9092a04445d5856e82c7125408884fd091635042b782611c5a044c0a8c0fb19cd025e04b87c905c2054448789b50a06058c4d1826102e2263c1e885390b1e19520a8c1510446121c0054171812e05c417d8151193a088a0b8cae102a30dbc422848b012e13bc3b284a5075a054204bc097108a05c41b782c082e3025c422836f012e21140b189b502e226a416488b112a2268c134898f009215f40674171859222c404b884512a2058c4d182ff0d7e2a7c4c784cf105a0efc315409782b205c414b82c9092a025a0b8c95102c6268c48782c1055626a41bb89b482c70b840b1884502e205940a8417182c621140a88177121e05c40be858f191e195460780e504aa263a0bec95102ee243c2cd89b50aee1c4c677417782e2125413d8297012d05c6570816386de088c0b586b882c30184111415f86420d520abc575111105165d5896a8283373c058413d85220db2095c0b3025638cc508412b81ce0d52023c65d008e0cdc57f412599e62eac47f412187ce0d52088c1c9111504366d48cd68217177431440fb85562a32077c2eb1a7102ee0f6886103c613bc05d8d290b621d9426683ad137502ee0f68861099a173c4dd407980f202ea074c0790d45015e03c8056800b01e400240dd80f214ea028c07900a1036e03c85a881b30af400a40d786aa1a5c05940d3945a28841bb897a818f035c68b40c18336358a050cbed13c5027e42d84cb13c5027628b85fb0b2233cc5f6895c80f7132c46e401d80f6287c00e89a5013a18dc50c85990181027604e89e6812716fc195407b814201ec04f887480f701ec042836f00c2286203dc07b17da279a03dc093143200744d2802113fe2d2c62385fb1aa6076c58f89730b2201ea049c01d134a13241de89c8803b00740498b51143d024e06980c710ea024c50e40c78592238c04fc4cb14322fb426689e70b6e2722049c09f0592238c5f689e700920dbc4ff80931431027e16488e30a2624d404f86e30b8a286200ec2c911c61fdc00e8a1f01ce036428d85fb0b2218a467c80c71269036600e8a1f01a712ec50e40c78f9225ca00ec7f7191627fc06389e70592238c290801d1269031e0638a13191627fc3fb82c911c614845728934818f322c29089ff143a0dcc3fb89350216048204fc061143d027604f809d143d030626489c8813b0fac28982c90139027e04f80a18592238a04fcc8b0a422d444ff8935003a1fda04ec9e711c603b456c8a1e808f197454b822b17b9006600c8110808b149c18d4019876e006460e8c0d008e011458c823117ce02745e982c902f22d940688141165902760cc853e808b021c06080af18a6067c5e98bc702e62d940a08045049d011e1128d19180608a41138b1917ce011c16483d48033027c112801914da131453481c30452297404e8a3880330ee41db80e90032183408d825d0749006626084c507720edc07480a117f2034c00c80c681a7130406d40c796022f645fc8bcd02f2031a050c225073d0066050845517f203bc00c839d01b62b9c0698adb01b2067c1498171024d034e5ec8173018f34b42f5401995f62c745ec822518e2034c56d801902562c446948d43024a15142f5856902e6043457380dd018e220400d40ef88aa03bc63880d301f60064095c38f085d04461db8b95044a04445c1412591960a2c6eb4111898a2dfc1148227159a2de404ec0470139036e06d833304b21832086ca390846034c6768adb161a0b740af40fb81162f641148ca101f617ac068827881f729a40bb8bb501a605140bc8bca81df022c5ec82290e7e2bc46968bb502ee17aa074cc33181603a458a8229098a3002074c225013a011c2628be5044e300206dc29f01b6344a069c1270c360a7c39740bf96ee02140f340b181621f74373848b017e02c605887fb059206ec32380d303b603a408882ff06a600d45db87f5100a0b5413487e681d31714069c0d301d216dc3ff40e981a613c42288c6906e1034e16481bb01a60b5413183bd02261f9c0f4833d1a520a3a069c0b10ff620140b281630fea1f243d880d30592303c0dd40d38b1e165462485df155a11dc18181ad0d0102c61df80b0817f1f7426686d70f2502c61558318810334a403fc28b01fe0fdc02580fb01a61e2c1ae84f11a1e07b459b8001155d01f6042851a80f700d40ed828304fa039412f837903ca2a2a03cc07b017e02c403e807f00f2018418a83850dca2a840ab407980f202fc0588c9f0ee501ee03c80b100f601843b9807903b603a416481cf0c2201ec05880610e8602fc67e82c50976088c1e1865b0ead01ee03d80b1017e0e1403c877280f702c405f812a80f303a4058836f1aa601e40428d2903ee315404c82c503be049203cc36f1aa6020403d807f00f2308c077407986de01e4064810c82572f1416240e9816202fc074838505921a9403e807f0f92) (ReplayFast.packedGroup 6 0x31242ef803706aa196c0098a8702d6232445e834108f60fcc0d68ddf15a100e6591889e806f000c17f868d002601841df8a9f117a17bc464402f81360b4200ec22d0aed006e1a28096802700dc00e8013003621bc26689c30996283c3a080c8803b02ac009401b802600bc00d807d0bf2312400e89b906062c0a01bc003008a00f417f803908e6004c017801b00fa17ec2c8801d0592010c469845b006e0dbc4fd852b13b6132422889be808b010c0098bf502b600f401c8473005e006c03e85fb0ada007416488d308b60e0455a87ea8087004c017801b010a0ba400e403d80261f2401e8039005e006c00e80130592010c022858310ca07c45938303035a028a022c039002600bc00d807d0c06177c2fd859d003a0214265896f13f6098c58b8d2b1b2605cc11682e4808701ec4074039808a004c3e4802f003600e403682f513dd00e602880450086004c3e4802f0036007404286c908a200e402b84cb00a625ba02bc02f0036007400980851062014e3438b168073193401c4051802604a40228043005e006c5f6809e808b000c02180130f9200bc00d801d09ee021417f8049013a076c295806d07622e82021c03d0592004c46e84cb06c2203a01ec129002500e663e848b07b211441ff87bc806f116c71c89648067305c5548387183500be29080128037004c164801b05fe00bc35f80d9016100be50882c911c200bc4b880330162039c0d78cf9047a1652019c01b00260b24470802f12e2284400e82ff057e1c546c48239060606b401989e5135627f40638219176e0eca019c0ed09b100be3e480128037004c6f78129142d004e00d80130c7e00bc0198933142e27941308037173a025a01bc34519a100ce017801b00260184050402f8036004c0178061003a24c427b82611c5a1fcc0198a15097633a404b4033803a1b8c67e803703b617ec03685db0b3a342c10c8032806f21c400e86e319fa17ec4f7822d0b3a342c019c57712dd00be00d863f142e00bc31f82ff176e2e62017c63f1bdd006e00d80190c7e0dbc429401b8026006403681db06de2eac70c40198b9e122c1b78d4102ed004e164863f1122238403088dd06de004c00c85cf02ed0066164836f0032203a009c2c9002623441b7880f0ece006626688b880270b24155835506de203c00e845b1b3a024c46285ed1136133468588b880132d344774005859223ba001c009000a29cc001820b0722299454184ed02c229f2004ca7305a60014539800309da13c4279820d007a2ddc00c820b0422149c123852509de13b411d8a3f14862914563849d046221fa002ca73000600140d6814f00122a0c278800300c613bc2798085032227d440088ef127a03ac09d85670c690026541800914e6000c002820d029e13bc27684f109e602140c880130036016c088401b8a4e091c27784ed09e629b451c823107ca1e3c35a88128027000c1068a5c801329cc6268003000a08340a780c3012e319c03b803d002600bc021820b0012050c030801b097600cc52e803714d629345218a61067e015a01bc24d006e298c5198341007100de0e081ff0afe15540c5401b947629c452f8a6703fa294a004c297010a162a002c4f109e6002422a801b008a0ba420a8005006d011601b800900060a640398c2b008900de004845509de2a0c00f871a806713bc27884bd097627c200dca7300322922004ca73001200645248a8314e60064278800309de13b427980bf028e18e200cc00309e213cc0a680fe8013002453980030a4a135c26d80c50c760f2c00c814715062a0420d80850776038a00cc4ef09da13c42798111150500262928482800b01d4001c00507860f1c00180090a4a135c26d8019083a069c32b4019800a0f0c00185271bf61d2c18d4009946200141c78005078e000c53c8a6d1506350c05c82990a9630ac2c685f714e90016518800309de13c4002800914da29e41b28307065210441d18a390596312c5288a4902662972004c113012d001653e8009012d000e5188003012e001453e800987122a0a002c003012e28c40ac80030a4a13bc2788365075e0ca466d836b059628e452481790b4a2962001c00900320ef41c18a731462014c27784f109e62a045368a7514fa02e412681950772036c2a2839515061af4035800300d2001403c812f14ca00cc2038a591c020a8c51e4009950600641e3838314620a6468e8c8714a22a0452c8a7d026a17540048544803328c41c78019003629e454183c70532321c5748183034229b41de852509b610fc638803709ae106c6a185450ab629445408a5914fe295409a83b7056a03a414b818714c9006e53a838f14f22a0c5368a31006e0064540819509ae136c20d83bd07860e0c29284ef09e213cc05c824d0c0e014411283b7027a183452d843d093a06f200cc38f078e29cc518801b003229bc53d8a8514ee02e412685491a85006e1508cd31a3900665188a73078e0f0c0b880190036295a00cca31020e0e0c0ca817d006e29b405c824d064a0064028417d871e29e20b8c38f14f229b454182991a8634742a5824914e904ce118813282970fd4492405b8296016a0b0c4ad0015056653c811387162a0a088c0bf1491038e27784ed0291033e1648054812f18fc088809702c20444164822302260bfc06784c911660b6c5db8988819f044c17f80970222)))) (q (q (ReplayFast.packedGroup 6 0x1e440708cf3007607ec0dc405580c21f2403e8073099602ac27b85f9189208e4213846f02d20154296407389960b2403082bd002a1f2403e86010bae17ec2ce85910bf2021440b88390f2a33e467981db110a01b432f84f9090e38e401d80970dde218c0fd8671096a0dcc436403b80760a5c5f4818d1a9e345c0ad80cd060603742028489095e2fbc1eb801280d710f400940558026381422c8866805f09d4178807b02ce14a40178510806b00d40d9838c806b36a41648035001e01f42fd856d035a144c02a8455011e004c0358caf001211641aa828d01da0762035c07d0bf616ec265806908b2205c5c8886280d301f42fd85bb0b22144c1aa8155051901560d6800f006a02145ab815e806b003c08e850f009219241ec819d1ba203dc4a9842700d9003e674801c800f003c046800717360272007c03512f602341318a21001e02c407383fb04fd003e02a800f002628b450280350afa25ea007c055140a023401a897b00d22a1c00789f280d317fc5108055140a28b46e58a21140a01a449d803512f6112c04685911c7233e44f980e5073a0f6c0bd8b3f0886037c06a846e80d300d44bd8a2d011a0c144a180c70c2208642ce80a715850156034893b006a034c00983e112f628b4182850300aa023403584491a72039404d406b812e023401a897b145a27cc07687630136112c1a1406980aa025c510803512f6023403583e100d2143c01a877101dd01ae1c982bf0ee201ac4d5878303660c343bb406b945a004c510808d006a25ec13489f280d327cc71c87630b2a0d0c2ef8bbc80ab33a408e87710a9e094c03c403580d600d4516801300d202c416488ed00e6288410d89f300aa012449d810b15a501ce0398069859223b401a82f70ee21dac034806508a6024404980948123087c048820900f306cc0574035806a28b4502850105ee17fc0b2809500f2342c0098709060628846ec8c1302e61a62035c16500d500d650287c9127600d4384809f153e27cc2f18b9b0ffd027e0098a2d14420f4c617877d0c22056c2e5826b049500d601a839900d502761df85fe80e70b2400388ec80d70bdc2ff8067843e2f0a02acd0b0bfd001e3ff8007089a0154033807512f5019e00980e719f205742c785950b9215c40338a050e12324a02ac0070ffe039c13d8771145a00d44bd8cf90b1e188c49d816d00a9001e3ff80e713e6001c223803512f633e46da858f0b2a28142cd85710a1a056c6a78d5900d608bc43f4035888e01cc0914007877e1ffc009809d12f627cc07385ff000e00d204ecb8513e5026e1208cf902b6163c2a1843e80d301a404b83bd004217fa034ca2d0eea0e0c034893b0a06026c36d85d880d30f6413786491c3a047467b80691555026e516877508ea2882049c309127628b428182f70bfe024c5db858f0caa27ca04aca2d05ee01e40b280131a1627cc510821b09aa1ffa049cc4905ee059403c87750a59023616488ec8007000c159408180061a3203dc00317e501e60018c5080ef000c09f407580061d92039c0031abd01ae0018c6880d3000c2074065800614aa02dc3551142198446b405791ea098c4c04053820a125a028c4d1173d010e22580128073007424586d7003a00e401ec0031a52354c1d383ad0eca2aba01cc01d0916193401c82ab0592354c01e87e1085e34640f68c231c360bdc66b831b19e205d201ecd29003900e600e836f003a16dc00e82ab0796029401c862f01f2332201cc01d055605442f98e131aa6076c1648039008600f40dd8897012a310a021ccbd003e2a7418d80010d0211540098529167100f65d58c588073354c0ed849f05560d5401c87fd139e21ec073808d01022b1a01ccabf197a1a040594037816e01942dc401d81fa00dc021801d00c20f1200ec043006e00740308050803b000c029844d007a004c0308043007200dc64f85fb0bf216442ce85c300ae293c60780e51b1e1d9400e8b3b08ba0ada00ec869003a25a202bc59100c2000c226876508122e8a029c0fd00c200dc021803d0026014c2fd859100e2018402985f91892196c0284053993e1c92021c04300a600f61ed8739007a017c65080cb1a71014e02180fd00c200f401b805300ae059402d85970c0a327c5a6405b9746055c2f6858880af1154021803d02ca0112029c0fd00c200dc492814b15b10116225839d02d211040d08aea8087018401b804300ae2d34029804480af0efc01e4043807a0efc01e8451006e010c6c68d0b01ca0184527893d081623fa021c061002600f401b892f1a16010c49e88ff0afa24aa021c1bd0026293c28c85fb0c06172c2ef804319260a9c1934043940e17b44b4403d80da076c0308039028a00da01cc0370072010c03681db00c200f403681db00c2327c2fd8591177e303c49b8925150e014e54e80128087018401c803701fa0d9c0288c9f008617ec2c8807080a324f435a880080872a7400982ff150e01845688b4d193e17ec2c885bb0e762aec0218012808b018449b8675050d010e0018c8c807b2eac49e403980060bfc295828103b62a7c01b8061177e2eac4924037800603f40308037102623bc4498097007a23ac25d84cd117a113c3b28038807b204c1aa88ef11d612ec65b85f91892133445e803d0cb6004a01ec165007100de07e806111de025c17f88eb196e17ec2fc86030b76) (q (ReplayFast.packedGroup 6 0x640024035818a0102013c26304c2009a019c2ab0109003617f80350102004c0118033012e0dbc0028da9077e2f0c1e4808706ca02bc0da831b001a047c262800b09721d1201ac03301fa0d9c04f8015057a008c17f836f044a020c07f8b5900ca00d419d8b60806b03f407f8083013e025c0028087068a112c030828700aa0234009803f191e04c409c8109168206042ca815b0626022c05a85df086e2b4c12d402386c20bfc2da8023006600d417f8bb71c26087c187403580660bfc5db82fc804736a40808c77020200cc0118d0b0219008e01981010366027c0d68a87002603f41b78035014a008c08c8066804700ec08c8022807711642bd403581fa01a416680270c5216542ef8ad3007500ce16480350e2a00cc5d080b105fe01941d880bd057a330a01ac0a9016236a447b8c3f00662e8417f8065076219da019c0b103b6087c10c836f000a0ef40968367057a00f45438083006a00cc264806e80670a0c2c784c90b3601c42bb8032806b008c02b8095014600d201ec0b10432087c0ed836f078604b415e8045077a001400984c9007901160598045006e0c1406b40a5814a0d52058c0a905fe0ef43f240a99b5202a201ec03d00e20ddc019405980560162056c4cb0009001e2648005800a001a02dc00500b5015e0028056815700140e240a7800a02ea052c0050255028e002814081430014209409f800a02c204ec005080100fe002803e813700141794099800a06a2005c005001502560028346812700142584091800a151a047c0050a99023600282b0810f00143154085800a17fa041c00516ed01f6002882080f7001469f4079800a280a039c005137501c6002891c80df0014460406d800a2732034c0051141019e002889480c300144664055800a249a029c00510c101460028878809f00144434047800a19b2022c005127100f600289d8807700144c04039800a283201bc005144d00d600289f8806700144ad402f800a20da013c0051201008e00288f4803f0014414401d800a21aa008c0051029003e25c809680130f6c0094005801e001417b80090f9200e433180c0801f00143e4803919d200140048d0b05ee019c00280091a1601b416482cf001e0b2400280091a161f2401c806d05220bdc0e681f9090a008c1858ae8801f002400287c90072342c007851300da32441ac8d950292007c3d7400f800a1f241e18038800b00bc009800907b6004400e800f00fa17ec2ce82bd0592144c00a8005069e06242578d7b06be056c69e81a308de06fc21381d70606189c0dd400580760b2400782bd002a004400e8005001201b438c8291004e324411c8d390f7a014a017c01d001e0af400282c9006e14f400a803b0852108c03e85f91892002401a83bd012e00bc21381bd08d20dfc04c8032806f108c00e800f00fa17ec2e582bd000a00241648035006e005401d878f106a21dc11c8661135621a201bc037007704a400740378592003c15e80150846007403e85f91892002401a802f047226ac0de8469180e08d4583402f806a1fe432d88008023003c15e800500120b2401a8023010e004404186250e5207e40238664803b02ac007c009007235cc2898035000a01a4007892d07c9003e01a800500d2256403488990f5d0016004800500d201b40ed803506de0b240078039004224bc54f85190bf62a1c2c885cb002606f40388125003e00ea007c005001200e4376806905a601b40f081eb07be360c68681b3061d001600281db05fe072c0044005801e2e6c094807d0bf616440048049059200d4090802f19e6235400e8004805f003c0948009009200d44b4897d003b2e341818560801f002402482c905b10026004836f001d002601a801d005e0b2407f800915a2327c2fd8037077a01b40ed8050806f058c01c401d86ce003e007801d1aa6076c5d5802e803b0074094800e803b003c01b881f099a0114489400f801e007401b83bd0b99003e01a803710be27d40078961005e021415e8d2b04663012007c037006a003c3e48924801f0a5c0178261006e00d44fa84f71c5a003c3f14037806e03b4017403795b200be1648035007a13dc0178213006e204c02781bb15a22a946b48013193e13342fd88bd0b76150414a83ee809f00f40178035042600dc1648813009e007403e8603099a22f4055835500c210346168013060623541f081650e8e05ba027c02f006a00dc1648813099a0ef445e4037807a327c01782c90c06177c1b0801d077a0f0c674806f06a900be1b7812900720b241558355008a01b40f1848b0fb2193401e84f70a2634a41ad834b067a20340568c9f006e17ec2fc82a5002616ec6248b0f07e60fb402a88db01ca134c0b38e250cfa00bc08381f506060a7201ec2c9006a001424586d7102e00f4027406f972606aa034c3bd0071018664f86030bbe17ec2e585bb0c810156557800180020c0c29740458b9e00e201ac06106c200d201dc8d900de228c33088d8806b1254030808500fa17e4624807305920af43e48015099602ac01d81d1062208e426488090cb6004c6278045060611bc01a831c8077018403e807301560af416486030bbe021401d8069189e0c0c18e81ad08f500ee030807d0bf61f242c8803b00da2ec4592403b80aa018403e85fb00e6132c16482bd002a1f2427b85f90b3a1644042851303de) (ReplayFast.packedGroup 5 0x5600d800d010a0b2401d801500e6122c6a984a503b60cf4333401b801a00b41de8021000a132c029801b00620b2401d8099187100c6131806a805b0ef4010800509960034029802f0036006400e83cf01fa1f2404d402189160b2425384a50076076c01f833d0d5d00660358011003209ec04286251aa6122c07c81db007e1294169833d0106199a00cc06b0022008400c808e80430044010801900a5008617b8065008601ac3e483b5003e018c00c8070802b03b40394011859200b401e8c8b0042004400a800d1a160f04235837d015e06945754015802a322c04f802d000a00440068d0b077e132c01d809100a20fec1fe402d802a322c0344015802a365400a8d8d00422ea46c78e230022322c02280fb06fa00b40a98277083100b601080151b1e388c1b18d8d00aa00446458ba9008a011c2518529022e0174326802d00622aba023c4a706fa2744589811b00b1011607d809f00aa388c70980070d0a017402c8045026e049c036401599160f640238d530092027c1fc807f002901260238d3106a203c43b38d5306de189408a4047804200441fb8047009212a416384df091e334c2bc80f307d1012602380d107ee004402584a519a63202023c02113a20fdc25240219ae6322c1de8021010900462908011008e19c402483570c1d0126023864905ae34c402a823900b1011e020809e80230b24651801108a2011a008cca30021011e02480848023011c0084041857a0052008cd8d00820b5c03a8049015a03940088093005e38cc042804d00260c8c02b8d10808f00146c6850f009234c4078811d0ce203d415f83290996011c081402d805a088402e84c6809b004c02640338c7e003431f83bf006501be00284cb003d01ae164803a809b0134035406d9572109454c40698046021202dc05500d500e604e805b004e14e41e9800f815601e2003c63f007201a400783bd06ae001c036400f80d218fc01c800f06ba01b41b784cd00a101a631f803900d2003c1ae836f001e1b3c164800b18aa0a64655806f099a00446a98cd7079604a410280c50576007c0a8807f0126028403d81b080df003c65586cf0592002c62a829900de354c66b83cb0252081406280710576054403f809f0362039c0d7807b82b604c2034c63f06ae019e033863f0045019e1de808480c7133400f4039878600e45a8803908fa0b2422682ab077e18f201cc2ab001f002c0078004806f01ec01b8457007101861b9809680b3108c2364013873a004a02bc467002501562248012809b0f84009404580c613ea020c04d011100fe31f80a6807b009402c40158592005201dc00d0022133403780198996))) (q (ReplayFast.packedGroup 3 0x40088023001a027c01980410a220214710848b094a00d408780070be613ea006c00d02520542006c0690001000e00182d300020f74012802b001a288c500400d801a124400083dd002209b4000800d002e1f240118668802f00041a8805f001a124416480110a22006403b4003801a124400b8029004a00ac16480010022033c02f851100061c343a485f106a2021200cc74901090036006839b0672021200ac00900b50006164800d002a1334029803b0132000400c801d146e1f2400f4001801a0054266801b010a00ec029802f1c72163c6248d53003600340428aaf0036003400a84cd009e002c27f80010109) (q (ReplayFast.packedGroup 2 0x2c0048037030a003414b82bd18360184265807c801b0b2401d8001000e008c6858009001a002c0308011030a00dc2db82c900060dec00982d3183500360008011001d0026228801100120032009c027000a121c00084510022027c073827f00de163c2e4850700720f34006c01304ce004c00a40078592) (ReplayFast.packedGroup 0 0x31f8001000635cc03340038066001c0008023002216dc002800306f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21365 : (runProg 6 (evenMask 217) (s21365,get4 s21365 0) p21365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h96 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120) u128 128)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have good : Claims4 f s21365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4893 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z5796,Z943,Z943⟩,⟨(R Z2188 u108 108),(R (R Z7669 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3862⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5302 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6690 u44 44) u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u104 Z2495 104),Z4274⟩,⟨⟨Z490,Z5429,Z490,Z490⟩,⟨(R u126 Z1544 126),(R (R (R Z6988 u44 44) u88 88) u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z3030 57),(R Z4512 u127 127)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5586 u127 127),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R Z7238 u28 28) u88 88),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,Z3503,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5213,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z5841,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2241,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z2241,Z2241⟩,Z3988⟩,⟨⟨(R u7 Z315 7),Z5338,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,(R (R Z6814 u44 44) u108 108),Z1373,Z1373⟩,(R Z2584 u58 58),Z4308⟩,⟨⟨Z532,Z5465,Z532,Z532⟩,⟨(R u1 Z1663 1),Z7038,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3120 u108 108) u128 128),Z4583⟩,⟨⟨(R u71 Z745 71),Z5681,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1919 u103 103),Z7300,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3595,Z4792⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5251,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6122,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R Z2345 u125 125),(R Z4032 u115 115)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5371,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u96 Z1427 96),Z6889,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u119 (R u117 Z2757 117) 119),Z4362⟩,⟨⟨Z575,(R (R Z5502 u115 115) u127 127),Z575,Z575⟩,⟨Z1723,(R (R Z7078 u44 44) u108 108),Z1723,Z1723⟩,Z3339,Z4624⟩,⟨⟨(R u1 Z814 1),Z5719,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z7375 u116 116),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3715,(R Z4821 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5275,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6406 u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2428,Z4226⟩,⟨⟨(R u65 Z431 65),Z5395,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6934,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2956 121),Z4416⟩,⟨⟨Z637,Z5545,Z637,Z637⟩,⟨Z1757,(R (R Z7148 u44 44) u108 108),Z1757,Z1757⟩,Z3428,Z4667⟩,⟨⟨(R u84 Z891 84),Z5761,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2121 121),(R (R Z7520 u88 88) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3763,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5197,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R Z5809 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2210 u44 44),(R (R (R Z7695 u28 28) u88 88) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3868⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5313,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1326,(R Z6738 u28 28),Z1326,Z1326⟩,(R u57 Z2515 57),Z4282⟩,⟨⟨Z499,Z5446,Z499,Z499⟩,⟨(R u96 Z1580 96),(R (R Z6999 u28 28) u116 116),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z3034 57),(R Z4535 u115 115)⟩,⟨⟨(R u7 Z713 7),(R Z5662 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,(R (R Z7255 u28 28) u116 116),Z1828,Z1828⟩,Z3546,Z4772⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5855 u115 115),Z1079,Z1079⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7799 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3996⟩,⟨⟨(R u71 Z320 71),Z5354,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,(R Z6845 u28 28),Z1384,Z1384⟩,(R Z2611 u118 118),Z4316⟩,⟨⟨Z541,(R Z5472 u127 127),Z541,Z541⟩,⟨(R u65 Z1689 65),(R (R Z7049 u44 44) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3209 126),Z4590⟩,⟨⟨(R u71 Z751 71),Z5691,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1954 104),Z7320,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3620,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z6154 u44 44) u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2380 126),(R Z4046 u127 127)⟩,⟨⟨Z387,Z5376,Z387,Z387⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6901,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u62 (R u54 Z2789 54) 62),Z4376⟩,⟨⟨Z583,Z5523,Z583,Z583⟩,⟨Z1740,(R Z7085 u28 28),Z1740,Z1740⟩,Z3353,(R Z4632 u115 115)⟩,⟨⟨(R u1 Z827 1),(R Z5731 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z7392 u44 44) u108 108),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3733,Z4843⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5279,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1268 121),(R (R Z6478 u44 44) u108 108),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2448 u103 103) u127 127),(R Z4235 u115 115)⟩,⟨⟨(R u14 Z453 14),(R Z5402 u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1481,(R Z6949 u28 28),Z1481,Z1481⟩,(R u121 Z2963 121),Z4480⟩,⟨⟨(R Z646 u78 78),Z5553,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1761,(R (R (R Z7168 u44 44) u108 108) u116 116),Z1761,Z1761⟩,Z3441,(R Z4675 u115 115)⟩,⟨⟨(R u84 Z901 84),Z5768,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u121 Z2128 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3800,(R Z4867 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5201,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5821,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2233,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2233,Z2233⟩,Z3882⟩,⟨⟨Z289,Z5319,Z289,Z289⟩,⟨Z1337,(R (R Z6760 u44 44) u108 108),Z1337,Z1337⟩,(R u121 (R u117 Z2550 117) 121),Z4290⟩,⟨⟨Z518,(R Z5453 u127 127),Z518,Z518⟩,⟨(R u96 Z1633 96),(R (R Z7012 u44 44) u108 108),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R (R Z3069 u115 115) u127 127),Z4548⟩,⟨⟨(R u7 Z722 7),(R Z5671 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1851 104),Z7275,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3564,(R Z4779 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z6014 u44 44) u108 108),Z1088,Z1088⟩,⟨Z2325,(R Z7815 u116 116),Z2325,Z2325⟩,Z4012⟩,⟨⟨(R u7 Z335 7),Z5361,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R (R Z6870 u44 44) u108 108),Z1390,Z1390⟩,(R Z2634 u55 55),Z4331⟩,⟨⟨Z547,Z5482,Z547,Z547⟩,⟨(R u65 Z1698 65),(R Z7057 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3234 u61 61) u64 64),(R Z4602 u115 115)⟩,⟨⟨(R Z783 u32 32),(R Z5700 u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 Z1965 104),Z7334,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3656,Z4811⟩⟩,⟨⟨⟨Z88,Z5262,Z88,Z88⟩,⟨(R u7 Z1143 7),(R (R Z6218 u44 44) u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2391 126),Z4199⟩,⟨⟨(R u65 Z415 65),Z5382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1436,Z6918,Z1436,Z1436⟩,(R u57 Z2941 57),Z4391⟩,⟨⟨Z593,Z5530,Z593,Z593⟩,⟨Z1746,(R Z7107 u88 88),Z1746,Z1746⟩,Z3375,(R Z4646 u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5738 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2089 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3739,Z4849⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5286,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1276 121),(R (R Z6526 u88 88) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2453 u103 103) u127 127),Z4254⟩,⟨⟨Z470,(R Z5410 u115 115),Z470,Z470⟩,⟨(R Z1497 u125 125),Z6964,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 (R u121 Z2997 121) 126),Z4490⟩,⟨⟨Z651,Z5564,Z651,Z651⟩,⟨Z1770,(R (R Z7184 u44 44) u108 108),Z1770,Z1770⟩,Z3456,Z4688⟩,⟨⟨(R u84 Z906 84),(R Z5774 u115 115),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7615,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3835,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5208,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5827 u127 127),Z1023,Z1023⟩,⟨(R Z2237 u108 108),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3939⟩,⟨⟨Z296,Z5328,Z296,Z296⟩,⟨Z1355,(R Z6777 u116 116),Z1355,Z1355⟩,(R u54 Z2567 54),(R Z4295 u115 115)⟩,⟨⟨Z525,Z5458,Z525,Z525⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z7023 u44 44) u108 108),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4568⟩,⟨⟨(R u71 Z736 71),(R Z5675 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,(R (R (R Z7288 u44 44) u108 108) u116 116),Z1902,Z1902⟩,Z3579,Z4787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5234 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z6086 u44 44) u108 108),Z1107,Z1107⟩,⟨Z2336,(R (R (R Z7838 u44 44) u108 108) u116 116),Z2336,Z2336⟩,Z4026⟩,⟨⟨(R u7 Z340 7),Z5365,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1421 96),(R Z6881 u116 116),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2669,Z4346⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5492,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z7070,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3323,Z4616⟩,⟨⟨(R u96 Z803 96),Z5711,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1995 7),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3707,Z4817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5268,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z6334 u44 44) u108 108),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2404,Z4210⟩,⟨⟨(R u65 Z424 65),(R Z5389 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1440 84),Z6925,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u121 Z2951 121),Z4400⟩,⟨⟨(R Z597 u108 108),Z5536,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1753,(R (R (R Z7124 u44 44) u88 88) u108 108),Z1753,Z1753⟩,Z3388,(R Z4654 u115 115)⟩,⟨⟨(R u65 Z856 65),(R Z5752 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),(R (R Z7508 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3758,Z4853⟩⟩,⟨⟨⟨Z194,Z5296,Z194,Z194⟩,⟨Z1282,(R (R Z6614 u44 44) u108 108),Z1282,Z1282⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4259⟩,⟨⟨Z486,Z5420,Z486,Z486⟩,⟨(R u126 Z1533 126),Z6975,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z3020 57),(R Z4496 u115 115)⟩,⟨⟨(R u14 Z663 14),Z5570,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1793,(R (R Z7211 u44 44) u108 108),Z1793,Z1793⟩,Z3473,(R Z4703 u115 115)⟩,⟨⟨Z915,(R Z5788 u127 127),Z915,Z915⟩,⟨(R Z2183 u108 108),(R (R (R Z7639 u44 44) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3858,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4896 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5800,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2189,(R (R Z7674 u44 44) u108 108),Z2189,Z2189⟩,Z3863⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5305 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2503 u108 108) u128 128),Z4275⟩,⟨⟨(R Z491 u78 78),Z5443,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1553,(R (R Z6990 u88 88) u116 116),Z1553,Z1553⟩,(R u57 Z3031 57),Z4530⟩,⟨⟨Z705,Z5656,Z705,Z705⟩,⟨Z1818,(R (R (R Z7244 u44 44) u88 88) u108 108),Z1818,Z1818⟩,Z3505,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5214,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),(R Z5842 u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2295,(R (R Z7772 u44 44) u108 108),Z2295,Z2295⟩,Z3990⟩,⟨⟨(R u7 Z317 7),(R Z5339 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R (R Z6825 u44 44) u108 108),Z1375,Z1375⟩,Z2596,(R Z4310 u127 127)⟩,⟨⟨Z535,Z5466,Z535,Z535⟩,⟨(R u1 Z1666 1),Z7041,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),Z4584⟩,⟨⟨(R u71 Z746 71),Z5685,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,(R (R Z7303 u44 44) u108 108),Z1924,Z1924⟩,Z3596,Z4793⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6126 u88 88),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R Z2346 u125 125),Z4042⟩,⟨⟨(R u71 Z365 71),(R Z5372 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1428 84),Z6892,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u119 (R u117 Z2758 117) 119),Z4363⟩,⟨⟨Z577,(R Z5508 u127 127),Z577,Z577⟩,⟨Z1724,(R Z7080 u116 116),Z1724,Z1724⟩,Z3341,Z4627⟩,⟨⟨(R u1 Z817 1),Z5725,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7377,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3716,Z4824⟩⟩,⟨⟨⟨Z141,(R Z5276 u127 127),Z141,Z141⟩,⟨(R u57 Z1242 57),Z6418,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2431,Z4230⟩,⟨⟨Z436,(R Z5396 u127 127),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u61 61),Z6937,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2957 121),(R Z4418 u127 127)⟩,⟨⟨Z638,(R Z5550 u127 127),Z638,Z638⟩,⟨Z1758,(R (R Z7154 u44 44) u108 108),Z1758,Z1758⟩,Z3430,(R Z4670 u127 127)⟩,⟨⟨(R u84 Z894 84),Z5762,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2123 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3764,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5198,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),(R (R Z5810 u115 115) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2212 u44 44),(R (R (R Z7714 u44 44) u88 88) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3875⟩,⟨⟨Z247,Z5315,Z247,Z247⟩,⟨Z1328,(R (R Z6744 u44 44) u108 108),Z1328,Z1328⟩,(R u121 (R u117 Z2538 117) 121),Z4283⟩,⟨⟨Z503,Z5447,Z503,Z503⟩,⟨(R u96 Z1582 96),Z7001,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u121 Z3047 121),(R Z4536 u115 115)⟩,⟨⟨(R u7 Z714 7),Z5665,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1834,Z7258,Z1834,Z1834⟩,Z3547,Z4773⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5221 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5856 u115 115) u127 127),Z1082,Z1082⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7806 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z4002⟩,⟨⟨(R u71 Z324 71),Z5355,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1385,(R (R Z6852 u44 44) u108 108),Z1385,Z1385⟩,(R (R Z2612 u116 116) u118 118),Z4322⟩,⟨⟨Z543,Z5475,Z543,Z543⟩,⟨(R u65 Z1692 65),(R Z7051 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4592⟩,⟨⟨Z754,(R Z5692 u127 127),Z754,Z754⟩,⟨Z1955,Z7325,Z1955,Z1955⟩,Z3642,Z4799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5259,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z6162 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2382 126),Z4191⟩,⟨⟨(R u1 Z389 1),(R Z5377 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1432 96),Z6910,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u62 (R u54 Z2790 54) 62),Z4379⟩,⟨⟨Z584,Z5524,Z584,Z584⟩,⟨Z1741,(R (R Z7091 u44 44) u108 108),Z1741,Z1741⟩,Z3357,Z4642⟩,⟨⟨(R u65 Z840 65),Z5732,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z7430 u44 44) u108 108),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,Z3735,(R Z4844 u115 115)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5283,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1270 121),(R Z6502 u88 88),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2449 u103 103),Z4247⟩,⟨⟨Z456,(R Z5403 u115 115),Z456,Z456⟩,⟨Z1487,(R (R Z6955 u44 44) u108 108),Z1487,Z1487⟩,(R (R u121 Z2964 121) u125 125),Z4484⟩,⟨⟨(R Z647 u78 78),Z5557,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1762,Z7176,Z1762,Z1762⟩,Z3451,(R Z4676 u115 115)⟩,⟨⟨(R u84 Z902 84),(R Z5769 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2136,(R (R Z7601 u44 44) u108 108),Z2136,Z2136⟩,Z3823,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5822 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2234,(R Z7738 u28 28),Z2234,Z2234⟩,Z3883⟩,⟨⟨Z292,Z5321,Z292,Z292⟩,⟨Z1339,(R Z6762 u116 116),Z1339,Z1339⟩,(R u121 (R u117 Z2551 117) 121),Z4291⟩,⟨⟨Z520,Z5454,Z520,Z520⟩,⟨(R u96 Z1638 96),Z7016,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z3071,Z4554⟩,⟨⟨(R u7 Z723 7),Z5672,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1857 104),(R Z7276 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3566,Z4782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5228,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u54 Z1089 54),Z6050,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2330,(R (R Z7819 u44 44) u108 108),Z2330,Z2330⟩,Z4014⟩,⟨⟨(R u7 Z336 7),(R Z5362 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z6872 u116 116),Z1391,Z1391⟩,(R Z2635 u55 55),Z4334⟩,⟨⟨Z548,Z5486,Z548,Z548⟩,⟨(R u65 Z1700 65),Z7061,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z3237 u55 55) u61 61),(R Z4603 u115 115)⟩,⟨⟨(R u96 Z790 96),(R (R Z5701 u115 115) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1975 u118 118),Z7336,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3672,Z4814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5263 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6226 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2396 u78 78),Z4200⟩,⟨⟨(R u65 Z418 65),Z5383,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6919,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R u57 Z2947 57),Z4394⟩,⟨⟨(R Z594 u108 108),(R Z5531 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1749,Z7109,Z1749,Z1749⟩,Z3382,(R Z4648 u127 127)⟩,⟨⟨(R u65 Z849 65),Z5741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2095 57),(R (R Z7475 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3741,Z4850⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5290,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1277 121),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2454,Z4255⟩,⟨⟨Z476,(R (R Z5411 u115 115) u127 127),Z476,Z476⟩,⟨(R Z1498 u125 125),Z6965,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 (R u121 Z2998 121) 126),Z4492⟩,⟨⟨(R u14 Z653 14),(R Z5565 u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1773,(R Z7192 u28 28),Z1773,Z1773⟩,Z3458,(R Z4691 u127 127)⟩,⟨⟨Z908,Z5777,Z908,Z908⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7627 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3837,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5210,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u53 53),(R Z5830 u115 115),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2238 u108 108),(R Z7751 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3967⟩,⟨⟨(R Z297 u78 78),Z5332,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1358,(R Z6783 u28 28),Z1358,Z1358⟩,(R u54 Z2573 54),(R Z4296 u115 115)⟩,⟨⟨Z526,(R Z5459 u115 115),Z526,Z526⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z7025 u116 116),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4570 u115 115)⟩,⟨⟨(R u71 Z739 71),Z5678,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u117 Z1903 117),Z7294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3589,Z4788⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5247,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R Z6094 u116 116),Z1110,Z1110⟩,⟨Z2339,(R (R (R Z7849 u44 44) u108 108) u116 116),Z2339,Z2339⟩,Z4028⟩,⟨⟨(R u7 Z342 7),Z5366,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1422 84),Z6884,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2674,Z4347⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5497,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1706,(R Z7072 u28 28),Z1706,Z1706⟩,Z3325,(R Z4618 u127 127)⟩,⟨⟨(R u96 Z804 96),Z5715,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u104 Z2067 104),(R Z7359 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3708,Z4818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5269,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6378,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2407,Z4212⟩,⟨⟨(R u65 Z427 65),Z5390,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z6928 u44 44) u108 108),Z1447,Z1447⟩,(R u121 Z2952 121),(R Z4403 u115 115)⟩,⟨⟨Z599,Z5540,Z599,Z599⟩,⟨Z1754,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1754,Z1754⟩,Z3422,(R Z4655 u115 115)⟩,⟨⟨Z864,Z5753,Z864,Z864⟩,⟨(R u121 Z2115 121),(R Z7510 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3759,(R Z4854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5297 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,Z6618,Z1288,Z1288⟩,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z4260⟩,⟨⟨(R Z487 u78 78),Z5421,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u126 Z1535 126),(R (R Z6978 u44 44) u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z3021 57),Z4506⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5575,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1813 u103 103),(R (R Z7223 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3489,(R Z4704 u115 115)⟩,⟨⟨Z917,Z5790,Z917,Z917⟩,⟨(R Z2185 u108 108),(R (R Z7641 u88 88) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3859,Z4887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4903 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z969 u87 87) u115 115),Z5805,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z2204,(R (R (R (R Z7693 u28 28) u44 44) u88 88) u108 108),Z2204,Z2204⟩,Z3864⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5306 u115 115) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1322,(R Z6702 u116 116),Z1322,Z1322⟩,Z2507,Z4276⟩,⟨⟨(R Z492 u78 78),Z5444,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1566,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1566,Z1566⟩,(R u57 Z3032 57),Z4532⟩,⟨⟨(R u7 Z707 7),Z5657,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,(R Z7250 u28 28),Z1821,Z1821⟩,Z3519,Z4768⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5845 u115 115),Z1076,Z1076⟩,⟨Z2310,(R (R Z7778 u44 44) u108 108),Z2310,Z2310⟩,Z3992⟩,⟨⟨(R u71 Z318 71),Z5352,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R (R (R Z6835 u44 44) u88 88) u108 108),Z1378,Z1378⟩,(R (R Z2607 u116 116) u118 118),(R Z4311 u127 127)⟩,⟨⟨Z538,Z5467,Z538,Z538⟩,⟨(R u1 Z1672 1),(R Z7043 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3205 126),(R Z4586 u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5686 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1946 u40 40) u46 46),Z7308,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3606,(R Z4794 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5256,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),Z6138,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2347 u125 125),Z4043⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5374,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1429 84),Z6894,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u119 (R u117 Z2761 117) 119),Z4364⟩,⟨⟨Z578,Z5521,Z578,Z578⟩,⟨Z1726,Z7083,Z1726,Z1726⟩,Z3351,Z4628⟩,⟨⟨(R u1 Z823 1),Z5726,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2074 104),(R (R Z7379 u44 44) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3719,(R Z4825 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5277,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1248 57),(R (R Z6434 u44 44) u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2434,Z4232⟩,⟨⟨Z440,Z5397,Z440,Z440⟩,⟨(R (R Z1472 u30 30) u61 61),Z6939,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2961 121),(R Z4419 u127 127)⟩,⟨⟨Z641,Z5551,Z641,Z641⟩,⟨Z1759,(R (R Z7159 u44 44) u108 108),Z1759,Z1759⟩,Z3433,(R Z4672 u127 127)⟩,⟨⟨Z897,Z5766,Z897,Z897⟩,⟨(R u121 Z2125 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3776,(R Z4863 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5199,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R Z5816 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2230,(R (R (R Z7719 u44 44) u88 88) u108 108),Z2230,Z2230⟩,Z3880⟩,⟨⟨(R u14 Z267 14),Z5316,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1331,(R Z6746 u116 116),Z1331,Z1331⟩,(R u121 Z2541 121),Z4284⟩,⟨⟨Z514,Z5448,Z514,Z514⟩,⟨(R u96 Z1585 96),(R (R Z7005 u44 44) u108 108),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z3048 121),Z4546⟩,⟨⟨(R u7 Z716 7),Z5666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7265,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3550,Z4774⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5223,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u54 Z1083 54),(R Z5862 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7812 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z4004⟩,⟨⟨(R u71 Z327 71),Z5356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R (R Z6859 u44 44) u108 108),Z1388,Z1388⟩,Z2623,Z4326⟩,⟨⟨Z545,Z5479,Z545,Z545⟩,⟨(R u65 Z1694 65),Z7055,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),Z4594⟩,⟨⟨Z758,Z5696,Z758,Z758⟩,⟨(R u104 Z1961 104),(R Z7332 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3645,Z4803⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5260,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z6190 u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2386 126),Z4192⟩,⟨⟨(R u1 Z392 1),Z5380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1434 84),(R (R Z6913 u44 44) u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u62 (R u54 Z2792 54) 62),Z4383⟩,⟨⟨Z586,Z5525,Z586,Z586⟩,⟨Z1743,Z7095,Z1743,Z1743⟩,Z3359,Z4643⟩,⟨⟨(R u65 Z843 65),Z5736,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,(R (R (R Z7440 u44 44) u88 88) u108 108),Z2083,Z2083⟩,Z3737,Z4847⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5284 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u121 Z1271 121),(R (R (R Z6518 u44 44) u88 88) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2451 u103 103) u127 127),Z4248⟩,⟨⟨(R u14 Z459 14),Z5406,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1495 u125 125),(R Z6957 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u126 (R u121 Z2992 121) 126),Z4486⟩,⟨⟨(R Z649 u78 78),Z5559,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1763,(R Z7178 u28 28),Z1763,Z1763⟩,Z3452,Z4686⟩,⟨⟨(R u84 Z903 84),Z5772,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7608 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3830,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5823 u115 115),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2235,(R (R (R Z7744 u28 28) u44 44) u108 108),Z2235,Z2235⟩,Z3885⟩,⟨⟨(R Z294 u78 78),Z5325,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1340,Z6772,Z1340,Z1340⟩,Z2560,Z4292⟩,⟨⟨Z522,Z5456,Z522,Z522⟩,⟨(R u96 Z1644 96),(R (R Z7018 u44 44) u108 108),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4562⟩,⟨⟨(R u7 Z725 7),Z5673,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7279 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3569,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5229,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u54 Z1092 54),Z6054,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2332,(R (R Z7827 u44 44) u108 108),Z2332,Z2332⟩,Z4020⟩,⟨⟨(R u7 Z337 7),Z5363,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R (R Z6878 u44 44) u108 108),Z1392,Z1392⟩,Z2637,Z4340⟩,⟨⟨Z551,(R Z5487 u127 127),Z551,Z551⟩,⟨(R u65 Z1701 65),(R (R Z7064 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3318,Z4614⟩,⟨⟨(R u96 Z794 96),(R Z5707 u127 127),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u7 Z1990 7),(R (R Z7339 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3674,Z4815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z6278 u44 44) u108 108),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2401,Z4206⟩,⟨⟨(R u65 Z421 65),Z5384,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6920,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4396⟩,⟨⟨(R Z595 u108 108),Z5532,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1750,(R (R Z7114 u44 44) u108 108),Z1750,Z1750⟩,Z3385,Z4650⟩,⟨⟨(R u65 Z853 65),(R Z5742 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2097 57),(R (R (R Z7484 u44 44) u108 108) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3756,Z4851⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5291 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1279 121),(R (R Z6586 u44 44) u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z4256⟩,⟨⟨Z481,(R Z5417 u127 127),Z481,Z481⟩,⟨(R Z1499 u125 125),(R Z6971 u88 88),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z3018,(R Z4494 u115 115)⟩,⟨⟨(R u14 Z654 14),Z5566,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1787,(R (R Z7198 u44 44) u108 108),Z1787,Z1787⟩,Z3471,(R Z4692 u127 127)⟩,⟨⟨Z909,(R Z5778 u127 127),Z909,Z909⟩,⟨Z2171,(R (R (R Z7628 u44 44) u108 108) u116 116),Z2171,Z2171⟩,Z3840,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z5831 u115 115) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2239 u108 108),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3984⟩,⟨⟨(R Z298 u78 78),Z5333,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z6789 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2576,Z4306⟩,⟨⟨Z529,Z5462,Z529,Z529⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4571 u115 115)⟩,⟨⟨(R u71 Z740 71),(R Z5679 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u117 Z1905 117),Z7295,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3591,Z4790⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z6102,Z1119,Z1119⟩,(R Z2342 u125 125),(R Z4030 u115 115)⟩,⟨⟨(R u71 Z361 71),Z5367,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6885,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,Z2680,Z4348⟩,⟨⟨Z573,(R Z5498 u127 127),Z573,Z573⟩,⟨Z1712,Z7073,Z1712,Z1712⟩,Z3326,(R Z4620 u127 127)⟩,⟨⟨(R Z806 u78 78),(R Z5716 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z7366 u44 44) u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3710,Z4819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5270,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z6386 u44 44) u108 108),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,Z2413,Z4216⟩,⟨⟨(R u65 Z428 65),Z5391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z6930 u116 116),Z1461,Z1461⟩,(R u121 Z2953 121),Z4414⟩,⟨⟨(R u14 Z609 14),Z5543,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1755,(R (R Z7135 u28 28) u116 116),Z1755,Z1755⟩,Z3425,(R Z4656 u115 115)⟩,⟨⟨Z882,Z5754,Z882,Z882⟩,⟨(R u121 Z2117 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3760,Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5298 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6638 u44 44) u108 108),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u104 Z2482 104),Z4266⟩,⟨⟨(R Z488 u78 78),Z5424,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6980 u116 116),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R u57 Z3022 57),Z4507⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5576 u127 127),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z7228 u28 28),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z3498,(R (R Z4707 u115 115) u127 127)⟩,⟨⟨(R Z938 u20 20),Z5794,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2186 u108 108),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3860,(R Z4888 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R Z5806 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2207,(R (R Z7694 u28 28) u88 88),Z2207,Z2207⟩,Z3866⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5312 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1325,(R (R Z6727 u44 44) u108 108),Z1325,Z1325⟩,(R u57 Z2509 57),Z4278⟩,⟨⟨Z493,Z5445,Z493,Z493⟩,⟨(R Z1577 u32 32),(R Z6998 u28 28),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u57 Z3033 57),(R Z4534 u115 115)⟩,⟨⟨(R u7 Z710 7),Z5661,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1822,Z1822⟩,Z3545,Z4770⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5852 u127 127),Z1077,Z1077⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7792 u44 44) u108 108) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3994⟩,⟨⟨(R u71 Z319 71),Z5353,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1379,Z1379⟩,(R (R Z2608 u116 116) u118 118),Z4315⟩,⟨⟨Z540,Z5471,Z540,Z540⟩,⟨(R u1 Z1678 1),Z7044,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 Z3206 126),(R Z4587 u127 127)⟩,⟨⟨(R u71 Z749 71),Z5687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1951 104),Z7313,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3613,Z4797⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5257 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6146,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u126 Z2377 126),Z4044⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5375,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1430,(R (R Z6897 u44 44) u108 108),Z1430,Z1430⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4366 u127 127)⟩,⟨⟨Z580,Z5522,Z580,Z580⟩,⟨Z1729,(R Z7084 u88 88),Z1729,Z1729⟩,Z3352,(R Z4631 u115 115)⟩,⟨⟨(R u1 Z825 1),Z5730,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z7384 u44 44) u108 108),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,Z3722,Z4839⟩⟩,⟨⟨⟨Z163,Z5278,Z163,Z163⟩,⟨(R u121 Z1265 121),(R Z6442 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2440,(R Z4234 u115 115)⟩,⟨⟨(R u14 Z452 14),Z5401,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1476,(R (R Z6942 u44 44) u108 108),Z1476,Z1476⟩,(R u121 Z2962 121),Z4476⟩,⟨⟨Z644,Z5552,Z644,Z644⟩,⟨Z1760,(R (R Z7167 u44 44) u108 108),Z1760,Z1760⟩,Z3439,(R Z4674 u115 115)⟩,⟨⟨Z899,(R Z5767 u127 127),Z899,Z899⟩,⟨(R u121 Z2126 121),(R (R Z7553 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3789,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5200,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5817,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2232,(R (R (R (R Z7728 u44 44) u88 88) u108 108) u116 116),Z2232,Z2232⟩,Z3881⟩,⟨⟨Z270,Z5317,Z270,Z270⟩,⟨Z1336,(R Z6754 u28 28),Z1336,Z1336⟩,(R u121 Z2542 121),Z4286⟩,⟨⟨Z515,Z5452,Z515,Z515⟩,⟨(R (R Z1605 u87 87) u127 127),Z7009,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u121 Z3060 121),Z4547⟩,⟨⟨(R u7 Z719 7),Z5670,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1845 104),(R (R Z7274 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3563,Z4778⟩⟩,⟨⟨⟨Z35,Z5224,Z35,Z35⟩,⟨(R u54 Z1086 54),(R (R Z5868 u115 115) u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2323,(R (R (R Z7813 u44 44) u108 108) u116 116),Z2323,Z2323⟩,Z4010⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z5357,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1389,(R (R Z6865 u44 44) u108 108),Z1389,Z1389⟩,Z2633,Z4330⟩,⟨⟨Z546,(R Z5480 u127 127),Z546,Z546⟩,⟨(R u65 Z1695 65),Z7056,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),Z4596⟩,⟨⟨(R u14 Z771 14),(R Z5697 u127 127),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u104 Z1963 104),(R Z7333 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3649,Z4807⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5261,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z6206,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2388 126),Z4196⟩,⟨⟨(R u1 Z398 1),(R Z5381 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1435 84),Z6917,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2940 57),Z4386⟩,⟨⟨Z589,Z5526,Z589,Z589⟩,⟨Z1744,(R (R Z7103 u44 44) u108 108),Z1744,Z1744⟩,Z3373,Z4644⟩,⟨⟨(R u65 Z845 65),(R Z5737 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2086 57),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3738,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5285,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1274 121),(R Z6522 u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2452 u103 103) u127 127),(R Z4251 u127 127)⟩,⟨⟨Z469,(R Z5407 u127 127),Z469,Z469⟩,⟨(R Z1496 u125 125),Z6959,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 (R u121 Z2996 121) 126),Z4488⟩,⟨⟨(R Z650 u78 78),Z5560,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1764,Z7181,Z1764,Z1764⟩,Z3454,Z4687⟩,⟨⟨(R u84 Z905 84),(R Z5773 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7614 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3833,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5207 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5826,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R Z2236 u108 108),(R Z7745 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3886⟩,⟨⟨(R Z295 u78 78),(R Z5326 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z6775 u44 44) u108 108),Z1341,Z1341⟩,(R u54 Z2566 54),(R Z4294 u115 115)⟩,⟨⟨Z523,Z5457,Z523,Z523⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z7020 u116 116),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4567⟩,⟨⟨(R u71 Z733 71),Z5674,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R (R Z7287 u44 44) u108 108),Z1871,Z1871⟩,Z3570,Z4784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5233,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1095 54),Z6074,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2334,(R (R (R Z7828 u44 44) u108 108) u116 116),Z2334,Z2334⟩,Z4022⟩,⟨⟨(R u7 Z339 7),Z5364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1393,Z1393⟩,Z2668,Z4342⟩,⟨⟨Z557,Z5488,Z557,Z557⟩,⟨(R u65 Z1703 65),Z7069,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3319,Z4615⟩,⟨⟨(R u96 Z801 96),Z5710,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u7 Z1992 7),(R (R (R Z7349 u44 44) u88 88) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3675,Z4816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5267 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z6314,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,Z2402,Z4208⟩,⟨⟨(R u65 Z422 65),Z5388,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1439 96),(R Z6922 u28 28),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u121 Z2949 121),Z4399⟩,⟨⟨(R Z596 u108 108),Z5535,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1752,(R Z7119 u88 88),Z1752,Z1752⟩,Z3386,Z4651⟩,⟨⟨(R u65 Z854 65),(R Z5745 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2100 57),(R Z7502 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3757,Z4852⟩⟩,⟨⟨⟨Z189,Z5292,Z189,Z189⟩,⟨(R u121 Z1280 121),Z6590,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4258⟩,⟨⟨Z482,Z5419,Z482,Z482⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6972 u28 28),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u57 Z3019 57),(R Z4495 u115 115)⟩,⟨⟨(R u14 Z657 14),(R Z5567 u115 115),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1788,(R Z7200 u116 116),Z1788,Z1788⟩,Z3472,(R Z4702 u115 115)⟩,⟨⟨Z910,(R Z5781 u115 115),Z910,Z910⟩,⟨Z2180,(R (R Z7633 u28 28) u88 88),Z2180,Z2180⟩,Z3854,(R Z4882 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5212,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5837 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2240 u108 108),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3986⟩,⟨⟨(R u7 Z306 7),Z5334,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1370,(R Z6791 u116 116),Z1370,Z1370⟩,(R u54 Z2579 54),Z4307⟩,⟨⟨Z531,(R Z5463 u127 127),Z531,Z531⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z7037,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,(R (R Z3119 u116 116) u128 128),Z4582⟩,⟨⟨(R u71 Z742 71),Z5680,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u117 Z1914 117),(R Z7296 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3593,Z4791⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5249,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6114,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R Z2344 u125 125),(R Z4031 u115 115)⟩,⟨⟨(R u71 Z362 71),(R Z5368 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1426 96),Z6888,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R Z2692 u20 20) u56 56),(R Z4351 u115 115)⟩,⟨⟨Z574,(R Z5501 u115 115),Z574,Z574⟩,⟨Z1714,Z7075,Z1714,Z1714⟩,Z3337,Z4622⟩,⟨⟨Z811,Z5717,Z811,Z811⟩,⟨(R u120 (R u104 Z2070 104) 120),Z7370,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3713,Z4820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5271,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z6394 u116 116),Z1235,Z1235⟩,Z2423,Z4224⟩,⟨⟨(R u65 Z430 65),(R Z5392 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6933,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2955 121),Z4415⟩,⟨⟨Z625,Z5544,Z625,Z625⟩,⟨Z1756,(R (R Z7141 u44 44) u108 108),Z1756,Z1756⟩,Z3427,Z4666⟩,⟨⟨(R Z887 u20 20),(R Z5760 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2119 121),(R (R (R Z7518 u44 44) u88 88) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3762,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5301,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6658 u44 44) u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u104 Z2489 104),Z4270⟩,⟨⟨(R Z489 u78 78),Z5425,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z6982 u28 28) u88 88),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u57 Z3029 57),Z4508⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5579 u115 115),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R (R Z1816 u103 103) u115 115),(R (R Z7234 u44 44) u108 108),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,Z3500,(R Z4730 u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z5795 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2187,(R (R Z7650 u28 28) u116 116),Z2187,Z2187⟩,Z3861,Z4892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21365 ok21365)
