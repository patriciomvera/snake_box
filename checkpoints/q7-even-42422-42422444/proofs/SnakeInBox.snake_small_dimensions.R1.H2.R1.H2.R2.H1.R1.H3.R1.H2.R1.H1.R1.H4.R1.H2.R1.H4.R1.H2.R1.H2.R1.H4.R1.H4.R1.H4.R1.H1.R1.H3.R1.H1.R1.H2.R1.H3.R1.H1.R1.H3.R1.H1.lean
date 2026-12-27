import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38557 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 954875276826345512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1117019159478976608) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 995415378645057692) (lf 882786896731209748) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 981879284283686956) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874249) (lf 1103503965503078436) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 8191075029336124031002) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283283) (lf 94564442800139) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914660876304) (lf 1053942375879884854) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6376005711) (lf 6493992579054663139336) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 792724800862027814) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 112157703012428) (lf 136901614297269) (lf 136901614297269)) (node (lf 1098995421161226388) (lf 7305604284502109274124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 936857581124190278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106663500726406) (lf 3359035) (lf 106663500726406) (lf 106663500726406)) (node (lf 125355869642914) (lf 1035947767908483112) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840344261) (lf 1103473177297993736) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018337) (lf 6051252714582900473878) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 837768494254080052) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1103496269726875696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 7674638256163890004000) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 963857191810515078) (lf 116554675683339) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824083) (lf 963872581281824826) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 6789194527430081380360) (lf 16040714439) (lf 16040714439)) (node (lf 13577312605488242360368) (lf 91266445148198) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 990879889489084564) (lf 8634103132980131954716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104466155389082) (lf 8412697198885266473044) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976533143) (lf 792710506137124876) (lf 122609976533143) (lf 122609976533143)) (lf 3260685))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 7822230229749414133804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 1103492968776024076) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 6789149499130388987926) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907596) (lf 98963563479092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679437) (lf 134704133898320) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 909815091565248544) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3825377289) (lf 1117018059967332363) (lf 3825377289) (lf 3825377289)) (node (lf 1499191) (lf 9150503904843137646664) (lf 1499191) (lf 1499191)) (node (lf 114912791199888) (lf 909801898499457032) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007269) (lf 909823887658270768) (lf 2007269) (lf 2007269))) (node (node (lf 10805829783) (lf 1026915279751708712) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 9150639019429028773972) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769429) (lf 8191029990041315360788) (lf 66526963769429) (lf 66526963769429)) (lf 3244315))) (node (node (node (lf 614411) (lf 3293521) (lf 614411) (lf 614411)) (node (lf 31338833158153) (lf 900814490990870572) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1103483073842315286) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 855766398478565398) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 954863184077553718) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 6789068426640514777096) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 6789194542823244169252) (lf 15906726093) (lf 15906726093))) (node (node (lf 102815008792731) (lf 8412526031313100505116) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530070) (lf 8634112164368642523208) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (node (lf 16712106168) (lf 101162049798200) (lf 16712106168) (lf 16712106168))) (node (node (lf 10805813393) (lf 1026920777309929512) (lf 10805813393) (lf 10805813393)) (node (lf 12752126112) (lf 9150639020528540401750) (lf 12752126112) (lf 12752126112)) (node (lf 121510733439179) (lf 738671708655091732) (lf 121510733439179) (lf 121510733439179)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 112157702848552) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 1035953266137808996) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756454942) (lf 8781541973183208931348) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385055) (lf 3277151) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 94565516967980) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 1103478676869480486) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857387475110) (lf 747682207518474266) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 116560313360530) (lf 1116987273641295883) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466419) (lf 7896107285733515526202) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 8781388844198808289288) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 7453313359374526644262) (lf 16040911055) (lf 16040911055))) (node (node (lf 1279039888305586188) (lf 8043744272225569259548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 8634112166567665778764) (lf 1531963) (lf 1531963)) (node (lf 52232775721031) (lf 720652912099065868) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 111057654448202) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 126450683084840) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 1103489669972656136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332287299617) (lf 7305631311597431685142) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 9150503893848021368884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 134702925938750) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738601) (lf 7674674284960909033504) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214780949) (lf 119853210615819) (lf 2214780949) (lf 2214780949)) (node (lf 1387139475112869908) (lf 9150566947541339553850) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62127843418185) (lf 7305739390291907379208) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 792726999885283370) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 1035913683719208988) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 1035944469373648980) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060220711062) (lf 7674674273965792755724) (lf 122060220711062) (lf 122060220711062)) (lf 3211535))) (node (node (node (lf 2751537157) (lf 3162443) (lf 2751537157) (lf 2751537157)) (node (lf 31338833174565) (lf 819749696624312364) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211393151171) (lf 1103512759985618956) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 765694405930991638) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940553) (lf 3359091) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 1035926877858742324) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 134705073422430) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245291) (lf 8781587015776552484896) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5972959241) (lf 136348502524016) (lf 5972959241) (lf 5972959241)) (node (lf 93696104730989123407855638) (lf 954873079682203720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 1071931485487693832) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1071953475720118320) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 981902374027870294) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120901717) (lf 7305604288900155785236) (lf 8120901717) (lf 8120901717)) (lf 3375389))) (node (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728186064937) (lf 9150503889449974857772) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120453641) (lf 1103478676466827296) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074083391570215076) (lf 891795196571336726) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161207443) (lf 85768349646859) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 963870383332311094) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 5903633718300100444168) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 7453313358275015016484) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073885339) (lf 819740900531290140) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 9150639012831959007304) (lf 1515577) (lf 1515577)) (node (lf 48933972369477) (lf 666609717644263436) (lf 48933972369477) (lf 48933972369477)) (node (lf 16376496348) (lf 936853182003937342) (lf 16376496348) (lf 16376496348))) (node (node (lf 2885984291) (lf 102261024309288) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1026940569324912730) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 747678908983590932) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1026937269984591912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 9150639029324633423974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 936830093333495828) (lf 14967070935) (lf 14967070935))) (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 1053937981860438178) (lf 8634112148975479734316) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 936859236700815496) (lf 134701315325990) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 828747000811290650) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3691241495) (lf 100062001020939) (lf 3691241495) (lf 3691241495)) (node (lf 12282405043) (lf 918836585008037946) (lf 12282405043) (lf 12282405043)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 828753597881057318) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 1117004865827897420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 47834326425623) (lf 6272640659568023879692) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 122052770775128) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1035953265466703912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 134699301928968) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 8191075027137100775446) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731785) (lf 3441003) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 8486457135990288580660) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 1103492972668338246) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 855771896036704288) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214780937) (lf 128649974775819) (lf 2214780937) (lf 2214780937)) (node (lf 101716973740197) (lf 9150611983537613340730) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901283135817486237712) (lf 855758701897170952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 909820589123387434) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 1116978477548830748) (lf 6375612447) (lf 6375612447)) (node (lf 1432179320012783646) (lf 8486529211176512684116) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 66526426882133) (lf 76972793987084) (lf 66526426882133) (lf 66526426882133)) (lf 3326223))) (node (node (node (lf 9664798854) (lf 3342667) (lf 9664798854) (lf 9664798854)) (node (lf 26940786663433) (lf 7822257251347178405932) (lf 26940786663433) (lf 26940786663433)) (node (lf 7896134315035445444742) (lf 1103472078591655956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 792716003695263766) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7674638256168252833928) (lf 3539315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 837769592691966006) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920055308) (lf 6493884492663606050824) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411765419) (lf 6494001601647080685604) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10330573028832359645192) (lf 1053928081825529884) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 105015777091751) (lf 9150548940839411433544) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586579) (lf 6051198665889813790732) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 7674737348549831868472) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966841503) (lf 1026919677798285352) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 117655261151318) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 7305631310497920057364) (lf 1794139) (lf 1794139)) (lf 3178785))) (node (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826474012186542088) (lf 8412670155297269645356) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933703852101) (lf 1103478676735262756) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 936831192845123606) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1220629) (lf 100059182333963) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 1026920777310273590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 675614716802023432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 891802893152731172) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 981871590655615122) (lf 7527109337371195686940) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825655849) (lf 9150539935839179931724) (lf 3825655849) (lf 3825655849)) (node (lf 12544182333624451366932) (lf 6124994649384040972300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1818814) (lf 7674737355146901635140) (lf 1818814) (lf 1818814))) (node (node (lf 11476967587) (lf 918844280247222312) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1053962167089184858) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 7305703368091958116372) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 117654187327528) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1103463281693196296) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 6493947550754970746902) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 819754094670823476) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1103483075587145776) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 6789149504627947126816) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 118208171532435) (lf 109957605818375) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 954865382027067450) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 747672311913824264) (lf 13893198023) (lf 13893198023)) (node (lf 7584161873) (lf 891803992664358950) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506840682645) (lf 1035913683048071196) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911211163) (lf 8634040113371674230868) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511405016791359471638) (lf 765688908372852748) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326217))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1117019159478976552) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 1103463281961631756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772459235) (lf 6493992586751244533782) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436088337) (lf 3162479) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577741) (lf 9150548929844295155764) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053955576194228418) (lf 1103496271471706186) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925227) (lf 7453376406470775062560) (lf 1925227) (lf 1925227))) (node (node (lf 5972877321) (lf 136347495694343) (lf 5972877321) (lf 5972877321)) (node (lf 1098979476296319140) (lf 1053944574903140410) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912724066449) (lf 882780300735184904) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 7674674293757002055728) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 918828887084204072) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 8634112170965712289876) (lf 12819325103) (lf 12819325103)) (node (lf 66526426882121) (lf 6789077440436839301140) (lf 66526426882121) (lf 66526426882121)) (lf 3408153))) (node (node (node (lf 13422952585) (lf 3178833) (lf 13422952585) (lf 13422952585)) (node (lf 57727112241161) (lf 8633913990591875072044) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 134700107235348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 828744800714293270) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 9150485880549023481910) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 5903624711100845686792) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 8781397866791225835556) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 1117002666804510792) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 6789068428839538032652) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 909828286778523704) (lf 8121032761) (lf 8121032761))) (node (node (lf 6509830173) (lf 837769590141796392) (lf 6509830173) (lf 6509830173)) (node (lf 12819243169) (lf 9150611998930776129622) (lf 12819243169) (lf 12819243169)) (node (lf 1558297154224209946) (lf 720657311219318804) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173))) (node (node (node (lf 112160656195725) (lf 3359067) (lf 112160656195725) (lf 112160656195725)) (node (lf 58827831894059) (lf 963864885774172204) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 1103490771363348516) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 1071939182069088278) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801187861) (lf 126452897726504) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1026920778115612726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898083468) (lf 6789122469836043321352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666798638) (lf 6789167522324991524902) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1286173) (lf 900805694897848348) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 981896876469731404) (lf 66524279119913) (lf 66524279119913)) (node (lf 117112149942421) (lf 675616915825278988) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 936856481612562500) (lf 991329) (lf 991329))) (node (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 125351842578528) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 828743701202665492) (lf 14832853149) (lf 14832853149)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 112156629106728) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 128650377511008) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 7453376399873705295892) (lf 1826911) (lf 1826911))) (node (node (lf 647185) (lf 3162463) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 9150566939844758159404) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745161) (lf 134701181108260) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857387704518) (lf 720660609754202138) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 117110136348821) (lf 1053936877918584843) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 9150639002936354357302) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 6789140484234552836104) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 7010591501604692099110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1279039888305635348) (lf 8486457122796149047324) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622839) (lf 1117004865827766348) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 693631314334793740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 8781587036667273412678) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 125356406513826) (lf 1053962166686400552) (lf 125356406513826) (lf 125356406513826)) (node (lf 125908377215173) (lf 1103478674856214536) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338129) (lf 6493974572352735019030) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 9150422829054728552500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 134701986283568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454227529) (lf 792721501253402656) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 963870385950048390) (lf 1117009263874179083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6863008549520194945170) (lf 963872582355566650) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040845519) (lf 792708307113869320) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 1071947978162110502) (lf 974947) (lf 974947))) (node (node (lf 990879889489084556) (lf 1026906484464451612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102816283967642) (lf 981901274516242516) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060220809414) (lf 792710507210866700) (lf 122060220809414) (lf 122060220809414)) (lf 3293453))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 810742497369554988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 1103496267310956556) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007331) (lf 747680007421476886) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (node (lf 1062944631225090188) (lf 1116991671688233012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 1103512764549021776) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 909815092638990368) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5972860937) (lf 126451354222603) (lf 5972860937) (lf 5972860937)) (node (lf 31339772698647) (lf 7896161336625625464904) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912791167120) (lf 936823495189987336) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007253) (lf 936845485422542896) (lf 2007253) (lf 2007253))) (node (node (lf 12819112095) (lf 1035922479140667432) (lf 12819112095) (lf 12819112095)) (node (lf 1564855) (lf 1117009263874408532) (lf 1564855) (lf 1564855)) (node (lf 6510288981) (lf 675621314945531924) (lf 6510288981) (lf 6510288981)) (lf 3277083))) (node (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 9150485875051465343020) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 134700241453078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820260036) (lf 8191210135125922136086) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 7674512142180183867400) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 792723700276658212) (lf 15906726061) (lf 15906726061))) (node (node (lf 120407194837147) (lf 8486313007608072929308) (lf 120407194837147) (lf 120407194837147)) (node (lf 828762948696850582) (lf 1035937872975020104) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 999900279326097464) (lf 2007277) (lf 2007277))) (node (node (lf 88521290514576) (lf 100063074762792) (lf 88521290514576) (lf 88521290514576)) (node (lf 104465954111648) (lf 1117010363386036310) (lf 104465954111648) (lf 104465954111648)) (node (lf 122610245066955) (lf 6494001592850987663380) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 1117004865827602472) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 9150621013826612281444) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 7674755343157132083220) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647199) (lf 3318163) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 1116987273641721900) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455598217) (lf 1103483074916057126) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071983720075411622) (lf 7305703371390492999706) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 954862087519248530) (lf 98962489376779) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 900822187572265018) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 6272640657369000624136) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7674674288259443916838) (lf 16040911023) (lf 16040911023))) (node (node (lf 88521223397525) (lf 963856088607408156) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115755) (lf 1035940071998275660) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232775720983) (lf 720652913172807692) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 114356189331536) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 128649974775848) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276696404162) (lf 1103490769484300296) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6510223393) (lf 7453205264187376533526) (lf 6510223393) (lf 6510223393))) (node (node (lf 2214731789) (lf 3342697) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 7896161325630509187124) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 1103490773510832196) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731139051561) (lf 828750298272432160) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1543675913) (lf 1117012562409111563) (lf 1543675913) (lf 1543675913)) (node (lf 11363446580124630417428) (lf 1035930175722487866) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192781) (lf 7674674271766769500168) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 828755795830571050) (lf 811059) (lf 811059))) (node (node (lf 2214846491) (lf 9150620974244193681436) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148511) (lf 1053958868151566420) (lf 34638576148511) (lf 34638576148511)) (node (lf 999917328870719638) (lf 828739304229896204) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244303))) (node (node (node (lf 2751602697) (lf 3195211) (lf 2751602697) (lf 2751602697)) (node (lf 22542605918217) (lf 8633895976193365557292) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007486173379) (lf 1103464382010146836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 765694407004733462) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3391859) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1053941276368257076) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 134706147213416) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307900137643) (lf 87967910264864) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5973155873) (lf 136347495825419) (lf 5973155873) (lf 5973155873)) (node (lf 93696104703966975552176150) (lf 9150539933640156676168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1071953475720249392) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579355) (lf 819754091852234792) (lf 14966579355) (lf 14966579355)) (node (lf 12819325111) (lf 9150566962934502342742) (lf 12819325111) (lf 12819325111)) (node (lf 6510288969) (lf 693635712381304852) (lf 6510288969) (lf 6510288969)) (lf 3440925))) (node (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 7896161321232462676012) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745223) (lf 1103483074513403936) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099008066820014244) (lf 909809594007109654) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 9150548930943806783542) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 6051207670890045292552) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 7674674287159932289060) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 102815008776339) (lf 819740901605031964) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 1117002666804641864) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040845503) (lf 8191291221909447508030) (lf 16040845503) (lf 16040845503))) (node (node (lf 2886000675) (lf 1053944574500093992) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9150612001129799385178) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 6494019607249497178132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408169)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 116555749425192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 1117019159479058534) (lf 112713432342723) (lf 112713432342723)) (node (lf 122610245099679) (lf 81370840498196) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 9150620983040286703660) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 110514207752328) (lf 1103478677137915946) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273498665) (lf 936833391868379162) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838921751) (lf 1116992771199516683) (lf 5838921751) (lf 5838921751)) (node (lf 12550840499) (lf 918836586081779770) (lf 12550840499) (lf 12550840499)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 8781478932684030279718) (lf 7584211025) (lf 7584211025))) (node (node (lf 121506572230805) (lf 981870488190664732) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414162721943142426) (lf 963886874932985940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65427317907527) (lf 6494001588452941152268) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211529) (lf 130849266532440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 125351842578472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1103503963624030216) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 720658410730946582) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473609) (lf 3457387) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 954862084565925940) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416439491) (lf 1103496271203270726) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500509225) (lf 8191210140623480274976) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3825475607) (lf 7516979207) (lf 3825475607) (lf 3825475607)) (node (lf 101716973740181) (lf 8634112156672061128762) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298454544) (lf 7305793433487435923464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 909820590197129258) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 819749693805658152) (lf 2080595991) (lf 2080595991)) (node (lf 1432179319744348190) (lf 8634103163766457532500) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 5973401685) (lf 5903633724897170210836) (lf 5973401685) (lf 5973401685)) (lf 3227925))) (node (node (node (lf 109960827576454) (lf 3375437) (lf 109960827576454) (lf 109960827576454)) (node (lf 57727649128487) (lf 8043618180232095678508) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1103478675661520916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603338648727339076) (lf 8191147084731138834454) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 837769593765707830) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 630578720528236552) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 6789149506826970382372) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330573028833030733832) (lf 85769423487004) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 105015777091735) (lf 9150566955237920948296) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150867) (lf 6124985642184786214924) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 891813888269008952) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1035926877187244072) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 1117010363385905238) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 7453205263087864905748) (lf 52232909840411) (lf 52232909840411)) (lf 3277089))) (node (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 89464347826477860678565896) (lf 954857686519414828) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874309) (lf 1103483074781839396) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 999881586957287446) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3557007381) (lf 112155286634507) (lf 3557007381) (lf 3557007381)) (node (lf 1450033) (lf 100063075106870) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 675614717875765256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076833839) (lf 936838889426518052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 981886983952629915) (lf 837755300114546716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136297) (lf 963882477960216652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1531270608053633044) (lf 6272568601973985820684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 15973728446) (lf 891820484265033796) (lf 15973728446) (lf 15973728446))) (node (node (lf 12013838499) (lf 954873077803057192) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9150639022727563657306) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 792714904183635988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1026938369496236072) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1103464381204840456) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 7010456384819777716246) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 1103489672657010736) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 747685504979615776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782145171) (lf 1053954470104891403) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 8412670162993851039802) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 8781397851398063046664) (lf 14966972619) (lf 14966972619)) (node (lf 7584161841) (lf 909818391173873702) (lf 7584161841) (lf 7584161841))) (node (node (lf 121506840682637) (lf 85769423945756) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 963886876006727764) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631495) (lf 765688909446594572) (lf 122609976631495) (lf 122609976631495)) (lf 3178765))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 128650377510952) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 1103472078054785036) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 738672808166719510) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 3244399) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 9150566944242804670516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398221003) (lf 134703731114058) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076604459) (lf 891800693055733792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5973155863) (lf 136348502524000) (lf 5973155863) (lf 5973155863)) (node (lf 1098979476296319124) (lf 9150639005135377612858) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912791199944) (lf 7674737322161552801800) (lf 114912791199944) (lf 114912791199944)) (node (lf 1728691) (lf 828759094365454384) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 954857684640038952) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 1035944470044786772) (lf 12819325087) (lf 12819325087)) (node (lf 5973401673) (lf 7010438369321756573716) (lf 5973401673) (lf 5973401673)) (lf 3522841))) (node (node (node (lf 106507) (lf 3211601) (lf 106507) (lf 106507)) (node (lf 31339370061861) (lf 837764096207568940) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 134700107366420) (lf 1646665) (lf 1646665)) (node (lf 130307497681093) (lf 8781478923887937257494) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5570224147) (lf 3473785) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 9150503894947532996662) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849541) (lf 6051198663690790535176) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 7453250307880231714852) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 85232590831888008332066826) (lf 774704904257503260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 8486529204579442917448) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 7010429357724455305228) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 936849883469054008) (lf 8120901689) (lf 8120901689))) (node (node (lf 53328528777233) (lf 900819985864507432) (lf 53328528777233) (lf 53328528777233)) (node (lf 12416589985) (lf 8634112172065223917654) (lf 12416589985) (lf 12416589985)) (node (lf 1558295504352788506) (lf 6272631656766815633428) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941))) (node (node (node (lf 112161729937549) (lf 3391835) (lf 112161729937549) (lf 112161729937549)) (node (lf 90067113590792198824411146) (lf 9150548925446248644652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 1103492970386636836) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 7010483408616565243930) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371454885892) (lf 7516520455) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 91882494582086001678942224) (lf 9150611981338590085174) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1695823) (lf 720650713075810312) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 765703203097755686) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143888236565) (lf 9150485866255372320796) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 9150566957436944203852) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 675616916899020812) (lf 121510330671253) (lf 121510330671253)) (node (lf 925793) (lf 107759119564868) (lf 925793) (lf 925793))) (node (node (lf 15235080355) (lf 1053952271081603112) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1117018059967332448) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 855765298966937620) (lf 14832804045) (lf 14832804045)) (lf 3375405))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 1026932871938015272) (lf 55528088969251) (lf 55528088969251)) (node (lf 46734412161093) (lf 1117021358502264928) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 891794095985967124) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385035) (lf 3211615) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 1026915279752134700) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 1103512761596231716) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857387704486) (lf 6272640667264605274138) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 98966516703378) (lf 94565516541963) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879686289) (lf 1116992771199991862) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 738665111585325064) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7231952430489609371686) (lf 16040943823) (lf 16040943823))) (node (node (lf 1279039888305635340) (lf 954848890426392604) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653250196) (lf 7010483400919983849484) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3252619) (lf 108858631192646) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 1117012562409111592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 1103483072902791176) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 6789122477532624715798) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 927837191354318982) (lf 3539303) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351106279510458380) (lf 900818889037381684) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 134701986414640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227497) (lf 792721502327144480) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 963870386419851398) (lf 117654187327495) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1482805) (lf 9150548933142830039098) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 792708308187611144) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7453277332776530870314) (lf 974931) (lf 974931))) (node (node (lf 990878240020267148) (lf 9150611967044938924060) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 855786745484361882) (lf 9150566961834990714964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060220809366) (lf 7231952416195958210572) (lf 122060220809366) (lf 122060220809366)) (lf 3326221))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 9150395803058917769260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 134699570364428) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442819) (lf 747680008495218710) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715081) (lf 3408241) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693858444) (lf 1026919678603984948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921869) (lf 16442523736) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630361895557480490) (lf 936836689329520672) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5973155861) (lf 128650377510923) (lf 5973155861) (lf 5973155861)) (node (lf 34638307581975) (lf 954873078608461896) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912656949392) (lf 936823496263729160) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007221) (lf 999895880608448560) (lf 2007221) (lf 2007221))) (node (node (lf 14966595743) (lf 1053936877918584872) (lf 14966595743) (lf 14966595743)) (node (lf 1564847) (lf 981902372954128470) (lf 1564847) (lf 1564847)) (node (lf 66526426865737) (lf 7010456383720266088468) (lf 66526426865737) (lf 66526426865737)) (lf 3293467))) (node (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 8043699245025388494892) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 134700241584150) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 855766399552307222) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 963870382258569270) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 666607517547266056) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 792723701350400036) (lf 15906676941) (lf 15906676941))) (node (node (lf 102814874558611) (lf 810733702350274588) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 9150620998433449492552) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8043744303020015894674) (lf 666609716570521612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007261) (lf 1071957873766760504) (lf 2007261) (lf 2007261))) (node (node (lf 1335331) (lf 1116992771199516712) (lf 1335331) (lf 1335331)) (node (lf 12349472928) (lf 119854284406874) (lf 12349472928) (lf 12349472928)) (node (lf 122610245066907) (lf 6789149498030877360148) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3326257) (lf 548875) (lf 548875)) (node (lf 55528088969221) (lf 963886874261880872) (lf 55528088969221) (lf 55528088969221)) (node (lf 55531042021381) (lf 9150639028225121796196) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913148743045081579550) (lf 909808494495481876) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 647215) (lf 3342687) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 1026915280557473836) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362699792580) (lf 1103496269055787046) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129454243941) (lf 8191147086930162090010) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 116560313417877) (lf 98963563118603) (lf 116560313417877) (lf 116560313417877)) (node (lf 3959857203) (lf 9150485882748046737466) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 6494001586253917896712) (lf 7449731143) (lf 7449731143)) (node (lf 1076488969238724782) (lf 828753596807315494) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88521223397517) (lf 963856089681149980) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 9150621000632472748108) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106488855) (lf 738667310608580620) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 1071971067906162768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 7516979240) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276964839618) (lf 1103492968507588616) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944728738332016672) (lf 7674566193072293806102) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 954862083492184116) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 134703328460868) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642313) (lf 828750299346173984) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3825393685) (lf 125351037239307) (lf 3825393685) (lf 3825393685)) (node (lf 1387137825643986964) (lf 102262098362426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192777) (lf 828737104132898824) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 828755796904312874) (lf 679987) (lf 679987))) (node (node (lf 2214846487) (lf 1053928082228723740) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 116555749523540) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287348821) (lf 7453376395475658784780) (lf 53332287348821) (lf 53332287348821)) (lf 3260687))) (node (node (node (lf 4899282953) (lf 3244363) (lf 4899282953) (lf 4899282953)) (node (lf 57727112241189) (lf 819749697698054188) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044291) (lf 1103466581033435156) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139264581) (lf 6789194535126662774806) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14027071633) (lf 3424627) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 9150639001836842729524) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104460) (lf 5460866824533992112136) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 1071944679627096096) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5973155849) (lf 900805692213231644) (lf 5973155849) (lf 5973155849)) (node (lf 101717107957927) (lf 963880277863219272) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7453367412465659838520) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819095703) (lf 900818886352863272) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 1026938369496318038) (lf 12819325103) (lf 12819325103)) (node (lf 8120967257) (lf 6789122476433113088020) (lf 8120967257) (lf 8120967257)) (lf 3490077))) (node (node (node (lf 81000834017453136398098442) (lf 3490133) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57728185999369) (lf 8043735273822407524396) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 134700912672800) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 909809595080851478) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 94560953106443) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 981884781841825846) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 6789077433839769534472) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 828752497295687716) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868947) (lf 9150404801462079504412) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825655861) (lf 8412670172889455689804) (lf 3825655861) (lf 3825655861)) (node (lf 1531272257522516036) (lf 5682272791614206427148) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1949918) (lf 999903577189843006) (lf 1949918) (lf 1949918))) (node (node (lf 87650737709102135901454371) (lf 102262098051112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033746499) (lf 8634112174264247173210) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 765693306419363860) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1117009263874179112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853827) (lf 1117021358502314090) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070927) (lf 1071938082557460500) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 9150638997438796218412) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114362699792520) (lf 134701583630378) (lf 114362699792520) (lf 114362699792520)) (node (lf 66528037642343) (lf 84669375381530) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517546408279781031942) (lf 918836583665713163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9150503897146556252218) (lf 12148170915) (lf 12148170915)) (node (lf 14966989007) (lf 7674593206973476683784) (lf 14966989007) (lf 14966989007)) (node (lf 7584210993) (lf 882796792335859750) (lf 7584210993) (lf 7584210993))) (node (node (lf 121506572230797) (lf 9150566931048665137180) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276715) (lf 8412679184486756958292) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232641372183) (lf 6789149493632830849036) (lf 52232641372183) (lf 52232641372183)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 1117018059967332392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 134699302060040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 3506539) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 9150539922645040398388) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 134703462678598) (lf 129207314768067) (lf 129207314768067)) (node (lf 108807456308923179341512744) (lf 855771897110446112) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5972959255) (lf 9060614240) (lf 5972959255) (lf 5972959255)) (node (lf 99517816152213) (lf 1035930176393625658) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461164236816) (lf 7674728314962298044424) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 936842187961401386) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 837764092583575592) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 1026937270790029396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769431) (lf 6124994653782087483412) (lf 66526963769431) (lf 66526963769431)) (lf 3227927))) (node (node (node (lf 109960827576454) (lf 3457357) (lf 109960827576454) (lf 109960827576454)) (node (lf 31338833174537) (lf 837764095133827116) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 1103483073708097556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603338648727339044) (lf 792716004769005590) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301387) (lf 630578721601978376) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690250) (lf 747687704002871332) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269787) (lf 1116978477548240924) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 1026930672914923592) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 6272559594774731063308) (lf 14698586323) (lf 14698586323)) (node (lf 8121147497) (lf 8781541992974418231352) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214846493) (lf 98963563118632) (lf 2214846493) (lf 2214846493)) (node (lf 12819308721) (lf 8486529212276024311894) (lf 12819308721) (lf 12819308721)) (node (lf 1558297154224275530) (lf 7674566191972782178324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326241))) (node (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1103486373316771876) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 82470352125974) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5704491029) (lf 6442778631) (lf 5704491029) (lf 5704491029)) (node (lf 26941189365801) (lf 1116992771199860790) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898132620) (lf 693629115311538184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666995278) (lf 90166933520420) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 981886983818403986) (lf 9150422815860589019164) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639543) (lf 9150548943038434689100) (lf 8120639543) (lf 8120639543)) (node (lf 1531272257522401300) (lf 6493929530858903093260) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 15973728446) (lf 891820485338775620) (lf 15973728446) (lf 15973728446))) (node (node (lf 15235063971) (lf 109957605818408) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1117012562409291866) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 792714905257377812) (lf 14832853205) (lf 14832853205)) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1117010363385823272) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1103469878763061256) (lf 125908377182403) (lf 125908377182403)) (node (lf 1004422578034032798) (lf 693636811892932630) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 819754095744565300) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979639883) (lf 1103490772168654896) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500754985) (lf 747685506053357600) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 118209782210711) (lf 112157702848523) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 954865383100809274) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 765686709349597192) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 936839988938145830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572181645) (lf 1116978477548699676) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466155454634) (lf 9150548947436481200212) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976631447) (lf 6789194529629104635916) (lf 122609976631447) (lf 122609976631447)) (lf 3195149))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 1117021358502264872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1103478675124649996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 738672809240461334) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3260783) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 1026919677798645812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053962173263995074) (lf 134703731245130) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 58830516477995) (lf 891800694129475616) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214764553) (lf 136347495694347) (lf 2214764553) (lf 2214764553)) (node (lf 1098977826827436180) (lf 1116994970223247418) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 941365585509941392) (lf 891787498916200456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134155586912434) (lf 828759095439196208) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6375858207) (lf 963864884028997672) (lf 6375858207) (lf 6375858207)) (node (lf 1564859) (lf 9150621005030519259220) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 7674521155976508391444) (lf 8120901719) (lf 8120901719)) (lf 3162395))) (node (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 9150422824656682041388) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1103469879702585366) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 7305766419586253045782) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 954863183003811894) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 6124985639985762959368) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071985919098699946) (lf 765702102512386084) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 85232590957989897410068490) (lf 774704905331245084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 1026930673720262728) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 7231790286609372577804) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543862660726840) (lf 936849884542795832) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10625756950164884652048) (lf 954863182198259752) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12752191664) (lf 1035945569556414550) (lf 12752191664) (lf 12752191664)) (node (lf 122610379350219) (lf 6493992585651732906004) (lf 122610379350219) (lf 122610379350219)) (lf 3309861))) (node (node (node (lf 918828892453732493) (lf 3440987) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884478223274941366282) (lf 981879283209945132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 1103496268921569316) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 7305631313796454940698) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 99516339626131) (lf 7516520459) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 8634112154473037873206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465227) (lf 720650714149552136) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 6789194543922755797030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143888236557) (lf 918820093407363100) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 1035940071327137868) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269653364932) (lf 6051225687487578062860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 909835982286176326) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 109958679560232) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1053968763756265568) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 7453367392674450538516) (lf 14832803997) (lf 14832803997)) (lf 3440941))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 1053954470104891432) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 136347495825504) (lf 55530505183301) (lf 55530505183301)) (node (lf 105784551419033653416149022) (lf 891794097059708948) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385031) (lf 3244383) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 1035922479141093420) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 1103475378334548006) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008761233574) (lf 6789149501329412243482) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 116558702747794) (lf 1116987273641295879) (lf 116558702747794) (lf 116558702747794)) (node (lf 97318457409680) (lf 7822320309438543102010) (lf 97318457409680) (lf 97318457409680)) (node (lf 6375989323) (lf 738665112659066888) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7305739406784581795878) (lf 16040943791) (lf 16040943791))) (node (node (lf 1279038238836817932) (lf 9150539909450900865052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136351858475188) (lf 9150611993433217990732) (lf 136351858475188) (lf 136351858475188)) (node (lf 1761367) (lf 7305631306099873546252) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 936859780147445834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 125356406571173) (lf 125351037239336) (lf 125356406571173) (lf 125356406571173)) (node (lf 954875284611965122) (lf 1103486371437723656) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6510288977) (lf 7010483406417541988374) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 9150485879449511854132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113813212455107) (lf 134702523285560) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738633) (lf 8781442900588476366880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7896026205551422750854) (lf 1117010363385823243) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112869924) (lf 981886980865081402) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 53331750395977) (lf 8781442887394336833544) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 792726998811541546) (lf 974899) (lf 974899))) (node (node (lf 990879889489035404) (lf 8634112140179386712092) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 1026937269984690260) (lf 1564735) (lf 1564735)) (node (lf 118211594469526) (lf 7453313345080875483148) (lf 118211594469526) (lf 118211594469526)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 8043600165833586163756) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023060679) (lf 134699570495500) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 6494019608349008805910) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 9150611980239078457396) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 134706147213400) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 936836690403262496) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3825475593) (lf 1117021358502264843) (lf 3825475593) (lf 3825475593)) (node (lf 93696104730989123407855654) (lf 8634031099575349706824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 74773770731528) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 96764003287088) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579287) (lf 94565516541992) (lf 10671579287) (lf 10671579287)) (node (lf 1564831) (lf 8412697199984778100822) (lf 1564831) (lf 1564831)) (node (lf 5973385289) (lf 7231817312605183361044) (lf 5973385289) (lf 5973385289)) (lf 3326235))) (node (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339370061833) (lf 918828888426643500) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874311) (lf 1103472079396962336) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099004218327990436) (lf 882787996242837526) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8486466144289054965814) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 666607518621007880) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 8781442902787499622436) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407060603027) (lf 9150395794262824747036) (lf 120407060603027) (lf 120407060603027)) (node (lf 855784546461073558) (lf 1053952271484534856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 882809986475393086) (lf 1941725) (lf 1941725))) (node (node (lf 2617548835) (lf 900822184887795752) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1117012562409160794) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 747678907909849108) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 116554675683368) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1117018059967430756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 936830092259754004) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81605370723245044590002182) (lf 3408225) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199746654370) (lf 9150611975841031946284) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 936859236700815496) (lf 134701315194918) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755045) (lf 7674674281662374150170) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 1116991671687872523) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 7822338323837052616762) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 6789149491433807593480) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 8191183122324250886182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506840682651) (lf 9150548916650155622428) (lf 121506840682651) (lf 121506840682651)) (node (lf 1414164371814629418) (lf 9150639015030982262860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641470535) (lf 738667311682322444) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 1071971067906293840) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3277119) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 136347495694376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276964864197) (lf 1103496267042521096) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1859683) (lf 720658409657204758) (lf 1859683) (lf 1859683))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577771) (lf 8412670159695316156468) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206375243971) (lf 134703328591940) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642281) (lf 7674701306558673305632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5972877333) (lf 126450683084811) (lf 5972877333) (lf 5972877333)) (node (lf 1387139475112755220) (lf 1116994970223116346) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553310987325458780586000) (lf 828737105206640648) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1666396739890462770) (lf 7674755355251759988778) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4228128799) (lf 9150638988642703196188) (lf 4228128799) (lf 4228128799)) (node (lf 1432179320012849198) (lf 1117009263874277460) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 48934106603593) (lf 936825695286984716) (lf 48934106603593) (lf 48934106603593)) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 9150404810258172526636) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023109831) (lf 1103469879568367636) (lf 127008023109831) (lf 127008023109831)) (node (lf 55531981545509) (lf 7453277321781414592534) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 1116991671688364084) (lf 7449485359) (lf 7449485359)) (node (lf 1495237412451287052) (lf 6124949611188743929864) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 1071944679627227168) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10330573028833030750228) (lf 85768349745180) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 101717107957911) (lf 8634040106774604464200) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586627) (lf 5903624713299868942348) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 7674728341350577111096) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966579351) (lf 98962489376808) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 1053959967663194198) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 7010483405318030360596) (lf 8120901705) (lf 8120901705)) (lf 3522845))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860678582308) (lf 954857685445673004) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259986953) (lf 1103473179177041956) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 936831191771381782) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7748434236364146507923) (lf 100064618266664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150566945342316298294) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 7674521149379438624776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929895) (lf 828752498369429540) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 837756402579759250) (lf 7379535384781250838556) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 954875278705459276) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522515988) (lf 6051207673089068548108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1949886) (lf 104460584681534) (lf 1949886) (lf 1949886))) (node (node (lf 11208532131) (lf 1116994970222805032) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 9150621008329054142554) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 6789194534027151147028) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 981902372551442472) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 1103458883646619656) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967070879) (lf 5903651740395191353366) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 1116987273641852972) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114362699776136) (lf 134701583761450) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129454243913) (lf 738678305724858400) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 100615985488019) (lf 1116994970222805003) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 7896161328929044070458) (lf 12148170899) (lf 12148170899)) (node (lf 16040730831) (lf 747672310840082440) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7674737338654227218470) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223348365) (lf 1026906483659112476) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 8486466160781729382484) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151126) (lf 747674510937079820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 126451354222632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1103512759717183496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 6272631657866327261206) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577765) (lf 963869282746941492) (lf 130304007577765) (lf 130304007577765)) (node (lf 981897982156300482) (lf 134703462809670) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 108807751488355205487591464) (lf 882793493800976416) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3825393673) (lf 7516979211) (lf 3825393673) (lf 3825393673)) (node (lf 101716973625493) (lf 9150620990736868098106) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858317001) (lf 882780299661443080) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 93465468403754) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 9150611997831264501844) (lf 12819325111) (lf 12819325111)) (node (lf 6510288983) (lf 6493929535256949604372) (lf 6510288983) (lf 6510288983)) (lf 3277079))) (node (node (node (lf 13422895238) (lf 3490125) (lf 13422895238) (lf 13422895238)) (node (lf 57728185999399) (lf 8412553061706957799468) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489772093574) (lf 1103490770289606676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 7674674279463350894614) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8633977046484216512566) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323595) (lf 5534689829625983565832) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690218) (lf 747687705076613156) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 109958679756872) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 6493920523659648335884) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 7674755362948341383224) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214830097) (lf 1116991671687872552) (lf 2214830097) (lf 2214830097)) (node (lf 12819308705) (lf 1026938370301657174) (lf 12819308705) (lf 12819308705)) (node (lf 1558297154224275482) (lf 720657310145576980) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359011))) (node (node (node (lf 94568470151309) (lf 3490135) (lf 94568470151309) (lf 94568470151309)) (node (lf 58827831877675) (lf 963864884700430380) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 1103489671851704356) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 999881587628425238) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5704687637) (lf 6442778635) (lf 5704687637) (lf 5704687637)) (node (lf 62125695672361) (lf 8486529194683838267446) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854107422429315212) (lf 6051252706886319079432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 1071946878650482724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 981886983952621714) (lf 8486403079600620503068) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639465) (lf 981896875395989580) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 7010438364923710062604) (lf 121510330785989) (lf 121510330785989)) (node (lf 991345) (lf 936856480538820676) (lf 991345) (lf 991345))) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1035953265466703968) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 7674674278363839266836) (lf 14832853197) (lf 14832853197)) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 98967590576290) (lf 119853210615848) (lf 98967590576290) (lf 98967590576290)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018385) (lf 693636812966674454) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 9150404814656219037748) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1103492971191943216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273269289) (lf 7305703374689027883040) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 819742003734659206) (lf 1117004865827602443) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824099) (lf 9150539925943575281722) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 765686710423339016) (lf 14966972615) (lf 14966972615)) (node (lf 7583965233) (lf 8781587019075087368230) (lf 7583965233) (lf 7583965233))) (node (node (lf 720662262378037388) (lf 8486529180390187106332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155454618) (lf 981901273442500692) (lf 104466155454618) (lf 104466155454618)) (node (lf 118211661586583) (lf 7305703363693911605260) (lf 118211661586583) (lf 118211661586583)) (lf 3244301))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 136347495825448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497987) (lf 1103490769752735756) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772475619) (lf 6272640665065582018582) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907620) (lf 1053941275965521972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1053962173398212802) (lf 1103512764146368586) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1630363545429098570) (lf 8781541979780278698016) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972959253) (lf 125351842578443) (lf 5972959253) (lf 5972959253)) (node (lf 1098979476296204436) (lf 918844281589432392) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 941365585509941392) (lf 891787499989942280) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040053) (lf 891809489148756016) (lf 2040053) (lf 2040053))) (node (node (lf 10805829787) (lf 94564442800168) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 1053958868554301524) (lf 12819292335) (lf 12819292335)) (node (lf 53332287332425) (lf 675621313871790100) (lf 53332287332425) (lf 53332287332425)) (lf 3195163))) (node (node (node (lf 352267) (lf 3260753) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 7822320301741961707564) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 1103472078725873686) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 7453340372176197894166) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 6493920521460625080328) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 765702103586127908) (lf 15906726117) (lf 15906726117))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552530086) (lf 9150611991234194735176) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14430134419) (lf 7305577262904345001996) (lf 14430134419) (lf 14430134419)) (node (lf 2040052) (lf 999900278654959672) (lf 2040052) (lf 2040052))) (node (node (lf 10805829789) (lf 100062001020968) (lf 10805829789) (lf 10805829789)) (node (lf 12752191648) (lf 9150621006130030886998) (lf 12752191648) (lf 12752191648)) (node (lf 122610379350171) (lf 6789140490831622602772) (lf 122610379350171) (lf 122610379350171)) (lf 3162407))) (node (node (node (lf 112161730035853) (lf 3473755) (lf 112161730035853) (lf 112161730035853)) (node (lf 90068884532267569981440010) (lf 8486484153190006341676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852041) (lf 134701180977188) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 720660608680460314) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117108525670547) (lf 918828887084204043) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795094032) (lf 9150620988537844842550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5436465223) (lf 6125057697579801018376) (lf 5436465223) (lf 5436465223)) (node (lf 16040943847) (lf 792724799788285990) (lf 16040943847) (lf 16040943847))) (node (node (lf 15944730714125) (lf 9150503880653881835548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 1053954470105055308) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 7010456379322219577356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 936857580050448454) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 1117002666804314152) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 126451354222688) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 7674728321559367811092) (lf 14832738461) (lf 14832738461)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p38557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443602081c1023d42f637482be8fe31fc413e50b5a17a0ed222cc04508b1415e066853e9063222c41847e385ae00ec3f147e7a16a1f9a3f1c1b5071a415c1da87e311a620b2428c83310a1442e3cd87bd91c21ef2884c05b015a0a840168066a20f00742165105808607041aa811ea2070704052510183de08823f9c4470b4d1eb63f9827e80ab00fc02a408f8f5a023a833c03f20cd43fe06790fd8a26029287dc0cf21f314540524051802e014287bc78700d543d638b8530a1e720f43c850f18f7e20fa7fac0371fe943be46588a0a1db188c29950eb87da432a83dd07b011d43a61689056a1cf033c87150e5907e212e471884aa1c70b7405247a7806e023c3d388e10f22013c002905aa1c3032c0f150df8c46182286ec04305be029286dc4750a5d436614c82f8a1af192c110482f804601aa1d8c8bf105e0ec23fad08f0fe93fd612882ff1fea415a869c4fd006e0fb486950d5806e434e23484368f2b1e5446990d190120bfa3d5c7ab011d433e42c8530a19b0d7434347ab8f56423c02747b18f62023a865c6bb094943263128fc28f0b00dc3c250c78f4e023a862c80505fd430e1c683b0a0b7416c11850bda17a023a472cff505fd232e47288cb0e5d43060f882c4a17f1894299507ba0f608d285ec7ad217722fc41750698026023c83487808ff3222c3fc483b91a620ea85cc1f1058142de06e905c908f20cc42350b591161f12859d04521351e1e3c3808ea16307c410f47a98f52023a835c38d011e41ac0ac4fc3811e14cc7e187a6a0ef07bc83b50af83de087a825c0dd0082412a856d08f0f3d09ee1c6827aa157153430285d6a09b010c82650a980be09ea408c8e51021208e4728822a14f0d441f050a590c620cc3d247a38ff2222c3d150a381820ad403b50a185be08f284fc8150fdb231c3f6409981260264028478b8f1621b2826c2df209921ee472887a8f5f1ebc047486791ca219a84ec30d065141ce18683908fe341cc3f8509b861a0c9a84cc3e520f302fc83c50978a2e029282ec041039a417284ac337043d4236186908c8fe7023c83487f2a12723843f8509191a61f8a847c8d30f291ed601c808f0f6a0452846c32720760e42410c8e71041420e3f9908305f5204640883268f3b238c3ce5089a0a20bea830c72f20c2224a83fc8e30fe541ee83f87e28fbf00ec84447878f4e23843cd477f8fbe1f9c3bf87870f22211483d48418f56023a3c2c08f0f4e1eac3bf87850f22210483dd07b009d422e4698840a11307ac118508787da165421e49ed947609dc4f6508580ce0be43ce908391c6201a840c51101491ed63da907f91a61eaa83ec08f0e2e1ebc17e880b8f0e202a83dc007086d41e60cb8076a0ef0bac021835104791f0e45f87c2a0c7418c3ef50758fbe41ce3bf880505f141c647087de8f7f238c3df506f83e20a5a41ec8e1107941b6047906b8f7e41a647187a8a0cf02f4028506581ba047a3dbc7b7117e1f92831c8e10f21418647388c8a0bf1e1c3f348af91ca22ba82ec353023d416e3f3808f0f0e1eba82cc2e70525415e0f5822ea0ab03940bb505385f24146047880511c21e9a827c04305d641360f7823ca097073408f4057807e015a824c01f043d207e3a1841f0bf615f23c6c78d103d40ee81d88208ec31d0c3b0501b83f207ec39e48dd8bfe406a3c5c78b11b9411e0ab8182a08b235c821c8e5102141063a28311067540fe39f83830ec140f67f280209037239c40d503b91ce203a81cc54b0add40de2fb8768a06b044c1a448cd919a1cba819c7cb10d32364434487990f2239c3e45031819a0f923c7c78f10f21752817c881112220a2816c8e710f11d7e39f875ea057175c397887d11b22332814c86510e3239c4385027873e0e8418f8290a04b407c39e5023865240863e5881391b2204a80fc01b003a192280ec1ff05d20a4280dc1e100e2068a80cc7510b6e044c2cb50178e623eb241bc2e7051d1df617282908aa317ec372842509dd15162a58551081e004c41b88e10ef914ee29d80970a8940563a086630ece15f2809c5af202315242b6500f803a109a806c2e70521402e1de839ea01316842cd80eea00f00fc0638050a00b078c0e183dca0070cd407081049f830fdc7e050018a320fdc25f4fff81ba04127fecffd1a86119c69e4ffd9fda35142358d3a9ff704147fcc01b04453fde17d8ff58fbe23844024ff38126025c2d3861c9fe3147c0e785a10c393fbe04b80a103c53fb623e84651a7d3fae42188bf0f6d3fa618983389fcf02740104fe583e607d439e4fe3808a14642284fe18a3612fa7efc33702093f7629180a49fb7038c2b24fd98e6e16927ebc5151fab071430e4fd38382078a7e8c0c51f9f00fc028488391c2220a7e6c0dd020d3f2e39f87609f9314542a14fc7807e031c02a4fc58a5e20f47e1c8e110b13f0628c84b69f7f07140f14fbb87e23eea7dec513008a12141f7845280a700fc064848b00a53eee2698fb98a2212da7dbc513091211427dac55d0abe1cec39983391f67086c0104fb18dd23ebe3998fad8bfe1da27d5c6c91f530ba41494fa783ee0a3a7d2c49b0d85225647288949f47126c2ed4fa181da05c27cfc7370d0e1a0c176823c9f3b3e745d685b117a13e762da85c117353e6e2ab855900413e660fb82e504893e5e302854d0ba93e56294852d1705) (ReplayFast.packedGroup 6 0x1aa4562522f8c621952916c5490b5a15ba915c89f112548a62ad85eca44f037c0b752258aaa207a911c5550af948860618540a43f0fdc229521d8ca6225c458521b8c7a086433251f5a3ea133a90cc0c300f5485e1f88426a42b206419352138e7219a2908c5f50aaa15fa907c867112a194c394856ca41b15542c1520b843a0cf2904c4250b05481e21192058aa61602901c5530afd48062128668a3ff40ec84e51fd90d220928fdc6390da947e62fb84b10bd547de2fc91f2a3eb22b442951f382d217b28f8c63d004147be41c885aa3db18f431d8020a3d715542f5494382060cf2497c943125d47a607c8186a3cf074c0c251e590060a9a3e4c8210f91478e14486d6a3c3215443f51df861a0e4a4a1c77b128547760f88290a3ab018402d91d4a3b7018402f91d2a3b30c4c8ebc3bd0ee21dbc1ce82e90a461c328eac52b0999474e31986c4a3a30f1428e870ca39f152c2ed51cd80762114845905f1082002c11851cb80c2142444851c9817e02928e3c8dd014947162fb85f0a1df43bc33b51c3866e088a8e0c79d107d46fe13591bd87da11bc8ddc437237343cc02751b7838a033487c51b5807216544668feb022946ce3a28741044546c601480b304d611ec02751af8c7e1b5285ac2cd216946b617185170e1946ae072910ca353183c2ad85eaa34f071c072816ea34b1ba427b51a38bca3e828d0c70f0cde1bda8cfc2e1060d46760e3811ea337037c0df818b02dd46661138221062a0cea8a5c3ef0b42452a8cbc0af005e1324035514d8dbe45328cac16f02e603b42f55083853607a4841453f860e028c29f5193804e013a88bc647222d464633d873ca31f192439e507987b6032c83c819705720ad403c9163231b17ec3a18768a31717f43b4518987f60fe439e5187908e10d2835c05f05a641aa3d6c05f05a60e343d65185a0c608c28c1d085084d46062898452a2ff154c2be517d917221f42ea517b85c61dba8bcc311067145de28f8458a2eb14044485173803604128b8c79910c614ca8b7c1cf023d45b637086daa2d71c143b651698c72198a881c0412205459e2e8815ca2cb0eec0524fdd83a23f728b1c107021a038419c51618aa6207a8afc6290a5d45761f48434a2b7161c090515981ba049a88dc1cd0082446a8abc121003a11428aad0850855454e1188011086d45461a08234a29f0b2c33887110ded3f761778fdca29b18e436d514b8a3e11428a4c30d071d451e2648068a28b03247e751438a2611428a0c5130a7944fe3ca804ea27b0fbc213513b803e10a289ccfe504413fde16586710e223fdc11851378b2a0452867c891219d089600d8224a26b0fbc22c5133809e418c8745131a11e013a897c52107de114a896c789101d44ae38b82fea2530fa421b51278a261162892c6e3057d448e17791218a420292841c2c9210609f287fc48900a943de42c852e90ef21dc3eb50eb87de10a286dc78d0e5d43561f7842aa1971b8c16050c78f2e202c17c50bf819a078a3fac7f5009d1fc602f81e90fe1421e0cd8768a10b0fd41f9873c85770aec3b4507b836e224282dc81b101d4016056802d054240127efc0dd1fbd1fc616487f0a00b016c8424ff580b643da7f6c03b20b5153e01d907a8a8b153c2a248e785963fd23bfc03d0efd09ee02f827a91c702d486d48e18a0242fa46cc2cd05fd234e03090ca91a3018487548cf8a1e1832466c507210d23262fe9004918f011487f48c389fe4352417c05b105d230623f8fec809f00dc027415980ba0562117c03b045d01ae02d806a84fb017c13e415b80ba056a0aec05d02b910e601e8438886f00f421b406780b6019a250c061094110d601e8434887b00f421e443b807a10ea119c03b046508de01d8236846300ec1184235807608d208ac0390229127e030849e89470184251406980b601a2036c05b00d922fe29584ca84ff017c13f44a580c2129245cc8d9119921d646c8874912f236444b478391a61e0a3edc8d30fb51ece46987b291232384863484991c222e241ac8e1109120ae41a882a903320d440c4803906a200a3f7c8350fdd1f3e41a87ce8f7720d43dd48819122220243bc89110ed21b6448886c90af224442b47cd91221f32459c8c71165228e46388a290ab231c42a4899918e22623c4c8e70f1107b647381ec915b239c456489f91ce227a419c833118522ae41988aa911b20cc44648639066218a445c88b118122a644588a88fbb222c3ee4889917e22223e9c8bf0fa51e0647187809073238c41c47d991c61f62397c8d10e5d1f5e467872e8f13232439741ed8fae07b2009c78900251e0e3c180128f031e04009511f871a06d416983aca1d300ec87450a1808642827dbc0451f6d44760668fc88ccb1d04332433d8e8a0cf211ec0430479091602182448483010c120423f808608fa121c043048515fe3a1857e88a70114229411f8082047a092c0410249049e020812682470104091412180820482331c7410cc519ae3a0866a8ccf1d0433346698e8219a22c2c7430b0916063a185808afb1d0c2be45838e86160a19dc74506750cfe3a2833e86731d1419c4455808a115222bc04508ad114602284509fd31d147f44fe387ee3f8a7ccc0431f31446e1779096a2330704832c04120c9445e3228020a22b1b843b45113854e444640a87ff918e1ffa887c6e50ed1)) (q (ReplayFast.packedGroup 6 0x11c4264802f015e16cc2db840f23de14ba9d9c5b30b6e16f45d753338cea4cca9d8c5ff034d4ebe2a5856ca75b136c3b453ab8ba218729d4c5e702e142a685487f9252d360e0c0817b1b0540161659004a74f17dc27a53a583024e923c0c05f03d61e029d2c0ab00d14e8e41883b2a74317f490140d78066035a9cfc7370b054e762fd85530b054e6e150806aa733079c117539790de2064197539588d611dc699537fa6fe3dcc2418f74a6ff11e49bf539388c611bc2368f7aa72307ac7f6538f841e0cbc9c6d2d10cb14e2e236846f08d23e2a3efc2d10fbd4e263ec8806a70f34fc22f8d38a7034e0469e53858dfe1dba9c1c7410dca3eb29c0cd3708c2351a9bfc47b1f0924d63af893512754df69be847f09023e129becf7f09063e0249ac77712694dee3ae878911a94de631b8664a6ef1cdc2d34d259a4a34629bac7451f594dce821832e9cfb17ec9014d819b0239f40bf8d869b0306040bd8d80a413154c2fd9208a6e312c436a536f8dd201d427c536d87da127a9b5c20f0cb146ee0088005237523be1a188eea6d3104441c8792a6cf18c432953658bee37128e0d1c100d14d8e1c28fcaa6c31b9c3b4535f81ee15d2896d12d064d4d76123824b1a45485690a922ea6b738ec68281311d2d3a6e72181311d354d663a79060a6af154c2d34cf999d204ec67c47b7846e1edc08a4d25848e34929aac4e30ed134061298d00a6a70ef41f053518bf21da29a7c0f7213a205c43692b49beb37d466f82591bc54d36955909ca697010c02083cb06320d9a9a4c25104963b829a3c6e7043a484c19c53458dce19aa9a1c04500864d0631b8686a06f1ba481b533f8da21b4c341533d85963fb23bfc77f04614cee39b873b0401442e987829681af02bc0db817f0ba6451c88580d6a67317e40d3533787d2117c21a533583ce4cce16c8230a6630424082932f8bfa15f2898c52f22622172996c019003e3e6c2c0532b9fce114a994c52108a54c9e1f884b681af035c0bf815aa49f17940bb47c5a03608f20acc38d053a1f140ac8003001e493a3e2c7c50f861fe43d0827b000a019a992c26905fd4c8e2e9815c876b06f416d83b4a49f0b249275321807206ec3d7531f87fe1cf298ec0e1062a041298dc2d1046d4c6624a8428a62f064491353158bee12a48d45313817a0152988c51d0d9a0ffc25c4aaf9f4a21fe459887e910304841b347258e8e1d243a587250e461de43bb8aaf116a220449a8bff15e62f4498183c30c06184430d86190ede2f9438586ff0bae17540528c0302aa126c5c088dd1336055c596930f86320e7a557c93517fe2bcc5e893030786184430d86190ede2f94376870b0dfe029460186bf0d82126c13a8b81248a2a2413b92311659193640788190f12237c326875c92c3258407980f7130125864b080f5155d4c3602180a4a6170c3c0ab902a970b18cc31a8b8490f3175c43c8184a5e3019497853098aa61cf2893c493224e125a983c6330ca54c163928727255d4c0e1e18770a603156c2f5921f0b554bfe03d81a2a5fb18dc33152fb90ae226a90bd2170cc50a0e31c82830dad4876319921d0d7d4be618b810106794bde37786350d7d4bd6374807505814bce20b8020a5e306248198572a5df0dcc1168f10a5db18cc32a9215a42a2272195c0f1065546168c2804ea5d703d495a52e9874e1dba973c73906714b963a792e3845a43ba834c3ed20d14b8618383e4a5bf102c96ec7d725b721b42b652d990da1f5a96bc5ff09e94b56376876ea5a71954968c89910294b3e18580f306514b361858328a5971424964c6fb11161eba963c209258b18cc32a52c38e720cf2960c49b0d7d4afe3528654a57b18cc13b86c0a577126c2ea52b98b8640e295bc49b04ee1b0a81ac75120694ad62a485b30add40a6814856ea56718cc13b849b0d894ac62a585c301ee4abe2b792ad86524aae40c886ea5531d9c0d14e8584ee3a12952c54d1f4546f6104922e9b9f14148de4d858c2217ca6bfcd7f254a373c0bf8d849aff35fc73d52a79f8e0f926e2c7450ed135fe6e281811afd4a960bd817d1ab54a8e0bf8d88a5430b940fb823ea53f032c91c529d85be4a52500ca111402101c4f9529b83fa07fc39e52998e7a07fc1d1529780be0b243d7529583de08fa949c0cf0a814a4633a843aa51f12e425f928d8bee48a2945c0610a0e2242944c26b24de3c42943c2d7037a2102942c359023d4a0e30f860aa5030304156807aa4ff07241cc816ea4fb032c93dc1c3014949e60659277838a029293ac52108ad49ce16e82ab24e307c4147526fa4de349412a8f00a4df09a412782671a3149b635386a116c549ae34a869b0d1e2d728f9c55b23e549a63198656a4cf13142618d5ca4cb21a445852639aca04e46a552618dba1b8425b525f90a2004a92ec5210ed9496e06680bf1ac5496627f8469237210ea92bc6bb210549560119253898a01a2928c5d3093d493e14e80670f4642a2926c2e70149492e8008fc10dc21b5a924c0eb02ed491e320873ca48b0c1437480730581490e16481e9053609f2920c50d0cde10da91fc1c701ca049a91ec51f08ad487e28c921ea4770e6441b523985be0c1a91bc2b9246b030403d523387be06660cc8768a4630edc18c839c958b17fc03a81a693a32b144e889d70d4a2b1a4e8c6af0d422742562cacf13aa) (q (ReplayFast.packedGroup 6 0x1daa3bc77d073951d639b9474a01b06442c143a3874640341cf49e186de0de44f0547584721a2aa39c47d08ee11ac7b854718e720e72a37c813112e0cb4a378656a0470c2c079836d2046061aa37c40301e2160aa36d2d3065d51ae1848328a8d32e9c53793e1141d519e14883bb073929ae2a68a6a874b0c641d252dba60e4b6c44d54658a96518e2a48bcaa8c3152c53f545f81ee15baa2ec36b064d483e205920ea8b703c4197545984ea0b0aa2bc01b052151563988682a8a7047c2d552ada55a15d2a18d43111355146185874f0f1147c68f88664a89f0c2c193544da5a20cba95fc77d257d512e95692b482a721bc3dd8152a893044c43787bb029d511e22385a2a5f7133c97d8656a88b081c513544386d23f2a98fc3fd263d510610589bea87f17045e6543d80ca0a9aa1dc30b065950e628e80a4a86f0c641db839ea86b151c2b7505b868e416c96654339136227440c886d065a1cb42b9543190da15d2a17c20b245d50b628884b8a8570f2c3b8542997f616b45ec542788164042a12c319248d508e1fb8519097150861fe80ed1fce12faa0fd0332459507625f851109f12d562e685cf16a940be8178392a83750643bd8777175d50665d687791785505e050811ea82b007408454138a720292a08c55d0041503e1ff84bea07740ec8a4540d8ae6502e436889aa81307fc0f88664a80f17042e28b56a80b1cdc2d1540388424bf2a00c1c701ca05c29ffc8d72086219c19493fd8e5a15ba9fdc0cd0a854fe61de8770a7971d3c9e553f78b7e15ba9fac63312294fce4588813065d4fc601083211ffb157c39e48c19ffa23029f7c0bb219d4fb60df83e0a7d740ec84d46c5917222c436253e9884219a29f3c9b101f22f0a9eec81306514f2e45c88b0a7771a6c5fb53b7860a0b129d2c77718054e5e9cb8574a73707dc1728296a7270e1c1ef537f8b7e17042d68b50a6df17042d68ab8a6931a3490a5131816a44c20acc2cd02b14a260239288a37f14148df506b836a41aa3d6c1b50f5916663a48598a64b02d49e55323818a0152977c2cd26494a4634e92eea50f02ec895528380764a1a93ec5012505496605a9258a36b06ec8da51a18a1a46827fbc2531fed239e05988e6a4db1b8c9db524f805a4e6a91cc25526911e0601d8780a3f74e4c9bf51f3836e4c8a8f2c7432611468e2869290a33b1a3c9365147815e451a80ec2e124f909ee169827a91c302e447048d9816e2362468c50511a1233e0de88ce919b00f446646c38bea1b0a0fcc1f927b93e9e27e93ba928b072c9d4493f80564e9249bc5ff26dd0a0e371828292630704090492d818e48e2494c68d245d24862fc91f2923b03948ce482f815220ba48dc3130739243636f91fa9217072c92749058396468a481c6cf203924061728fa691ff0e643b748f7897612e42aa83f10b0523ce33a877e91db017402f91de854b0a9447648f18a460ba405248ed916e1d7c4a548b78ef224da38ac39907c10a9648582a50ef61c52400c20f054d1c56476876700c2016c02f89310dc61b7c480892d041e0a9c3fd8801205a215c2678403081624842be805d00c2151c2aa85db12511b0e0b493c4854b23b415286c323b623c4373875f27d11c4e0f7823c8d8723b445a885723aa0a9436188b510ae47544588897125a18cc48a88f68d871b9c48042a580c2016c02f87130d8622dc45a880310ae4f9c152471380b6017c389871505491c4e030805b1002215c38984cc91db0174030805b00be23b436f86e70dca246c48e88ff11e61b0c36286ed0e561dbc38a82a50ff620841c9890c91e7016c02f88b710060a9417b88f291db23b449f88f18ef624b2476c05b00be23b4478891d0dc2251448291db041e479445b48f18dd22472476c8f111da1b8c374891b23b618cc4588897122a23ca478c05b00be083c15387fd0ff6204c45691db11e21cac193877706d23f2c48148f180be016c10782a70ff622b48ed87fd112e204c48a86550d42240c7e58369064e0c2c81f88f09207251c370891e91db23fc370890323b618cc4588897122a23b29f4c77712114afe18c835ea56b03dc95a491584164afa486c3bd1229242e486890aa7cf1c7c266490d8ef624329f2c3bd0edd4f8e1e1876ea7c31a4c8de53df85be090a3f5c693041209c491788950fd54f761a68240a7b707bc12051bb896e4532119d1bb04654f6639c8686a7af18e436f8664a4c3498436b53d586260e7a9e9c0c300f94f3e28e82e90da21c323bfd1bb0efd4c6e0f5931aa547156c30885a2a053184491445998a9216642d890289e5b3d647b286bb1e5939fe20592688b3316c42a485989b07360c9518e7e828b051466b46a38d464f3a9c5c6a30d2e1ab46054b658c6e1a0a4fccb650d2a1abc4fc4b6593fe1a645b24ffda6fa3ff2460d37d1a8a23046a3537da7164df29e8d3cf16be1abc4fb53cf8d621ab451a49f1881610244f853cd977a102c5c6526b8d1a1a8c3508b6496b72d7c9358b5aa49f03b492753cb88fe18a429953c9817a01e29e3c1f104414f162aa85eca787072c91353c18e7a42149dfc64300414ef61f79142a7770fac261849e8efb07dc3be53b98dc2191425786d4a76f0a2415f4fc3859a02ec38e8fc2a76b339409b8dbea3df11c4264802f015e13fc1f491ef266e20fc845883910ba103c2e1852ea3df) (ReplayFast.packedGroup 6 0x175c43e88690ef65324567512d8ebe2484a7349038e8a0c4c1de93f90ede246c30c949705d2240c3be859b0d0e1c32854c6190ed92a969fc8619077a1dbca51816102ca48c49a5831928ee5284481859d014a1cf40f0876502122a940d34bc5859242a25cfc0bb0e2e0b3c8444ae58ebe506a3ebc3130e8a528c1de93f902aa1dbc48d86030dda525c13a85472a7221fc2eb4597a94605a47598597173e1f5ca4f95572a3e2f3c53b8ab715ca2f14319820f06160dbc2a5912caa3f165c3eb87771806165c5cf87d70eee555c56085490b623acca4f863315e60c2c1b7878925ba193446a83270ca21d725d5c68f0d5228a23ebcb9f294605a42cb8eb30ebe30145e9949d15ea18cc3a8955715860c2c3eb886d25692e7ea5181690b2e3acc3af8bab175e29bc5c98b9f15ba18cca4f854d2a3e2ab4107955586160dbc896551f8b2e3acc56e8b9314de528c91f83bd0ebe246ca8781f12766044c50782091c75165e75994a302d205543af87790ef65554aab85972ab22f2ca8f8aeaaab3528c0b481552ab22fcca8f8b02aab315243198bf5215621f4aa3d547160955563bc955515c5165e55c8abb153e4dbc2a48596aaaf528c0b28169077a1d1448d950f003e159494d5543912a219c96295430add165e3a881130b2d55565ce8ba5276651faaa9d2ab0ae553eea7d880eaaa3523c052554f8a9218cc96e554da5a249a2aa5d40b24d147868f084ca8f1f1e3c4495549811e2224303546f8616551c2a3946eaa8f0c2c3a888b8aa8b0c841d1554381e25506101833caa7f080c19c553d82563942a9dc4030cad54e631986c0a5334a641d15537841e4bb2a9ad0430f7154ce31a874f0dde54c61168676aa5f1dbca96c5230ee112a630a84a90bdd51fe08987510a9a165e30290ab28fe165aa95c619088616a2a94c51d263e12faa09c5372825549e43f86bea24301148905525803e1592a91c4430e1954862b9940b260d547e185836d256153e6a7c94ceaa3b083ca27551b84124f72a8cd08508512a463188a9095bf2b7c0898b9490eb153430288752155520e8c48458a7bb102c9d7940b0cb107fe20592da8137026c3a0875f27ba0c4ca5183bd02d2246ca87877d294207fc0f8833d03160f8418380970ede1c3439e93f92906166c343472185ee1c82957c30b0a964abaa8bc1090341520e00f9482aa2b0bb43e255138a924b725a1c5cb0b6e2d0a5a6c5c70b662d32a88c5cb1695543e1de891b29420a42a86c6ed0c061db2a85c55d1f6554260b085230c39541e0748122aa0b02842a055038dda4ba27cbd47f1f2d54062ae843f080153fe28d84baa9fb157439e54fba05a175aa7cc87d10d24ebaa2ec30b040e5172a7bc603295540662a68605203153d69798662a9e71df4a78c3510739512e07b944aa9172064a4554ef83de1a1a9eed4a927b953b628d84b8a027101480953dda7ba53b4a5ed4bd158553b69ee94eb8ef252eaa72c63729b54f769ee94e529d32f9ca73c77b17e953963bc94d38eee2f929eec09b2706534c9ee877b182a506c5c8854b093652e4a71c87d10d2532607b92b8a7bb532404d8baf170652746028af509360c2ca5c887d06da03dc9ee54d38ef21ddc60194c92706534c2a58b81093652e443e881315e62a24185836f064e081c51654e1888e1252a6fc1f1294d537631b8666a9b7111c34154d9888e1a1aa6bc36d064d5356a68856ca9a7026ca0d54d190aa21aaa67c54b0bad53360d081a5017e01eaa64d43702c20594a6454cb803e109aa64d2310efa0c64a3b930327c6220430c859d05d21c34a63c7410c6e1cf2490c611124153162e185c716b1530e17b82a2a9830c2c3a58346a93b2f9c2a58baea9233e2c76586251f21520e00d856529214dfea59839c8b5f16bc9bf85cd27662e722d7d49d290616baa4ecb93175e16e45a254838b6217145a645af96b216bc5e9409d82420d9204dd49d083a026ca4e94830bfa0272a41c3bd27f21dbc29194830c3952fe28e876ca97b1dec56754bb8eee2b02a5cd3430ba9525631a86ef0d813dae2e685bd156d2a961ce83e105ba030418349cd954a1ab435789cc954b27543598aa48d871abc34e8ac8813b155436181690c2a52542f8409b8aa652447b5809d077a026c3b754b7a9660e7aa5ac5b714f54d0e30193f88137026c9a1870c9edb148c7ea4f6ba96600840b283a29d6750dc0b28eb29ed316f42e78b4c9d6750dca3b816102413abe04b861c8c4318847b586291d651886310861f1d5d3ac67588f690c4a3db2a59c31f06420082a4ed4a90bfa45fca4e54b1877a4e4c0c594a2a93b4fe4a4e93f90bfa160c1de94a302c2062c30e83e1295f028c04b8306a82f400425d94170b5552b61de83dea9570e9c3b8541da83a13daa54c1692945529e16e8290a94b1ca496a86bea907072ca41549d877a154ca4e54a3877a409c1d094a185d21dbaa4fc7490e962b92a3bc319079651dc1b3549d8e760e7c0e5949b8c3a148c3b7549981461872a4bc39d12061cf2a4ac42529270fc425c54918e820c7c31e873ca91f07841f04881876e0c64440548d840e0c9aa45c369064d522611c94878d0e1a14a42c52108a1520e04f81d1204d500e3729402a9033f9410f52bfa4620edc95f487590fa21d480c547f90ea21f2a20c20f288151f600e8104a8f7190c39e54798182)))) (q (q (ReplayFast.packedGroup 6 0x52d6a5a8a8aabf3206446f875cabef109427c55f58396067aaf9c41d0aae160a6d0c1d1073d36366c68f271b420a7c7714d8d9b1a0a6c1508d989b1b363414e8edcabe3564caf6556582ce5592af7c2dd052557b62ad873cabd70b7417186d6abd3485c48655e785ba0a3aaf2c277071d578e0e38120a28f00bc8a355e183e20a52aefc1f3043d57761b88377153d576e189833aabb350dc1eb93d5070d4ed69da8141025a33c2aebc1c902ed575600d821ea9532f2ca548be0aba70fc401055d1897a18ec1f88668ab9f573c6eb8ce5026236faae7d5cd19e204f471755cd825204ac67d55cb9d6e34dc09e8e00ab93109c31d8664ab8f0b9c14b4acd959a2912ae2c6bb04f9570e1fe84b6ab8301040e680e92822049aa85c7412b621d047fe950aab7f152c96e55bd85d608faaddd21f29da168aadcc51f08a556de7658d472b6b04c473a415f82be06840e080eeab670c441af55b186221cf2ad6c5f90ac6059cad695afa9da17c2ad6c5f92ada17b425c81671fcd518e4819463174956ae0b185ecab4f3eccacb95a6ab53564c39e55a781fa0ceaad2c8ad0d8148e61f795969a43348468192391da53da62e68f6884df081c13755a3840e426aad0c0e90e79567e79d8eed05363caa566caa304ee2b32694c467090234a2973d2e70cc9567633287390c7618f419e959b81fa0082accc6390db642c43325597862a0c5c0105511883a5442ac9c31b2b2516fe54585bf14e956560508452ab13156cab64d21ab123482ac9c31d00415646176823eab1f17242e68b44ab1b3cdc7b7838d1d295446081958aa98b5314a888baeab174be419e83150041562612e82471a1d561e081833eab0b34bc79e82511e21560e2af831d0e7956062fe8f9b004203fc2bf52d780ea4b5aabfc73b06bd2c262e28b089687170c5a14d219dfa48e4690557d884e04241889084aaf704742d5526fa4de09b413482571a1955e607080e30e7955de3718768aaeb0c741af5573aac63bf412c8d20aae3072c0d1556f93f227f45b1869d16d555b62fc85ea95a30c341858ad0aad7039c2d347ad83d61eb2ab0c5272ac155a6517822d1801559e03781a2aacb158c2f6556384a609ac6875561880a16fc7bb40198dc6557c00c87410dc63eb2aafc74126a1006614486390dc61b6c36b851d0e8212dc00c82890dc6556c8b283a102c2029418182c1032a1da28b2c3b922c955763bb8f9caab701bc18282c0969f147c24a4b47969e2d1aaaccbc30b662f8aaabc6a9138d297e2e485cf14bd553626b8768969f171c2d98b4e968f2e642dd8b46aa9729d42d98a7aa71b4e34193516f8b4e45bc2d1554782d217c2a8fc20f04162722a84c3ef08a953fe31986be8d231a4460954b18d4e1aa435089fca953126c5ba549f91ae1d72a0bc54b0a922f2250bc549142d4d0e0898e589f470c2ca9b49e188162782552ca97041e2b3a54dd54b275d24a6830892894d70f3c0b0839e93c310245a0493b8a9629aa481c54b0a9a2e723fec3cd29420e722cbc5fd0afd026e2cb809b0ffa1d7c4818bfa90ff21fc7d1492193c20dd454d47fd8ef2165c3af809b0bb31dec60745978ebe1764490893b0b2e17f42ec87fd06121cec3af8aa50eee4d0c1bd858308064e941078a88a74b55341934aa5927617643fe8313297524ee3fe875f0bb20c4c5618a8b041e0c6457a893b061252a41de94a327f22a943b781610c324e4c0f08c0706da02949a4870b180117663bc85d90ebe4d2e3bd8c14a6870c6418994b0a57353fca0b45d98ef218cc3fe875f0b2e52a43bd83bd29464fe43b781550c061bb45fa92b90d7e21fc2ec52b989362e442fe8321063e1cec4a48021083215f2759c71d21112a961de94a327f254243b747fda5721ff43af8921a74a30123fec5970e864d0c490877725723acc5448aa512420dec49092b9293e2a9410787770c66165c2fe83250ebe0ef41ce82752a3e4d2c3fe82a305e654ee1c383dcaa3f151caaa8af29243165c3a19343124140ae1bb8a2e92432a9495c875f1516083c2cb902b17ce18cc5e9854d1d662bd43a8830b1241543e39e93bf8c824efaa73c8650add39fe1ba89de954b165c73f877725722a9456054d78832160a73fd2b90ebe39fc5615477885251be00f8220a5731de42cb874326864ae29a5c89710260cbc19380f10e5654ec2c152b99d664ae43af8e7f201605549a5877b02aa2f8c855887d28de21d4581546f8a9a18ccaa3534b953e21d455c52b98b2e1d0c95c93438aa60ef4a4b876ea57339fc3af859720562fcc3198bcb150617f495c820f077a3acc1ce8aef04ea51bc45892d50d814ae62cb875f157640ae0b487430aaa4a6273fc597154b040c19e950f077a07c41ce49218e5e2064193836b145d21a6223848c8faf102ca188e7e8b2f026c2cb87d710d2240e3bb8bf890d31de43ebc5970ebe026c5fd8bb710d22b1ca51815502d22faca7187d690d3026c3af8bfb0626528c1de815502d2246c5f5950f03e20cf407892b910ca40b43ebd343299d165e2cb892110d21f5c57294a327f205543018903154a4e94319877717ca1c945608af30a960c2c815512da14a14ba3ebc597124221a43af8c0515162f9ca4e94a327f21f5c0aa860315862a942eb820f15ea21f4185881329ad21a63bc8ae50b2e44b42a5875f1206528c9fc81550c06) (q (ReplayFast.packedGroup 6 0x3a3674687410e7e1d1407b89d0ae5b030c05e84949d1b1d0439f87431d1a5cb45db86af17695cb639f87430d525cae3528bc29d1b1d0439f8743142228543508a12806700cc746505181764142b94c6e32e4f18fc36b572585120a341105723a60658849f155318e9e54c2137d09f04dd5c860e293f8ac470ef4a9787712c461dbab8fc39b120a525a33bc30b0e9e08b41b5948d0cee5c7644f880eac47588ca56571b8c7e5c6637f86d6ae2f074430e518b8e86462ab8ac20b06d60c2c97657138be6469c2d55711ad521a2ab87c2eb0f895c361de83dcae171bfc341570985d60d443e257078dfe4f8ab82c6e7043a4de2b81c6e70cc95c0606281e2adff17ec212857cac1b583401056218a465882b7ec6ff0ed95bee30d87709b43072c6d056f98dfe1a12b7bc55b2b853c06116830f068d34967808d251a0d3c06780825104963b92780ced704ba3c0273bc1b3036e39da9c4c1b3035606dc718421181660b240f480270536097417c938904215ab6059826b0e3a5ab2b7ac62503b95bce01b80b30592023ab78c1ef23855bbe3a185f50ed15bb63b382c0aceb17f4b3a478f8a9618cc205865309361e3a95dc54d25752516371828907420e7439c80eb128a1b6ab75c6e50cd55ba606f80e30bd95b9e2fe8582adcb0ba4b1556e397be16cc5de4401895a1002b70c2eb047923ce28688f2a6d300a41f584c726d25b7e054804eaa5b54b43864f3d85d20a5a22bc51308ad3b86b708ee12dbe3cf41238f109dc33b8412f824d1df93b8677082531da55b86b70826904c6095c76856e1adbe092412d8f009a4349bc69056df9dca3b5c1278eeeadbb587c3b84dd78bf616121dfc3bf0edd37266e48d5e9b9735946e5817d1bad37266e8817d1b915b5e51896d7146a28fc3468a38adb328d44eb820f139128de1038209158d28c6b6c8a3714661a5451856db8eee278a51bc68f0d4228dab6cc69d0d521abc60456d7adae303c34c8c0aadaf1a4c3528c128d571aac6074d9784a2365ab2ec33707c933c6b2e8cf1026a04cc6964cf1acba33b40a58cf0acbb05240a381311cb133ae67581492cb933ae682813519d55b56aea8104ada7406c11f56d18046019ab67d5790209036606c815aad9b4a6c147519583920e648ca50458b721d2435983790eba4114a4656cb8a364c9ab64c1311b855b1e2e88170ad8b027c1834e1b835e386ab61d47d08514ef624293bcad830fb42828436ad7f03a409354938a22524a1c8c30f07215af6871891b24620e1ab5dc1cb02dd5ae60e78124ad6f0d741aa83e2a0a30b3c8289286ad6b2dd40898adaad67007421456b1803e00741919084ad5f04a40998d58ad5b0b2417f4eb18446087c37386628c43188475856ab92d2253c1168998ad5307dc172823cad4f037404c811ead4b1c4cb51c0951f9d578e07295e2ad4304940498054a66b14641fb8458915719c499a87e911561ad2b4fd1cd086e5a7600680111fd9457e232915ead370ffc2f885ed0cce5a661f894ecacbf1b7cb2f56978a1e1bf2b4ac03900760d2ab49c68f0cf15a4606e8122ad1f0bb4121568d839a0492b45c0f925995a262fa9028ad0f13f42984a6794d21de453356858c8211343435683923a16aa1ffc7370bda17c41ff94ecad031db4308967f8a3612dab3ec73b0b4959ee0819210acf329d42e18a8aacef17342e48a6eaceb3e6c2be56738abe169ab38c681092559be1bf9040acdb0dfc8bc44d989b24882b35c6112b1153462d688bf29a24042b34c041296e039401056678cea19c47a95027873e1cd47d686e10dd2409ab32d1b70a26168a87ac0bb21e91eae01b87aaacc7406c120533789fe163499b50f9819200fc0e890f8acc314141f68434a29712148a55137837644da746c3e908be15ac2074e8b9d1638642ca8e8cacbf18e436b53c58bea4f12b2ec1311c75593e96692ab24592526059804e926b1d7c49a964f0ef62522b2dc20b274959661059348acaf108c37392fca3c718fc8f1565582d20e7ab29c6d1097142ae0ab90aaaca31ae4386564f8ef224d2b26c55b0c2216aab25c12b19fb04a467e5649861a1e22915d22b0cf1591e1848788ac8b044c7225643808a010c02086870e720d9ab20d1e3051251c28f1c6e323c558fe21192fcac7b0ba494d910aac771a04ac85287859e4a1aaa3c5f92a8d12a62fb84a8a4031b94900524f815a493aab2c5f92ac9486e373921aa44717d491152cb81ba24c285ac061259513ce0d790b489e313cc3b384f0a5df0b343d7880b25dd58e61828303014958de8078106ac6b0ef41f08305294558ce3b682ef0ee158c6385876eac5f03e484e562d862e0ceab15c0cd212d58a682390212139589e3b782e90ffa0e840758170a067152c07a856f2066411ab12d61f0ede1dc41ef962387ba58861719278ac3f0f1c1e280a4ac3b145c3b6561ba76a37e4696812b1cb1586616282c306060a5a9dbc06f276d585e36b89010d1557aeaf58306a70347ec9c05615a43e460427756138236169cadc85a4ac23046c1b1560f8a0e174c9b6560dab263ff2b05c0bd00f5582631d841d0cc505660568158a35317e48d455c9ab9219aab03c73906c146a6ab685f12352072c05256058aaa15640bb5603837e05dab00c1a70346037c08455ff863a05daafec55d080157ee77a8d4704963c82151c2770545) (ReplayFast.packedGroup 6 0x5eb633a850d2116424421b80112665524e2699492af5302dc0d88ff6a477134c6ae513fa27e35543ef87e910661bdc35c86bb1ac2179c800513f8a3e074401f8c3905ce49341cc80c51216353c0d68d4b20aa469c2ef97912d992396040867104a61f7c3f4883311ca1ae435d8d612f5240025cfc7110ce2094c165803b03ca002c008800503d635541738291052e0a641cc82fb1a9a2024845908f2482013c6af8ccd173e359c28781b71fd92e7e02282e70a3e074487c924d1ac603142818b9f0356353a472c71104a60b2c8a785030a1e358c6b388e5000a07ac6aa82e721f244fc66648e58e2219c412982cb11ca08c27fbc7110ce2094c1658fed00be01740058d551a9a3fdc118839905ce0a643f4829310661ae437b4fed859600ec7f687af211207940f5888b0532355437b923b106e1ae41ca83a299ff19c40008cfeaf53094c0d4808b230a1494bd3925b1a9e06ac0d897a8af4f146402287110ce2094c165924d1aaa1f7c3f4907110661e4437b86b92846134c6ae91b121fe33328c2c7110ce2022c0d482cb1ac63f0c6af80450a320fdcbd397ab1ab646149268d550fbe1fa4431883321ea1bdc26086b909715eae0de81b52f53359c2f38d4caf4f0fdc28c87111f8212fc26086b90a62453cbd2c88b10c146166b18fc31abe0fdc02287110ce2022c0d482cb187246146a681b3036e352c6b385a10bc6177499a8125068256a411a863f0fd20ffc43184c121e94616338808b0bce359c0dd81b11a96353c07281e124fe35543ef87e910661bea000c00100164612bd1c06109fa1e9abd0c0e92b515e7e2d09262af3b06e46a585a12bc54a1e2438054a19f35a47e1c2cf0e2e02ec27f803d08ce5e74943826b04d2094c12f8ccd1ab2354c6a88fd120ee353c6ad81af2f3e49041f3800d07da1ec47e190cf1ac220cc31284c12342359c35c94ecaf3f5e74943825f1aa209ac66682691ab23f446a782531aa641dc6ad81af0e2e02ec16782fd053213fc01e88452116222c42091a100be1ae43be8d54af3b19bc167871709fe5e6e40288490df55e6642287972482001c027446b9aca11ac6b45797923a35340d581b51a9e0f5c6ad579585b6140c22884530b0e16843368d671aca06f437d927d111222f2bc9c70f0e22358c6ab82e1118d47fe8ff9072af2301bc0d3578faf1e34dc2348f76af1f11742318d42a98b5314ac7c5cf2b1d5a4e0839040acf3154c2d25677963e170c59755ab84d6097477a4e259c5a187c7184cf999f233ec75581371c5d33e667c8139029a389271cc6312d2536ce09c8143029236ca520ca41053e0a6c6ba4a419ade0a7471c4959acee59e24abca4112b203dc4ab4a4181e603d452052678bf256aa6ffd2671bfd382ebc78e0b098e358abc7c4c909863582ba8cc050b862f02ac2c5212b095cf63a087452d0f07bc1115585ac761a0400f8458a79b4f34605526f89fe18a423285329daf1de45134d938e821d0c6c94ed18986340c35d8d9790b6212c2504d9387e25cf2668c02519a1340e261968699ff0b6412c87a699a304246284abd8e7e1d0c3a28abd19a216b42da8ab499a32af439f874519a25d4255ec7410e7e2af4ba885b117f6082c5174abd8e821cfc3a185ad0b6a2af250dc5b11435315e65a8e8d18ad33462d88ac2849b09347778f11049634ba126ccd104b209346814cd19da60994687426384c63b5c1368cfe84c709841318d1893075dd439e4963930603dc4b14ccf9b2e364c6688253199d364e12c826b1b25365e6d18d9719a937d693795732b09378e0e585df02e5349612682591a1133766fa8cdd19ce09446f44d0d81d605ba66ecde304a63372680cd251a1a3b446804d0d9a4a097c132824d1a195e362398f7ea42f485c217578b89b61774b6552c18c6a4b02bc4c4850cc555563a59554af0f15242d8856e9b97152c07a856e9b07360c6e5578588b21232bc1c42322fd5e06386876caa4f126ca9385d49bc709641358de2aeff0a7c14e8ddcaefb1ba47d655a58e721a0a888c2a304ee56943fd4ed184b209ac1328ed0a0d314148344dc9ab4644441514d819b0237221a4c10f06915dee37382c0a1e335443288d5c9a03340467f4d0b9a161aec68d48cd919a43c48f9570b8c7e5c2abbcc55b0be547c637291f0aeef487c8c084f4aeeb007c00e8322aee71b9433157118c6e5c429cfc5fb084a4e7c90056bb803a15848e296bb0bd55dc68b08b56aedf5dbc142937eaedf00840b694b68e2b1c54160526d851249b4bb6c2c32ed7030403c57698c7a086490057678e824d82bb2c39b0e795d8e308876caec35c947f4575f8ef25d763bb8af2aea71d043a29752aeaf30d4bab8cc0aeb311a423a975895331de454c575b87860f72bacd743196d5d5e2348cb6aeab02d40598ca0a88b43743424abd976e082c50a4a43939e2af41048a42a8835104a228a84aea70ad4113574f8e560c9a408c811103922963c688a49d1b3a3409f8c6d1fa25d3aba8c7410e861d145d38a0f04162ab2ba7ce8d2e9b050c61a574b82d250daaa8d6392aa15d261449230ae8f18c4ba2d0610ca55d0eb998caeae83079cb9fc2cb04615cf626f842cae77139c03c5739890a32ba8e0c0af2cc213148e057378e821cfc3a28ac701f22692b9ac99d01f22ebab99c7410e864352b98c5cd17515cbe4c380f712cd))) (q (ReplayFast.packedGroup 6 0x8f404280871ad60b546aa939b05b60edc6ad4115919a0452043c085058e034c00d80870a2e1484291851d1ac6357c6b38d610f0609141a097b90fb2352c2ca9137119b3facb3047d9803602141638783048a30e407280e906ba356cb1e98348f830c74072835d073d1e0e3848086874b46d46a54087810a0b1c00a801b2f4e029404382971aaa0b241698d571ab65f54666823f0fb23544bf6904c810f0b1c00a8085003a006c61c94b3010e08fc168c67d0e79021e00e801529660e2404282c701a6006c074856301da352c25f8d4d1ac2021c33686811abe0e7c4669800810f09141e5910b074902166a982d71ab60b2c6ab97a7058e0214bea8ccd002a4074bf18d4e810b354c16c8d6b0a3a35842908d5f07da148c6b3801521ce358c1688d550596355c16b8d5b011a02240438085058e034c00d870505220a5c1558389073235446a681e70ba647cc3e087c70f0622340138609199a1894bd850e785b235acbd3851721cd5fce367873caf6f2224306528f8a3a1b34947524b9aca05340a48d5907ae353a864d7a70241365e28185251ac2382cc1786bb07d6365a419c1b121910d0e33882d904b208c43f488333021005e00d97a72fde140cc0d86430cda1bb400f8c39007260e400b8d5305be07dc3e28d551ad2017c16a870f0f5e224444588590dee1ae435d8d610a32492c25c855b09825edc2984017b072005cbd3834300be01846aa8d6105ba1464bea97f701490d0e16c80390a06606c0f28841212208dc1a183452fe560e600b81bb035a06e46b38d4f1ab6147c80e5475863651d4a3d57cb807200ecbe58d4ab06f0b8c0528523260560d61698d54b06709444a455a1863a5682c18d7bb1ad160bec0d85251ac2382c27e852eb05b1484bd382e32fa9425e1719096ab8b0b54ae2508980be0a6c844582b81920152c14d7a7058e0b3cbea8d56b04f1dac6ad581b816a02e4c0d582584b235a28aec45d22b9608e12c82d919fd608694d8296b03f18fc3688684a2cf0a5c25f838922cd607605b80b33037353c7e88ccca2470b3c89157a7af4e02646665819890635a2c0bc1311a9560560e58770b0270f6c6a757a7afc6353c0e09262a67b165421d514f85560c1a891c71105fd239602280a5249a0b1c17582e11aaa354c6ab805f03d6448c11880b3267a1fa447288330902453c6b186bb2f4e3582c08c2d909f61beac07c0b50f5560367e78cccaff307dc6aa8587003e005c16a8d6b2ff23f746b385951abe1a04c05c52108b15fe616497f91aad6026c048d5b301635548818ccd2fda5aa2c04c2cd05b66022c05c2c905aa60266ab8d6b019e145c86e423388de09643398232b00f146c6b357db9fa25f6ab57cfd12d5e353a881c0cf1f9d43b6bdf826504da35446ac83552099214e06591028deb13fc01384812f7e1e64431879711521e44424883d016a43b46b5870f0cde490429886b521a60fa42678853115a1bd437d82d523a543b627f802709025efc3cc8863016a148c6b3871921d96016021835b0e7a42140748f9b0ac9600e27e83eb09415fee17685210e195e561f68436a59312246b148ab9aa243c445551238ce619c46af91231ad54a5e3888d688f6f0b946aa805f05be355c1768d6b00720b1c05d85030e2e4b22007cd6b0e2e140c05d866d058e028c2c384472f2a352c01c81b90012354c1728d55252e222c37d4009837200e41a2800910821ed4848800f046d0026004800b0f6d5e562269794a7df1c5c9f75325835a06bc92ccd4b21270d746ad47d98d02357c6b480a7012e024c04a87d9199a032406297d51ac6353c6ab871d05920a6c12f82fb101a218c9378d648fb307a410186811abe35a433680a7012e009c2378265009e373c3c887930f2e358484992590fb2202c6ab82c90536490c10982fb0d7243c438e83f11ac6134c25c5259819e358c92c84ff0a06357c3408d6aa4b3032c6a780cf1ac6029c04980270cda017c61c93251abe49642c397fb05a60b546ad8d6b0cfa5ffc6a5859530031dac6b357ff86ba049cbfec0e72b415fee01b81311122352c0d581af1a9a356c1ae923ea64b032c6a780cf1ac6009c6b484812f7e19b43c8879920e2218cbfd8d530d0235ac6b4870f264a3592bfdc1e905a2092c1185063a0c6013abfcc0c72fef333406597f58262353abf9cd5907aa356abf8c1312fdf047c6a557c58b0e1654be251ab837606dc0d88d4b1a9a46ac6a757ed86ba0d446a581371ab15fae2378d68afd316846b350c98a024322bf3cd6324b603246a797e5999a5f8e0a48d64afc30f546ac57df8cfe1cf2beec0c52fb7353c09a8d64afb31ae414b57d78ce235a2beac03f018e029211ad0630469439e16582d11aae439c6aa4fb787ee3edabe9c26d1ad15f468428020af9f05346b257cd8176117442e8d030e3a35a2be5c35d1aa55f260e78120af8f19cc6b457c5824e352a028c1ef1aa25f0402857c39aaa35446ab82bd05365f0abe0c1f70406031406480c71aae0af4be057c384be2702be0c1f71aaa0a6c6b28d631a9e18a46b4825f137d0ece1d98d5aaf7f02d402757bd87b63562bddc0bb0e3a14cabdcc4651ac95ede22d84671fc6357abdac3ed07d6357c9438d5ca723017c9c850d181924344bd9c45b00a9434686880b72f633f446a750d19ad21c4416c97af2f5a4342bd7c2531ad1) (q (ReplayFast.packedGroup 6 0x76c6b58509046e0054bd38087014a029c0418d5b06a2354c01d80e51a9a03a40738085003a30e4252845908a219b422d873d0c7e35a4bc990b50df606ac45d8d4f2122214c1188b9f1aad12960ed8d6b0a120054bd38087014a029c1a88d53007603946a6805d01ce02142c390091ace06dc2e997b7011d128e235969e83b708dc00a97a7010e029405380831ab60d446a9803b01ca353402e80e901ce0214069801d003630e43b5873d1ace06dc0ed8d610a0e174c04787b10f86222442891f30c1a0e242c384a3052e35549c8866d0e19128e35c863f094a602c1f68d5e846f021c1a88d53119a35a20edc6cd1179021e0418d5b06a2354c04397af1aae401c66682552fc1021e1a88d53046e021c6aa80831ab603946a680e90946357c28f85190a42359c2f98d611ad606dc2e986bb03b6288a251c54f1ac60d446a98237010e355427d803b01ca353402e8085094635ac291851d1ace35840db85d3011e222486f44a383d613ec0728d4d010a4ccc33a87e92722211c0db84a31ace0fb428d8d608a9f08dc0438d5509f6025c0418d5b06a2354c0728d4d010a144c88d85151abe35ac6b38675036e4e4211bc09706a2354c07280e9303608dc6b185150a2217cc2a78d4d3036358c2888d610a2a359c2e985131ad61a246a9981b1ac6144c6af86751441153ec12980c810f13ec0418d5b06a2354c0728d4d010a021c0db81ab1ace353c291851f0a2a3f446b58d5f1ac6333433a97b90efe09546ac83532f2d021e27d83511aa600ec0728d4d00ba021461c808f0f5e21043d887c31116422c42880871ad6153c28c85111abe358c33a84a307d2357437b86b9234235a237bc0d3003a006c14b8291071205742e884bd0dd24eb2251c4fb012e10dc46184a28a9f03946a6805d010a13ec1a88d530076023c3e187b110a2021c6b588412116025c0418d5b01a6006c6b081db052e0e248f98d670a3e14546af8d630cea0fb4869843709475ecc66641db9ac235ac27d805d010a00ec3d888511082422c3d7888b0d7224340ed85d31ace147c28a8d5f1ac619d41f686f7086e14a425041db89f6007425284a307da0fac2608d5f1aba10a4243924b1999021e27d80d300361484291851d1abe359c6b085d323e60fb4043408386a2354c01d80e51a9a0174073808501a6006c1d381b5010608dc2a787c30f0613ec29085230a3a1ec46af8d671ac221442e991f307da0e340ed84a48f07153c3e18083046e03946a683a706a2354c07480e7003630e43c1866d2322357c6b488cd11a21eb46aa48d1836a0214069801d03d60e349c887df02ba14143f085d11ac241fc25f86b904fd2336bd3825304b2355cbea8ccc8f5b1bfc3694783803a020c11b80e51a9a02140da83511aa6039c07487830a9e42ec1d3801b0f5a1b4c8618d548f5b00ec61c86b90e7a1b3c3d648bd897e12e42fb85ec8f5b1eb46aa478398721e0c6b3850b0a0e357c6b08831b0164a3c39e478398721fdc6af87830a0a35823fbc5a13015153e041823701ca35340da83511aa600ec02e80e901ce021400a97a71872023c27d80a50a9e359c3fb84ff09fa357c6b085a123224cd23fbc08301ca35340da805d010a0d446a9803b046e023c00a97a709f65f9c05247838e1a1b3439e454f8a025f9a11bc0152f4e029cc0d80a50a2e358a041c0e51a9a06d41d383511aa6039c04280d3002a006cbd38d6b046e029cc0d80a51ac6144c28a85111abe359c6b086750ba6020c45e884f2d2e23440edc6b90da63552041d81b1ac614546b385111ac2174c04187c31112056c304817903b63fbc6a742379ad603946a681b506a2354c01d805d010a1e0c3ec808f1082222484582370b0e153c6af846b2345153e2c380e51a9a06d400e80152f4e16846b38d65119e49f42e885d31ac635848c094131f8108de0728d4d00ba02140da83511aa600ec3ec87af1116417c11b8d672fae0e9c1a88d5301ce0394042801b2f4e5a5c35c86d31aaa4c6c1a08124846f1f6400e91771abe5ae41a88d530cea00ec0728d4d00ba02140da87af20be0e9c07480e7003630e41a0931b046e153c39e8d5503ce5ebc8858d511aae18e4b9292728fb3039c072850f0a1a14246b38d5f1ac2402499a47839ad603946a681b5074e0d446a9803b00ba03a4073808501a6007400d8c390e7a18fc3698d5503d60e343c1827f0d7635843e0808f0f8605742e88fe10ee91f0607380e5003a0054bd384fb0a1e140c28684b91ace358c6af94132012450a3c1c05d010a034c3fb907f0f861ea40ae850d0a1217446af90011ac11b4e1cf829686a303946a6805d01d2039c0428c390f060d041ae83550e7a356c6ac81b506a2357c01e86d305a218fc6b587c1273614346aa838d0fb21ebc418911e8fb34e6c6aa80152f4e029cc0d80a51f9e358c2888ccd1ac25f4c35d89ea86a3039c0748c390e7a006c33f823e810f12941c497d8810b0d446b580870dfe021416386d3803608fa1a8c087010a0b1c00d86ed05b60b546ad8d5506a208f411f91af0dc60edc1474351810e0b546aa86d30dda0d4404282c700361a0c11f43518fb223341a88d5a919b0c740438085003a30e416d82d31ad6355434086cf1ffa602a1a8c7d9010a0d741a88d4b119a5abc66648cd8fb25fb404247d9810a0b1c3c1c01b0479021e04282c70036) (ReplayFast.packedGroup 6 0x3f446a782eb21f208f46b193252f96140c28444899ad21c44c148fd11a9e00fcbd3850f036212246ad82eb014a08f406497cb1ac6142647e90508913143cbcd88d8875b35a4c148fd11a9e0eb46b381b10fc2356c2448d57303a1c4428488d889130eb46b38fd11a9e06c42879829007e5e9c06390e31aaa4e44c0d8d630912150a3f0c50f1ad23f446a797a72f52355c17097d4875b35a4c148fd11a9e5e9c1d6808b035e06ac6ad8d4d2f2644fa1d6cd6930520eb46ab981d0e22222c284c03b007e005440488052122472c1188d6103ca0fdc01043adb05200fcbd380c721c65f546aa82e10fbe356c3f290bb11120eb41a283b51a950eb63ef87e521761f8442580c7002a5e9c3f183ad1a9a0e240bb85d10bce358428497b511a5222ec0e82fe8f5f0b2c27f84670ce65eec42e908b2122454a2c9c015219109fe6a797a7036206ac6b3827f1a99163e7e88d4f0c5235921c5c4ff08ba44a20fbcd6b0a3a35842918d672f720fb403081e5007a606c27d80152f4e08a40f781f71aa23554164829b111642243d78841178a1c743fc908b248610d421b86bd2f8a164c2c7859521de352c1c5909291171f9c8d548319aae1c74c0e85210a3235ac6b0823f03de07dc6a88d5504be495a3f3c1bb037a49623dfc7c11ace1404c0d929d1aa2009c3df85211ad635a424082650e1e013c3cc88630a66187c6b247bf8f7e5e9c98647c1af4e147c3e0851f1aae1f9cbcf84588fcf359423f981b003e0f9c1f783f71aba358427e92a12b2235546b587171da11f66bd387c1a1ba1efe00a97a70196353cbf88147828e35641aa98168f5b009c0538149009e353c12e80cb1aad1e9e16580152f4e423c848800524c60d0408f47838c7219a2252cccd303a355c00a97a705c60b7c16e8d6b1aa6355433882590fbe1fa442384a51abe11bc8d185870242498a252cccd303a355c16f8d5304b20b8c6b5867105ba35543ef87e5111242ec1708d5b0dfa0ed600a97a70242047c2c385a10682359c1da88cf0fc60e242e884a48dfb02c46a7981d1aae352c09b97bc8c1b5e9c053981b1ac660746ab90971ad6231c0528d5f0a2210f41f68d608a9f1b8c16244a582ee353221ec46f24810ec6bd380430f2e202c05290dd05da355c6b5981d04d6448a1c6c1b125150d46067909684ff146c2f3861c82bb1b4479e408faf8e4734b4e843c810f0f646a740858a26358a002c251306600141174083810e35aa00ac0150103352cbed92631999005604280d3003a30e407280e701d2353402e8083002a02046b582e305de0ba41768d571ab635546a9981d071a00ec1a8808f1abe1fdc6b388311ac247cc283906c811f020c0408d6b05da354c04782e91aaa07ac042809505c6355c0ae97c704610576128980c811f020c0408d6b05da354c01d80e51a9a0bbc6ad82e91aaa0e340f582e31aae607400a80a300ba0214069801d0fc2424483f87bf108209fc0ae85050d72023a1a8c083010235ac1768d5305d235540f582e31aae60741778d5b014603946a680e901ce021461c866d2322357c6b4825311a21f9c1184081810602046ab82dd05be35546a983510fc20ec433687df200e609466643b186a21f8404180811aae0b7c6a9803b01ca353416e8d5503d6005402e80850fb21ea41d88d5f2666401c0258ccc8763020c0408d5701ca0b8407386ed0146007422c90090ee90d460728d4d010602046ab82e11ab60b746aa838d05be354c0f5801501460214069801d20fe1efc13f815d0d721aec047c5d1097e3582040c083014603a4073801d003630e40408d53011e357cbef845902360902047c0e51a9a020c0408d5305d6356c1728d55071a0054c0e805d010a0d4466680370a1a0ec404744a384d635a21a8d6a301050206bd7981d002a020c0728d4d00ba02140408d670a1e128c66697d71fa2353c01d981d0f5e202c9c88d5505ce0d446ad44a3802a08dc6b484831ac908dec118d6881036074042801d00360204281850d0a121f646b18d5f1ac219b42d0914322963edc22d8d5d199a35a438891b111561e5c40588a905f61ad414c90d6810300ecc0e801501ca353402e80850f5e202c0408d5b046e33347e88d4f06a34a5c46c4237802a00ec0728d4d00ba021442080830146007411b8d5f2fd65eb211bc5a108b21144336845b0f4d0206c0e8ff71ad1005604180a3012a03946a68085002a020404581b7035606d46b38d4f1ab63f747e8901d05d635ac6668d571aa609440ed8d5f2fd623ca0edd7a7010f23946b4408381ca353400e80152f4e0d446a98087014a029c11b81db1ad612946b084a31abe18346a780cd10a6355c04181b71ace1684228845b230a35a2041c0152f4e021c052860d1a9e496c0ed8d6b10a6355c38b8503046e029c0418d5b06a2354c0728d4d00ba153c7f6460d894a35840ed8d6b06a218343ec87c10def18fcb7c460d81ca35340d5854f094a35840ed8d6b046e0054bd38087014a029c1a88d530076017404280d3003a006c04787af0f86222c9c886fd1aaa1ae48b3454f83b635ac1a897d71aa5128e0ed8d6b046e0054bd38087014a029c1a88d5301ca353404286750a1a128a252c1db1ad608dc00a97a7010e029405383511aa603946a680850a1212946af86750947153c6a781ab0945153e0538fd124b65ee44798ccc894b))))) (q (q (q (ReplayFast.packedGroup 6 0x1046a5808711de3562043c01707aa014466680411a960054bd39643026e5fc4c098d58802f0144666801704b209941368d531aa2356482681473025005e0438d6b00a23334bd383ad002e354c34482fb21c602946aa82e10fbe356c3f290bb11120d0a00bc3ad010e35ac0288ccd002a5e9c86e84fb002e357cad2844b1ac6144428a98091ac2359c1d9904d1aa20ff408f86fc8767014466683ed087a210c85d806108de0d043f387850dfa0d741d9444b80a2333423780151872606c1fe8d5103de5f446ae838b0052211c3cc97be802f0b7c00a97a7118e112c6b18fe70472005a1d6c051199a5e9c1d68d530fb20b7c94e8d51094a0ff46af88c70f7e358a252c051199a005405886fd1a9e441421bd7cf1ab10ff60288ccd004e373c6b08511076b1bd46b143ad810e35ac0288ccd2f4e0b6417d90e3014a355425282e10fbe356c3f290bb11120eb46af850d07490eb60288ccd06870ed493142fb85b2014466697a7014613ec17d83a51abe231c28f85191ac6359c6b0870f09025e8c1a181b7037a07ac6a68d5b1aaa0e6493981e71aa10e96237877e85f7014466680152f4e1bf4306884520be454408f4087af4e0b8c04380a484670144666825904ca354c94e8d50810f5e9c1a88d6300a2333428e8d610a42357c86988470f32211482f908b00c2148c6b384fb0902606c0438d530466013c87697d31a96356416ac3db2fe908ce0288ccd002a30e40018029004e35746a8904d03de5f441a0835b0749021e0288ccd002a5e9c94182331ab60d04bf8808680a33f3c17d866d05aa357c0288d6b1ad200fc00a8c39012a031c0648d571ac613fc23383ad1aa6163c12f82691aa2356438981ef069a008416897d107ce0ff46ae84371ac2422cbe6458f85f601446b583ad1aa619f46b480c71aae03246b1871d05aa357c23384ff0cda3f446a797a718721adc6a5858f2f762174430908b101610ec46c85872ffe356a35bc3ad1aa635a40638d570192358c38e82d51abe119c27f80a705f619b401e8fd11a9e00fc00a81ad0d6e5eec42e886110b2422c4058437071610ec46c800d07da35746ad88911ac25fe4ae946b785f601446b580c91ac6031c6ab80a70cda0b546af8d691fa2353c3128d670d6e0b34c1346b7835a119c27f803d0d6e20f4448800d086d1ade38e8467114e1de435b43ad85aa357c1d68d6885f70b546af8d6905f6354c7e783ad812a025c06380c9119a355c6b1858f0f5d0bee0288d6b1fa2353c176968f25424a549928d551aa23f3c02f82d51abe00f46b480a7018e03246ab8d6305920a6c12f84ff1d650b560288d6b05aa0bec3f08d51075a354cbe09590875b35a40288d6b305a355c16a80c91ac61c741d647e185f635a40288d6b305a355c16a80c91ac61c7404a92951aa60eb61658253075a2184405888a875b0bec6b480511ad660b46ab82d50192358c38e981d0a423f446a783ad08a6602c22d97dd11c21426bf48d4a85f735a40288d6b305a355c16a80c91ac61c74c0e803f002a19b43408d530596094c17d8809101a4244431823103ca122601083ad87de0fdc6ae8d6108e6340a17dc0511ad660b46ab8d690d02354c12982cb05aa03246b1871d11150b560288d6b305a355c2908d691fa2353c01f97a7014a0b1c17682e905de354c6aa8d5b04a607ac16a866d0462424440488d90e3a4b2402a42d59fa2353c0288d6b05de356c0d782e91aaa017cc168d571ad20bb46a9825300760b1cc0e87e31ac61c7446c8809100a424444890e909fa14041a28d611ace352c1fb87f680a335a401f801500a219b4338866f1aa6357c9508d550fc6358cc0d85030e1e0b546a881ef252a008404a83e707de0fdc02a8d5d1ac2116c76842d59ad201443388d530cda0b5404a97c1047d0b566b480510cda19bc6af87e31ac61c3c281981b0ce2354c9508d5505aa3f446a797a700aa116c2438d5d1aca18a42998d9710c2146440590dd1aae097c13fc29b05f5014613f8d6300a2357c1d68d5321a2401c6ab43fb85ba453a1d6c3fb125e01446af850d1ad209fc6b180531aba11841f48437108e032401e8fd11a9e4a846aa82d509124c943d8981d1aae0b7c94e823f075a486c1834489a54235546b493df27b6355c15e8d5104be0a6c4e143fb80a21bb401f80150d120fec0f780210c821a0a1fdc6ed00a21a246af850d1ad209fc6b180531aba11841f48437211600f47e88d4f1aa253741d691032d52355cc0e871104be23f499282cf10810eb66b4827f1ac6014c8788d5100a2357c2868d5d08c20fa421b883f20fe0324bd38d552f8607a486e82df0a22358418382992b8909fe6b283ad125e01446af8d6908ce1c3cc0d850d007a3f446a7926f10ba218c845843708760fb42c385891ac2359c13f851b30521ec21d6c0511abe35a47e18d57018e119c387981b0a1a1bb47e88d4f2f4e1a2486e8d6524de2174845843708760fb42c498071ac101460288097075a01446b485131ac61c3c7e88d4f0a3e359c3128bfe875b111402a40519ad200fc00a8c3900a2401c6ab825304be09a46a98d511ab207bc01083ef07f20fec75883310e790146bd383ad1aa601446ab80c721b901461d68d5300a23f446a784891ace14246ad81af0fc6358c28187e08fc7032487f47e19ad21c446b188fd11f64142284cd690e22) (ReplayFast.packedGroup 6 0x161c00080a70122005461c8341000a359c2ce8d6508da1eb40278d51005209147f297d11ab900161658051199a0944000850b001206c46a7925b2f72051c0028007230e1fa2004c001014e023a001c051199a0054bd3811f06aa10da000c0152f4e022c6af80010006147c6b381bb1a960484000808b1abe000c28f8d670376003c6a54003800200246b1808b1abe01140018d53002e014466697a70016352c0dc81bb1ab6359c9268fdd1aaa35ac38b811111cd002e2c9800b1ab600040fb808b1abe01140288ccd002e000c6a982512f4e003c6a581bb1ace3f74041400f8012358c0fb808b1abe000c6a9801700a233342d08d651ace11fc30f87a710ba60c2005c0010116357c0dc81bd0a1100060048d6303ee022c6af8045002e000c6a982cb00a23334128981d002a5e9c1728d5500023574014847503b61eac3c88061001641c46b0822f0a320d04926823280030b946aa80091ac607dc0458d5f008a005c0018d53059601446668251303a00dcbd383ef046e21040308d610a3249340528d5b05d235ac178866d001e000422d8fe285e3000c6a997d7125d08de1728d550012358c0458d5f008a005cbd3823705e2114c92680a508a2356c174800e85e301446668037002e60740018d530596022c6af85191ac2094428f8d67251620140048d630a4244ac6b542e58012358c0fb808b1abe005c0018d53059601446668251303a00dc02f9391108219b484781db1aba0fbc11b932920a235aa11bc051199a005c0018d5308b61e9a0edc02908ea5efa004c1f70116357c02280170006354c1658051199a0944c0e80372f4e144c0048d69014a0ba46aa805f03b621049c8908f0cda46c47de8d5c83b700240458d5f008a144cbd380a505de356c0de81b51ace5e746a640099ad2076c0048d611ad6022c6af851303ee005c0018d53059601446668251303a00dcbd388e5046e472c4029122846f356c0de81af1ace44746a741db9ad6005c0018d5300a23334128981d08b61e9c6b48809224500266b581f70116357c00b80031aa60b2c0288ccd04a260740ed8d5b00124cd490f845b1ad2498c67f85a1037a359a004c0032f4e022c6af80452102005c1798d6b03b60bc46ad81f71aa60144666981d0cda002422d82372f56607c80040098006022c6af80171ad6076c6ad81f71aa60b2c0288ccd04a260747f185870012352c2d08d651ace06f46b4848319fd09160288ccd002a5e9c0a6811f069e35620edc08b1abe144c0fb8051199a005c0018d5304a2076a0fbc051199a498c0458d5f008a014466680170006354c12880152f4e30e408f81210682167c2d08d670a02143c2838d631ad635846b483f721020ba46aa90e920e21e448d88d5d2b264f047de408b802a5e9c122808b03ed04461a080152f4e0444bf7424580a2333400b981d0006354c16582512f8e0e946b441f78102456c0408041048a14142858d6103ee359a122c0170006354c1658051199a0944c0e808e83ef07dc6b1851500a23334bd39081048a116c231923b0a79091600b80031aa60b2c0288ccd04a260744798d6b1ad20ba43398d550fbe1fa483888470f2210e4003983283ef005c0018d53059601446668251303a11a427f97c70efd049e2ef81708007049c00182ed1ad6005c0fb8d630e2e01446668d6904d612044fe412780060bb46b5801703ee358c38b850305ca355402f82eb1ab60b1c021981d00a2333400a97a708b609146a881ef219e357c6b482fb1ace1f0433684470476049c6a581b90f6d0bee0288ccd006e00540de889110b212220fbc003002e014466681f709460bb46b59297058e0bb46b582e51aaa0becc0e82ff218a212437c42ff858e0bb46b58051199a60742868d5f090a35a46ae879523610bee0288ccd303a116c35c86bb1ac2524c6ae8029009e1e5c405929705fd0916013825d0536431c02741f780060b946aa82ed1ad6005cc0e8051199a35a4135871103ee3544841827f0d721aec4048d61211e524c8d88d5c83ef005c00182ed1ad635a40288ccd04d6010cc0e801503de0914ae98d5d236207dc3cb424583de005c0288ccd04d6000c1728d5505da35ac0518043002a358435d83b12362357401083ef07ea357c36e846f13f5000e00b8051199a000c6af84a30489000e0018d6300865e9c87e424580a23334bf580031ac6010c6b48017303a014466697a7014a145c6b5979903ef202c89140038086005cc0e82f300a2333401b97a71ad209ac38e8481014a13ec17d88311abe3f0c6b581f70a4614741228d671ac20d043f380610006352c1aa835d1ab24bbc6ad40038b2a0454b308003108e1e640a342fb80a233346b48481002e1c7413582fb1abe11144fe42fb8cda014466680170e3a09acc0e8fc31ad614743808d6121a6211440596ad0602355414c877c84ff0b2413f40179aae005c6b442339ab60d14bf74213ad524134161414788d25efa043c47f0c3e45c4bdf40858496079c01397bf04261f743cb401780a23334bd380170cda08cc0438d5300861f6494e8d51010a357c3378d6b06a20ed2042c2df00a233343df8084810f005cbd386710ce635ac6af82e32241005e0288ccd002e010c6a9825911f2005c022804300824f64043814706c50b560139062828f01046a5805105aa3332043c017008601446668d5304b2)) (q (ReplayFast.packedGroup 6 0x3a843888ec89d4f1c743878ea68b270c342c950bb8e720c74a7a50b5980e170c5e14aa1963a25cc07c8aa0a12f156c30890292127469c2d242d385ae0b4c77c5089a5560cb2841c55b0c2240a43b8873d03923432840c55b0c225d8cb448f71234e16ac98086ff284541b639a873b304141a630c925ca0c71de43bb8bd0a0bf22942f850558ef62e42828c6050a560eb25a2c63f1689354e47d8d528df30c7437c480d81ba203280ec50b2679402625696ba9c731d1c71c500580be5bca7fbc50321e93fb600d95ac82b306d40ac4da384a2368a7f5c50526d93f9e26198029ac312046b047b78e621eda5c9c0cf17253f7627f915c9f871ba49b24fb985624f1a7dbc6812ff53eb62fd94d69eff008cb6f44d98a2213627b8c5f523d53ca60cb87c68fb3062c3ec4f018dbe45a276cc1c720a93b46061973a9d67403cabe4e4784a240121e6c3cd2c4d38de01f903c9baf156c8d444f3816e13ca6dcc3c52941368e17992889b3702cc8df4d97825e57326c8c7452b6135ce13495629ad70dbca604d69863651ea6b3c5e9284135961f783f90b05020e15a80829ac70a74b684041808207c406e802105ce20dc0e691dd072a0ec40904b4d851e1e845a680a30d0a114a6b0c02704ca5efa6afc1cb01be064c0934d5d8bce3f826adc2e90da2477269dc6091a67220c3e843b387665e3c236846508be34d21d9c3b31a6611e42388d3a9a673dc423f8d3287670ecc7b947b78e721eda6acc0ff277d355e17582429aab18c4126868d2816194a6a9d77d0135354639d93f90bca402a565c1131cdd2afe55f877b1595353e3b894470b460f14a914d4d83c20f926a5c74f1e0134f60f88f3c9a4b17f48bf4d1b8ffe0aa2681c497226a125267fc239040133e618488ca99e35afc8ac857e99df1ba48c54ced8c6e4802671c4470aa6168a666c6e90ed130e631895309813102c2a480f525e10ece1d98f7e978b155489c4977929a1a644bb4b9f81f2060a5c9c5170a852d6e1af811e969b0a54147863f0146114a309c61324cd2d1637f91af0dba1b8c4804b438c7e190c14b4ab381ce0c8a558cb43169a2d142dd8b92948317ec2be48bd917a29046b94a238b4e03748b74a21845a2816089834a8f83044c3e04a018d3254ca4fbc3bd270927c6186832c922b082ca26891493d70d841b1896585d65b4a4b1ce991c8204c4687487f893621fc35f450f8786143a497c8c70ee123f6188950a91f71b847d647838dbe1e0a344c76f0dae0e9c34448f9861e232a477c6110ab647e2473c20f112a410cba78654849b16b4a134249849a0922472c40b11a5236680f810491a70c349c648d18e121db2467c4212dd523363479214918f0f7c1ee96210edd01160229238914b05bc0ba81cb0bd5211e42388a5140922f60318a411c6e0a8472348bba3121142455c01b020d229e00d801f299647c421548a59402211c20289f6911703f49df4849866e0422423c9f1140121164b180f501e62ac2421c0bf00f920c67e08fb9091d2036b4890b72df6047a402c50724a11fa68dc96608fcf018483447e581c650423f1cf01114a54c23f0d1ed043a0b923eec0df02e11f6606f81bf02e11f1e05f80788f8303cc1b6814f2a6a4b323dfc06504ee08b46c847b7a31211523d7c20b0d5251b217fc76705fe1eb6909833c8d23158c2b08fb284c71d14acb873c849b093412b8262802300449c586910d4e1a6c6044691a7161a446074249849a098c12a82491a0d1e9e37093708d23192c9c586908f43007c147829505d24ee2117c647045d1e5600d82208f0b47b4333477f8efe3c8c77b824b1a911dfe6928d1b04ca3b6237ec40b2cb51be6a1b9231076e039495083668deb565c19e46b7a586199a329c40b0ca51a2613a838e8c1b0d3411c8ffd2fa1164e10592ec8b1f111c9a0453d8dd20b12287c31106fe0f741ef929f06bd14263be83668957186cabd44a5894a03d407b8964894b26140798ab289472a5c545852b14d110e69d984390b9217345c9448980860bb4a1c446b8b925cc2231c51b24ed005e00b8da31b1e0a6c6cd444b936203cc5674439a7662f4c9d985c3173904b60968dbd1cae0504677412d825a338c09b8df6825b04b40958d2a886f0c64aff43fdac3602441fe8db9028633b21fec139025e33821dac73b06c10ecebc784751a790ec632294fc875b126c8f092ba874b33c467c435d8aa65bfa1a1c0f9269a15d217fc41d0af6562a17dc31701fa482a178c41f1bad0b963738668848b16c4a13423781fa5332119c6e305121b6a117c4b122d907de0618076828b1ba496b41118dde18d48884091a76a04ec0a68144811f14040de889081170bbc93d4083818201ec7d690a2810300fcac040518a0202bc26285d302b61f1c3e188510f42127c0038068802f005c794829f1dc9005e150829d1dbd005605c917480232d6c8ce926b16d5003e25586e1235d002e189833c801307bcbe8400180020202002c6250c15000e0f7835b2fa1000600080030196353c02897e4800735940288ccd3032164c0028d5f0b42359c6b28051199a355c0018d530f4e21740048d630a02187cc1840099aca01446668001019a05246a740059aae000c6a982cb00a2333412885930b0e00143c8883d20e211acbe38231002210e2002c0152f4e047c0288ccd1aae000c6a982510b26) (q (ReplayFast.packedGroup 6 0xfc0f796a51b7a3f3c04a92952e7a0e9c1b08009036655e431b96f0836700fc0f7973d090e3f3c04a8097252a5a946de83a7210a06cc6b3800901a6029c83390071fa2116c05b8dd509e61cdc07686830dfe442a08ac58d026a0452279c03906825cf4ad482d1298e2d0c88083890532361c6cf805b1b5a04a427981351be536b60dc80391b5a16340978115822a374a6d6c05b1d9a3a8c76082db098a45c26cfc001025204bc6c44d87807237446c38d9f1b5a01842794dd1837200e46ec8e9f1ba23ae4166802b218d376602d803909e604a46f84d67a67e1df43698d6730425dbc25f4dd59f9e025494a80b7200e3f44243850309fe37547038ebf025238226eac4fd09fe380c7be813f1d7106ceb528fcf074e025494a973d007e07bc6de8009090e401c833810f1af619f4abc81b30cc20b440768563084215647e89067033e370e30087689b7b0c7418892f3044535eeb9e81ef2b4a2d943418361001244041118737066e5bb42bf82c10dd2441a420c5b10b8228623dac71d1c321c747298db71c4635d4727860d82f601421abc1ef0676088a05bc0531fa202dc11d835702521ed21dac5a726ee18341da47b5825e3b121abce6f027e38b211dd6a52e7a07bc01f91eb06b6002407494c72082088a05bcfd12d4a401c0298dd5016e5adc6de40b7826a383a021d66f0445000e0298003008638447c58fd1027e3b1a021c23b000607bc05b82ed0e26010c1118fd1208247ac6e18e75027e38ca021c0b705da1c4c0f795910cfa19b480387b508b6121c001823b1bb213fcb9e803f082e1984210884121764bccac1804306ae60146e18e6d1caa387cbca80bb107e1e7470a8d7b0562582a70ac02b02fe494a420c417016e0bb438981ef2b2219f480387b5090e000c11d8dd92e7a00fc97997a12b2219f433684ff007a116c7368e551c960d5c030979501760b2470f908b108239dc0da876b1cc902de0f780b72d491ed60f783f11c0e1ed4b54823d27b6028c70a91012e5212e426f84dd058138561f88e148f6b07bc05bc0b70f693856210965f0971381e1f8803f03de574c243973d2b220bb433e87132b52564c2b191b92a52108499f81b3836644026eccf851c0e3f4409f8ebc9b17140c38b85328f6b5a8c11f423b8476000c7e88dd9025e3b2a1abc41725e603b4ad4423b8006484a0d9d2952e7a07bc01f82230622419c160908505a21ba47cd842c816f000c2438b6504761a0c88087670dd21cdc320857f0859000e0d98003016e0074071973d03de00fc09981351f9e3d8404a91c3212a4a5437390de816f5cf40f7803f1c29000eb9e81ef007e000c05b80dd1c2902de8038e5480075a940d9848700a65cf40f7803f016e1ed40018e711cd2399427f803d2b7a0d5cbe880df01c6387ca6382d100ba06ac8808e7905320b3c83e4003ae7a00fc00147b5ad4a5cf401f87b50007037400147b5ad4a5cf40f7803f0f6a5a8c8e19295069a18dcabc80088f6b5a94b9e81ef007e0e9cb0395791c2906ce2438fd11d7a014c76384ff1d965cf40f7803f200e5a947e790671d4a0d0404a80a71b164a5402d8e1501a60c7406e80df01c638cc74182d10b1a06cc76782cf0f693856be892f3066a088a11dd1f3090e385434186410c7e1cdc02981ef04460c44880845b04760d04b9e803f1fa241048038fcf20ce41dc8f580970582442c9e0939b02da034c1c484bf242a3ad475e8ecb1c663b0c0dc858d022948569098e711cd2399472a8d7b0a0600f402d84f2a42704a409a8e129c2b07bc11192131c2a3f448208ecf23d604a473c52139f263f44b788ecf02963d928f9cb65090e4bf28f5c3552d49437e9bc863721bd47862758078a39b3e74aac4e7b8dc6191c14386d69c37386c0d981ad037239ea70dce1b035606d47134e1b9c36385a8e5c289219546fe39b9405284617aa021c043004208fc2b194c6a3731474ac893270ac60b428d5c51d2ca541ee2b180ee9a1b017483d438d89fa02e41c690f6872f07241cb8d0ca353024c0508542a16742cc3ae51a3877a0e728d0d7c906cd438e8718fd8a33b00e401d8e44a30f156c2d25185937e1de44e4517580ca35ea8b8c50327dd3e36bbf80009e873e343888f42825b04b4820833b062e047c0e681c107bd45a63b796210ee1459e41b83dc825b459c7e8812ca2cf37dc72b81291d5145760cf93391db1456e02f82c9108145660678542a2a7161c7b485b716b1277e537877b14e527764ef89e50b822772872cfeb21ca5982463d30307860dfc463509fa13e09ca876c6e721da486c9795151881650c4329514f9ed22d442e58bd2a29716242c58e5ca27f1ce4342513780ea1ba4a0e512ba8fa23da43fc54d02ae21fa894c20b0d4a234a891c2870401448645d868aa23f07642e19032a23705d40b9940101da007405084530b5544460e58172a20b57e484e510387de41a422950ff8dfe46ba0e1c1c32df543f6ac980210c8e479287cc0af218d43d628e84b6a1e309444234cd7826a335a876d1ed0cc543a600e810aa1cf046c07750e3ab724dda86fd579207943760ab8b9fac5e40845cf50d78e0646ba868d21b29e9433e02e85d30a0e55220acc17f02b143260da81b31cc1431e26284fd1fe943169a69038815702ac7fa50c3ae5e03d40798ab49d9303bc9df4ea79bb2592c7194ea19d4e) (ReplayFast.packedGroup 6 0x24d4ad451ed926a47b293ec93527e149ee49a96bca4f324d4b915277926a5b72937c9352ce949ae49a96e4a4cb24d49bf5263926a58e292dc9352c3d496649a962aa4af24d4b325253926a58826ebc9351bad494649a959ca49b24d4ae9524b926a57c2924c9352b4d23f649a88fca2cb24d48b2523b926a560291cc9352b2d487649a9510a42b24d4ac55213926a564a906c935282547f649a94b2a3e724d4a5b51f1926a4f028f5c93523e1478e49a92f2a39324d493c51c7926a49328e1c935239146e649a91c6a36f24d48db50fb926a43ea7d9c9351f653ed649a8fb4814b24d40524021926a00827cdc9351f353e7e49a8f9ea36b22bc4505171a4ca15ca8a9d5e306c1453e3748dc4a2971a4c0ff51179fc61a2a494c6310e9a24a2885c3532d19437ea1185aaa1b7483ca4f5089a112517a867c3a720e5429631a92d885cf0a5c79e82e70edd425631f96168f9f1b84b8c47b582ae372c8fe839083af075c962449d8e8a5df213cc6e900ea0b0a0ebc7b5113907562a580f52a4210340ab8633207240cc435886510de075c0ea8899116640b441087cf0caa176c2eb8187041212743018ff504f21caa6a6c935125e0f1cb1296391a9941f607894e6a0ef152496d48c7926a231a3c7c49b08161e3ca86921ca083492439e4f7d8dfe2d143424f5f803654927a4d70b0dee3f045a24f458ebe3d146ea8b6a9e8b1dec3bb8b589e83194c18793589e7f18fc37f86dc9e731b243b74efb8eee25e2119c28928e208ca5afc20f269127865a589e116bd3b36761873c9d930c8418981049d8724d488b4ec18dfe478a75fc5f722293af6383876e9d73454c8a74eb58c221692395c7710eda0e9c376838f0e561b02751d603034d3a7e20c8a40903f3ca40cb8105021a038c40f47a3873205ca13dc02d053e07a403387a304f53a0649a959a9cf308e43424e7781ba0482739d7fd024139b61b88d4a9cd70fa42074e69843a1b9c9734e65843a0b12731d02d215539862a488f89c33386419e4e5f8206250c39d96e69cbb040c4a1873b0afd0ea61238c2084570c3c11583a9068d395609881291831394e083833c9b6b03d46da4e4f8c62544a725c065055138ce18991a29c631a4c9b34e2f87860d9a716c7411c571b7c3b44e2982065b9a713c5f524193896a9e8df29c47174425b4e1d8a9215c270dd0db0695386639d85829c2f01ec0cf4e158dce462a6bfc1031afd382603a853c9c0f040cb738e038e760cea6f8c25d1a2d37660f095669103469c072923f038e22026eac77916ad36de3b38db69ba71ddc5164dd19df6095468f4dc18eee36f63bc8a2c9b771ce439d86872a2a56926dbc6d50db60ba4b664dad85ce41b26cfc77b136136763bd8b3c9b0f1084bb94d8181da53326bfc5fd0b0935ee07a97869af335d41204d77a206169a6bac63d03de19926b3c4c5105d290ea208a4296bb1c3c38e8f4890c321846d480bb1b39218605680af1e711ed640182a28d571aaca5893d116ba1acc51946ab8f6a2dac3558a3e8f6b1a8c9e886a513fd146628c96f71fc51bee0cf809b02ed1186230978c88bb3dec7c2845d1f15188600180568c1b179c2b145e38bc6146cae14563886e0e740bb438d8c4a0e32286c77917f113ce6c597a509e510ee286843a89e7140c16787170df50ed635d8fe68703169c9bb873b02290d5e27e84c50a5e42940354269815e02e46c4423b8eee47320d9d2c51132236c0d6c7250eb904be7cd8582822b53f4b0640b785da08f2029c7771625014639e80438ac6158401040039f9e025494a800303de010c11186371d61010eb52837f001100fe39b8ec88013401c7e883e480075cf40f7803f200e5a947e79067012a4a546de800909e65a947e78095252a00fc0f78dbd090e08ec001835706c22d943b593028007000c7e78095252a08ec05b81152d4a5cf401f81ef1b7a121c8038009014e025c04990671fa2014c22d9077076a04bc0288043035a0b442b1861c835b5cf41da8b651af6440488382b3274e1872028cfcf012a4a5411d973d2d4a00fc0f78dbd090e401c842809720ce381c6b38d7a808741dc0218e631b76389c72e8e611cbe35dc8a5802b03024702021d07701a60d04b9e804305a203b470d87b5035a09a40d98d831c3a35e473580511ce509a66ba8e531c9e38643068db6836706cc09f8dc083670b3447093a310c106b67118e291c5e38ac7188e17059a00f47128589219d010e0f78b65008504beb5281ef0846010a08ad6a51f9e025494a803f03de36f46c381150c6e010a08acfcf012a4a542438003007e07bcb528dbd200e361c05b810f2e7a002406983411fa21a0c39e95831c0e15640768563025e0d843b58115021e06b49c481bb1d0104563b58fcb20ce19b4803848708b604540d984391e7e3d048da8f44822b360c08a8d8083671c74833819f13361c747e59067033e26344c98953239a18141348f5e825f000c7e896a520ce3f3c04a8093012e00fc0f78dbd252a5cf424380090366361c34195830e7a03b42b183810cc2401cb528fcf012a4a5483b906703de1bfc88582c12cde42ba08ac12f02290e060cf805303de088c1ab838120ee35fc30e862113362674357894e9b0f5a947e78095252a419c803973d03de00fc00484f3aaf2037c31b91010446040488386e9058250dc5a141b3821e)))) (q (q (ReplayFast.packedGroup 6 0x340a2b2c8cf27ae199c33587370e721d9c9d987712b4a027c05195e32d3618721e8c3c329da1d0431b83d129ba105c941921326f21b94b8193d700061dc43b787090d5a159407486b386ce561430e90a70126544a356c0510bca50dc73c43d1a9da53749bc86e50c6e5c0c9eb89cd29961acc1e886ac93cf18dc9a083ef290d1acea7693790dca5374a6589cd0c6e5c0c9eb96310d5b0a44a7686372e064f5c9bc923113ce1b94a6e80030e821d4c2d780571d6637b468e8edd04ca03dc35986ad13e51b0e0e783668d2b47b4a7e400396ca000c46386c30d292d96a76832516162d94210841724263ac400183c3260658949d985a1012a2d8ca895625878656963b793b305da0d9a758c6df2b492d960018b0b064a53b478083c326061dbc9d9809505da2d9475883670b423f3c2494eb18e720c6c7584b6587861dbc78093b305da4c0c33396eb0e722d8c71785a10919000e58594ed0e8218dca0184472b062d949a087090472478c8538002a60318442fa9300ac4703fc3c255cd883a57325b3c4252ee52d2694486008d67284c3598b4896171ddc3bc8b570d6628b2530c63b0aae40524fdc09700ed27b62e485cd1759279e4f686ad0d5e26dc4fd827713cd27b64e386b316ce2c2c13b8a60938f27b44e355a5ab4a4f5a732c0e3021127563738e648d2b274c34a89d4ac4336f434a87791451587e33386b72c3718ec31e94b2a1a31b9c8685617813e024c183560d822e39cab03c01d20921b9cad455ff812a01e2af8c23f05be0afa5b1c0950146150234dc69b0ea627e44fe869d16c528367ce86af1083210450640038006199aaefcf9b298d522631b94dd083a5224a9855d38e8240f2ae6c6372a61429e2a080cd2526429c818d29320621502ae2d6090e82198c39b903cab631d0431c9582ab5b4a84ac886d6ab53478cad3d1ed0cc556963a086392b06434439e959921625bdc28e86d6ab3b1484a89559b8ef2253aacbc23f2b220a0aacac4870c424d0234dc7790d35564e03c82c0ab171ce4aef8664ab1318ec871469b8d661a6c514543f8b7a50fc5ca4b978b9216f45cb53bb8d4e4eea5fbc41524752f56082921097632f545fb922d176156062a985aaaafb4f1428d956682c7077c2fc816325fd184e2ad8612aaf7077c1ef55678aaa17d4ab1d05f01be17c2aaccf9b0e79554eac491a72ef155463bc8a428a130c641db809b0a1139e63218e78aa7b0c641db8509a86e48c4a0085089cf308e473c8fa9040154e60f081a0aa6b1d0c39e55338e86155439e55318e863e6c941400380061242a92c5eb0eca1cf2506ca0d0b6a283aa91c3d101494c6698c8490aa43419c2485515abc64f52a89cfcf0929454e18c9153073d544611182beaa1f1a8434794fa8c9b037c0ba4343861a1524b17864d0685542e13b8f2aa9f71de45ff54f5a606148c9f154eda8fe539e35486a11b79535e3bc899aa98317342de8bd0a96f5a4c455838182360e029dfd3bf213952ce0808020a963578c1b354a184721a1aa4fc52325111c2e38587090149526e101909aa8ff1ddc286547181ba0d8a844c54901f24222a36c55d2529517e06f8106a8b33e6c74f544d84065162a23c27504064fae9f59148a883152caa9909ca87324742d251af80ea17fc0d147038e021c0c0525117a22e46ba895d12b29d950c6187942784ee40baa10c6052615504e94d8294a8230c640e5839ea81750041b353ef877a4c0c9f793e2a7e3153498553efae3e48c2362c2770d894f6618588cca05f126c2a68157205e176a9e8c6110ee11f060ec85b70f814f060ab947ea77f055ca7d53b5845a3a248d38e4493b70dd41be89daa76754b43b753a7912622b4a9c53a38aa64a529c8cf9b0afd4e2637f9388a71b0cc4947538b8b0638642ac8557042e00829c4d3b908a25c2a9bfc1c1024948de91b81a6a33f0ef42fe81e103be467c0c593f9074223c43b7519fa4064b0a74bc16124c538860f081df1faa23c40b483a099ef18640524ceb99d633dc74b81391c4133de6758cf6a1cb0f948cf83de9ee30c34a9b4f4f92163dc27a6c5d321c9369e2ca90e481a3034492d49f593fa1dec4fa4da59e9e369c26284c31b49369e7a684c91b4d4dde7f282229e9f36a47ab84c71e9d4dc61eb8fca9ee33dc43b8536d8eee2982468c61911a13a8e75181a4a2d718648b546c7acd61b1cbb14f6d8ee23db43b75359a5e64d366a381371ce94cfe1f0933d87ca0f0c1c35333abae5bec0bb516987b245a27b8cf712bad4c964fe877713fd4c6e08195daa61b5ac421447759f5241643ba52f380223d82978d59520c94bbe3868774a5cf0cc48cc51218e6e1cec89052db81421c3296cc54912514b5e48e8e74a59322ac19e52c3877a526c9fc52ab920a05c419094969df73bec4bd4935818201f2097c935025d23c649a88f0870324d41c0529f926a5892028c93500a1010e49a8042807f24d401f4115926a045287ec93521f940f649a903ca2d324d48b450ed926a43b2868c93521a142ee49a90baa53b24d4b114d59926a3562497c935125d1e1649a87848deb24d437a4691926a1a423f0c9350fc1118e49a8462914f24d445347e5926a1f9294bc935277d4a5649a950e911724d444542ff926a0bfa131c93504c54a3e49a97d086a324d41a8528b926a60da045c93501154a2649a9550a507) (q (ReplayFast.packedGroup 6 0x4eca3accb5d1e851d5e3b3873d2af236023aad4350e79158681c8bc681d31ddc07444018c821104209856108011aa610d92c882c7024c0b142a98b1e02dca7240e981d21aa2151c77915e503a615480e91616108c2cc80030bfa1de43ac8ac12ece1d5415194dc8b33040c72f93a32dcd03a607486a888630dd44cd42b5856a48d2074c2a91616000c3a987790eb21d5c6de941b15e603a41c38ac1125e0c2ca2580f7255a418c201858f209e5372074c753161636f4a0187791702000c5798c03283618dc3a0970501362a241a18b2d0e7a09dc2a383f901d253942af855b0dda3ecc5f294dd067a3e9420180f122e103a63a086370ea61cf4b82809b28361d5c0019063022603a49288339067a03c440685991c9210c47d5971081d357847d980e91c91278e0768fb307f3007c1fc8f9e85532c2c00182a90e8a1aa43bc89e30846587c10d8f9b0eaa18dc1a1873c93c71a3c3bc87550d521de4154874516161d4c31b94032e0a01fca0d8a89170203d403286b30001266e1be89e289f3047c00e84b886871d146dd844124710aa63bb969316160d0c354899b0552108c8b085fb28061b9427c855085530aa46de47558eaa2ffa154cb0b0d52266c21180032cae537410187790eb21a3c5798c0317022a24a278065102a205c3ff87cd054e0aa413b82f3165a528c1de91e693375a4c3ab899a9b0b2bcc2e08ae093375884354874100061d4c31b87790eb2506c3478af301f25a2c1858817255a21b4201978720724bf48318be50ece18449fc908286871ddc1a18dbc8eab1a7451643438eee4d04585875528060d0c8b085390a6e000c286925b24ee58c4301920d0396185ca51868f0e921de48318af318062f94596863327e11d563ab87770d1e2d8c9a093d30ef22e045448c032d1201941498b2d04ee36621a1d4eb06861a3e3bb94d686871d5c585899b0a7214dc001875306861ddc3bc8759283653ec5798c030d1e0c2cb458635119e203c1019451211249dc2a590630c222f921a1cb0b133614e429b93410ea6500c93b925b2c6248340e5861b29461d543bb87790eb2418c2868b2d0686506a4cdc77726824f4c00187530ef21d643ab941b15122bcc5608b8113360194b4580f9102e00043e6886d21d247a481c856f2f0e50b40aa8be50a8e361483154ed81f25e1a55bc5c10b622ada9a0cb0b29da1b9c90d8003268258826ded4fb0d3a36f2b49c77915815a265b183bd27f246dc28a929307c11aa628686a91b795a0e2239682ac3b1454b0e5683ad065de2b10d6210d5e1a74a7d53418e8218dcbc486832cca4d047cf82d08e931d243a58ae88d1f53ec347850caa43111c90d86370b1e02dc34144f989f24cd4a9056758e761f1489f4af78e961d1c57b499f8c6a267a0b5c3210abe04640b580eeaccb1cd46dd55f5abea1872b2dc0f32c51281ea56970d2e4243824a8c951138a0194503565389361b12b25c3cf2df52b9e3a38ae6aa8b05b4aa24e53803e00741108e52ac870e5c0e49227067558f62fe9564ac73040c703962b8676589e20a9238aacb111c2a98a232405272e1bd83751395514e309855b2aca514ab12c01d0aba45bab06c73b062e45bab03d239067157c674095dfa4720cea279c0bb09e5574e19c833b0f2a041aae2c5bd16414b2618a92c8a9df53bc7cf55a98e52195a4b4c77912d15616222861ca3cf0f840aa91e68d8b0c3c3624ae78e921d2c5734bfd8ef22ff24ccc779133152663738e092b91522605f82c0a747086c7cd52ab8bfa040caf98e5d0afe15647d950bb870e4a72853d56724213ebe374918c9ea3072c9554b678c6e2d9a694c41d062a52ca5b2c74327451cae6948d2b08de3d42356c6e526c915962af8fb28547080c04d8af31512300c596944f04ee205440787ff1166208415191490e560bcc1d396310ede0f84a478709038a02921e8c10d0001000ea76800307a2159436f8f010846429a2b2c3d1000653b47d784230aca1b9c90d963f0cc642ec8f683c30d5a389cad293b30ee2045ca4c46ad81ba56922b2d4ed00060f447d78b650786159421187410d5a0c4410d8f9b0e7a18eca598e2727661dc4857c09f29311ab62b287412baa4124857865d0d5a1cecae950af8aca575421195c496cb53b400183d11f5e1594a4483c32c7e2d942b2c42329ba0f0c2b24faf87a2000ca768faf0dce429e853869a9f5f3ebc1e894ed0d3642bca44c3110436577a857d4ed00061a6c7d78637209242bca4350a78c6e58243319487047257327d7d4ed07a2000ca44869a9df718749814eb1abc610dc1b34e7988365dca506d65f229a1c1425b49f39f9e032404b978493cf4a84af843d1918e0f42359d579020d0f461e183d10d661a6c00194ed13ce1b9c90d95a92c0e486c37390bb0e8253d49f1959106ce045cb0692630cbe0f847e8912693cf000c1e895d52092087c90981ef139b468498146b3a9da0f440018753141a273431b8b650cc61d04a7a930327c627cc90d892f13ce56a485d960d00a21aca4f3c74123060d344f34b658dce1dc44f9d5d52092087c90982392341273631b874128061b94bb9805713ce106c11c92832426087c01080511cca03b4a7a93031f5e33342288fd509d6138c4608d831df50f461e183d08d5b4eccad2809f1ce50f46a7683d10d36000c9eb88cf29ea4ecc04a8fcf16c6) (ReplayFast.packedGroup 6 0x235c44a8867260e2b7a8abc7530b5e351c7bd938108ea3e2c8d496a30a26455cada8ecaab133d143a288bb085e10ac00f83ef044223042718ccc9177351c3a28f7b270211d47c585132d7e0cc445d513f803a041a56fcadf067a384c18b81231f3d2b7e07896910aea2b7c73a506d88ea450c7c55011a02229e26e8c3132b12002a689c8d710ce15d4a0d47558e8a03c4199875494c7586427591e12ed6460c04a906c93f3025404f81e282a35a6c29d409182a20da40488e5a84db45c489f40919ba205441b485af2e3e344c734959900ae57841d28091269a041c00e826c88a327e45b5426d8b5e3fbcb51971908a209b44608d1d14c609dc5864d1382a20da46898dd102a20da4b8f85af0d564d32b8fd3f1062219fab8cca3f2e231dec51754df8556537ab6fc221003e07d4a4356c58a264562953d6c503c53c8e54b8f198ef62a2a6e8d44302a1342e6e88d0a9a3f3c649264d0b9a3e095c6854f1987e2086c215425584da095478c84691e39374613682551ba23c8c35d8f1a9a274c8c9534d0b9a16344a68fcd411a3e1aec6a44a0782a24d8c5035387a3f64e1a2ddc5bb143953be39b94ee8a7f033c29f54798dd651e427855dfa4c60af2996c4192bbd281e503931d8b9616ec5e9523d884a14ea503c745140e0dfc02b923d263a1c249a1948507de22ec199932caa171b948c6531d80ae1db43b783c7077a4d0c7f1851f214e187291ed31d2a164d0c93a875907aa1dcc91e8fc71181542e22b982b26851d663ac8f931e8e1c5c7c55343a702230429d84e523194c765f18b05182628fc089869f2869281e9a18a072dbe5afc7ad8f950a5a17ec597914f2bde542c54552e18146025c7f792e09a5f41348508339263a0cfa395c72b1a5e3d742348f52adff1ce432086432df352cc19d56f582262872b79cbd902262beaa24cb9d02262b8a72cd68d16975ae43b84ab19416126c51247bb8d2e28e20a8ce5906fe0e140a8815395622d444bd8b4b16b22b640ec92eb01ea51220a8c38502a62ac4a0d8eab070a0dfc3bd899d145e5b9497580f5009a21bc3dd81509d571dec5e94153956228fc5b58c0713622f8c5e1804d03b203d40a992ea9cb32ac49a196df1cb20f7c06581e3038a1dc272ccab126863f2c1e383c307b204947558e592de61decb7256f397a607644c756e582262bd2b6fc3e51e763fbcb5d8f5b0e3a3d829a1cfcb17c6231c9f8934316095b763588954ada309dc53a56bfac3a5aeab5ec52717215aee8ac93fb07c9429618790a4ad6f2e6c58e90ab17451ebe37787ae9ecb03342a0467f9f9a0cea1b1c67f06c52f6e171870c95fb2bf40898bda9eab3d5478986731ec95ac69b196acad5f2da460a86b114795ab660a96a58ef63012b51cfef27f5594e10e8e5ba2c60cfa726ce5b1cae1c5c72655c181ea1a348a8c63122a13d3e8f6921323c915662ac8f4e825f10942fd86e52be65074097976900ee025c06184bf0aa156be4d1815717d1550e2aa95af07e217c2923d247252e4a0a043c501010d3ad62ad8eb48f5b40e49d780f108061eb267cc75d11ae18cc67c9542aabf57042d44f3d8c6a152cb294bcd8dce557a58bd66b28464a8a583c37321b52adebc38bcc955b3cf46d6876e955757cc90a45b9960e16e458b45b5956e2aac2da8aaca68f08749a38339082e48e2a9fc633112a232c96283092a7d5a8610b86f4ad3f18ccba2569d884a389ab4dce791f6647aab4bc6e71b895a2610e82fb24161ce418a91e305c956be2aa95af27891f8610e84230fc115a62b493069b7736ec19d56478416513a393c3270e4e1d72b10c63723c9587e08989bcac3711348b74e079c0e107492455998d520c4caed9589a8be0e8a510c30f14414e7e9cf920101fe47b2abed04f2d52246a49bc937249a0512aacd58702064662836d06d057d5466b06843f247133de30d8cf6a9af1b9c92854518246049491f968d01ce006c04f86d2a87301bc05254359cea0494b4896a103822e62a08c13d1d95385e092923f2d22024c0e08e16a1db0bec8764d659aca11520afc123024a039c0af52cfa402586c9cf47e1a5f21f8292bc0a324ad362e31b958887930f24a0840bb8176362a881d1032a11358e0548d62800b1404002527b88b650e28afc0b922bd487605c9434a3d739e48f55165a43a1662732c5791cc940261b692ce8f4707243d14e5d8bfa39727f6c5f720113eb600e8fec9cf318ec73c4dad872a36b25a6c5571f5924068b2927a8fcf0e64b8f47e392022d323d7c74f0fc50de601e87e6816b0de43d74087816a021a1e6c09f07992f163a18bc4802b06c400a400583620012a1cc4812eb149b6371926c972f0b7cb6948f3972e5b8a16cc2d911e5457e27f915ea86b06c4b7a542d8dbe5662924d2492c0d4fc6b48962d02454e8608193a0a7ab18cc2a496472a854f4e3728664a74717dc2ad8611287240a26ccc73b066636629a0d56709720284913957ca55b1d14a8c51f1882a4be43a29627242a15e48f85235888e479e2a9916ea2e31c2494f50e98a9207fa844c549061e4dea841d2972ab13e7e0958e749e871904a7e4e5f8ab64a526dec071276136ee39d8d999f5a48e26c0c54d11f12f1e1ba81b29733384c765813d1a8d2d763a2891b27aa1dc4b8f876e9617044c5cc43cf879e36843b8499b8ede186492d480d877a))) (q (ReplayFast.packedGroup 6 0x16ee7a284739be216ec23984751a8d16ee6a1847b1f1515e65b58b410a562d6229fc5fd0bfe10ba048c057012108f611e89c4829b5bd44f240919e8a02444f1801f0e8a14fc10d81f503de053489d85fb290e54242dd88c0829b05341c289e30a7e086c355801f1a5d14fe04889e3003e1d1490a8dd10af615e429f913b0b7713943b4453f9ba215e47688091029a278c1bf801b0246486c21293d70a7e16ec53085cf136736c47a38ef51a8e39d415095ab136515e64f183151ba2024400f9215118254243a2857928f537464f1801f003605341c287850d5634be7018f7b270241b46a349e393c63d12503c65f0e79278e048814d13c60e145038d2f066e3e6c2bf8e030bf643ac9a14d2f81224be44f1802107de3fa2503c09113c610742128a0714c214ec4608fe3290a2432530c0e90b75281e4f18091029a1074a59838506fe380c7c949e39e8a02444f18a61148202444f192f90f0a281a530c73b0aae52cc19e4a07829a0e14701853b14c1278e0a68091066e08822ddc14d06d2281cb5842219f3616020a6c057044104ee9a6814d027633ca1b2d437076e578c1b2426d95ea08be3bd8b048443088419c873b2cda4fc4136936327ae1aac7a2822f008a599469782490b764d62117ceb9044309b4048931d1ba247647e594770d561e54a378221278e1b841178ec30db6278c7018f451f764df46a3531d84da3c047e588bb8d56380c45d8f449d170bdc0ab8e8a9a5f1d14697970f07b906fe0df8d0ea02b276c4ff89db06e22b62228c0e908a1115e851909884db024422b8339062a0cfc136904d202a34a42bd8419242f1bac6e251919506293c52e8a8b14f64f044af501588ae3ae619c87390e7602449b18a410afa380c29d87670cd23d14530c6ab1be2351c23a8f8a88af02447e5901504da115ca8491d91c0600443ca8f45118246a4090935888af115c10d8a612099380e7018eb8a02b09b404890152322476610d841d20994056048826d2dfe464410d8f9b2029464688096de84db02446e8826d232142861ee90a107c9464619c8315209a39a422b8f452a123fa620c853b118109b60488dd1067209b43b38fe8a1433ca46d682bc9fd31cecb368e5b0af909b619c873b1fd21d1413682bf1b5a60844fc83e284db0ce418a966d060a428413645bb8b9e16ea8b3c777086137466e88217043a024422b95091e8a23048b3853a88af4d8c0088456a2cf106482644579e8a380c22b50839fde0f92826d2392df138d608083352105374671a8dd09dff0fbc771c53b1e5938d604896bf1c6a59bc19d8e5b808a599271ac217043a38d420c94b29ba302446e883350202085c3a290829c6b10a41f78f2c9c073da498e4dd19c06160209bc1371e1a04e47204137829a04dc7214d71b01e1eac0548da8968f38d471f829f1ae1278e7f194850db9024602b809082a73b8c9e38ec32d3657a2048c091064a054cb3692c926c616bc9eb86ab1a8e455c77a89e31d962d1c1eb83db1ede3d1c1088f372d523c8468a834526fe39d268ad6db13c92d1e0a993630b5e02449eb8dd093c74d8c0a985af01224f5c3558d472cda3e4c234d6912b6906fe78384691e15054e04887451a2a0c4c5a38e5b26c616bc77f83372bb2413478081531fc6542448689e32321054e68a8b471dfe024472d93632afa16bc19b95d9037e42fc1b488c11f26054c37b869a9dff0c4caed810701be402a5a3cd1526c616bc5a383371dfe573a5a3d4ad1a29095e12a8257168d3bfe88595149a2b024468a91670436087477f89f9051d459e9b191670b5e0cdc1bf904ca2cf345404891d91cd2086c31c86df242e459c77f5217819657aa8ecd3630b5e37463558dd0a1130ba41474d15a6c6024468a837f066e422410d821d1dfe579c41b83e09dff3c0436f86390e8a3bfa844c5af209b1aac7c9d4511a8d3bfe8a693ad242d3b8e76186d69ca70ecc7a249b3ac3e26ca11ec9f9047937c67bd8f77090234da4e2d0a12dc20f824e1c9c326ba34141288ee293873bfc6f88ed4936b26d44e28635138526f61998e53085526d64e489bd136a26cc4dd8ae721113cb64608f449c4b3cb41288e249e5b379c0958e429a2b5c7c1d24d11896617ca5f8cd0b1e592d1e68884671a292ce66c6918496031de44df4a3b9fca1cf481e863b0441024602b80908f6b26b45808bbf16721ed45f8409181222d1c82693632cda4b247c996b11476455e6a38ef52bf609748508f46a09b02445a393631f26351c6e8837f2b113e4e07496ae9ba35c7c689d34d1ec12b7e3bb87791805298ea37842a94771ddc51d49c7a09a413c1ee409180ae024222bcf7b1a8e4e0423a84571f15024604887530b5e2b7c35495991a26271c3a297050dce5d9c8ec8a62938f03a46a38ef52cda0c946e882951e6e08447a390a12bf61ddc4e34d1381221d4c2d78adf2b3219846e2821d0a1e100c35480e91a8e455c79b8f9313b606b4a1a8d129f275c9473c84e309b623047c494851f255c96213853b2e470fbc460559995be1aa404887530b5e03a4acc966d0cce537412087b72bf64e043bb89fcab332b7c10e850f01221d4c2d780e91a8e22ec4ed8f612b130cdca28ce13286b04aca1a5157a8a20a444fc95b69f271aec7c94e5bacde517ca1b4adf81221d4c2d780e91a8e3d14ac4966d22ae100c72d8369035a) (q (ReplayFast.packedGroup 6 0xb5c86348bb967e0bfc0a988bb066e39f453148bb847a0bfc3a28b3f19a6054c45d8153167e0cf418b837f0e7601148b749bd89ba4eb245dc333137a4be420c8b65295e22ea669c4e526a92d46a579158967f27ec271851322b208f24ddc7392e05146659f8b5085ff054c4dd851905fe2ce6198865f0ac92b6648e8de30b5128261f788a5a95e114a17fc53b0a3226ec11e83d507b60e141bf815327ae211c3b3865b0dce01fc504833d00160bfc39d8317062a5834af394c52846229456c8d8301d225ecb6e89b094131d1419993092c6d211e3329379108d26ee0a98a09066e146421785530a7626ec7a24a09847a0dfc0a98a09067a58340228b3895b32b6413d4b399e8a11dc067914094131464217913b1dfe52ca28cc51913f711dc7a24519847a033c8a084e393aa3d12228cab1147909ee67a8d311a86334c68e8d0519f609a40be827a868b4d6c1258e9a847b14641a2833706620e141bf81530e8a1144271821b241239e45208fef298a08f422996a3118255bc6a38f471e42094499244e388a214641a283370662054c3a28e7d1e8a5a8c8aa847688a314641a2833706620e141bf81530e8a2ce410d821d0dca482473c8a41298a4f6c5cc869b19ce55bc237845109c65ddc4fd845289c73aec09e8e0488a3482434d8ce72ade12045048e7909c6460478089d508a1339e6728d231a2e094c50a80f512a92cfe59f8ea696a333cc67e8ce6967f04f4b644b39868a146419b838502a639f4a6286ab17312b66a088e128acb1d1439e94fd0ac92826707813d1d8916fe460913d08ef16fc239848308ee11f469a49d5a70247ec9ca938682b33d1c74a8f371ede384c0ac8db08f771eec51f49bf8c7e276a28cc34506620e140a987450a3226fc50483d713f23fbc503821b14822752504c385137e531428c8345066e282429d8aab2e4a11ca555c451173128261a2833102a61d145048a5f8436290631b89da94130e144df8a07a98a278e29d8a0893ab1c343b749bf868a26fc0a983310aa61d14503834502a60cdc9024519868a0cc41c2874513aa531428c8fef20ae278c504c42f0b7514661c289d5298a0d14198837f02a61d1428c89e3a3063c0228cc42f0a324f6c0088f211a8e3d1c8788f7a8a3318fc39e94ef0d5614ec2cd85191f123deca488f8b08e6130c59f49db9ffa51b401049d5868a0cc40a987450aa626fc31c873c938b382c6ff8dfc937f0d140a98331066e4ab490249bb8b0243ac46049b78a76394a4b2c63f23c916fe23985bf08f211c46a245bf9a7211fc7bc452994be16fa1a2c153068a14a496792c90dca5bac20d923900420cf406e8d8b0cc9211e39b87390c76362c19e92f1144514a61bf81530a520cf4b068045070a0d14294833d1b3253147a286ab08e6384c6a396a3282114a62948847020e007421548478a520ccc1a2815325f210644238fef231a2d9427288bb88a63cb2423c52925f2054c2a9833307c242dc5b28d768a530e1429494c5108e5a8c2dd4847870a14a4a6283e1216e1aacadb4529868a054c2a98a408a4f1aac680850f88d23514708812b1ce10bfe17f8aaa88d311a4293852d141111a6516852914050d161a2833d062a0c5c005838506fe054c3a28469298a143c42389f91fde443411e967d138607148e189d5051e2ce2423c385068a0cf418b8469298a0f841eb905d2b9d143ea62842f0a1e08f41f089c3221a211c69b8e010256399a287c42f0e760f5cb8495cb1386211a234c37f02a60d1419e960d0e7601142c043458a1e3fbc82b8f2906fe44644fc83d7070a11a4a6292c92c6e08f44e1834513aa1e0c1488d8d137626fc4dc9561136d0d164e188471ece399c78a83451a2911a62878fef20ae0dfc88c89f908d11c0e8f6873c8b9715f43b3866888d34be40a9855306660dfc5b282431a0235dc1c284691e89143e1f0837f0a1e4b2411e8385298a270cb1b90b702a6172c4238d8b0ccd172e7338d3702623ada287d2f902a6154c1f090b706660e143a292950a1e362c39e450f87c2154c4b28d010a763d1428788c121d615f2287c57b08d311cc0ccc5cf0b9628ba0a9c05726c602442878153033211a420d924888d3143c0488153033211a4081932c8333066419b809102a6143c24e93831c06298c7a285ff083215fc91d873703de521ca849342833302440a98199067e03f48f5850f012239740a9846988563d141f788c109ca4dd20ccc09102a6066437292508333024472e85af2cda054c3558f931a8e5a442348ecb07b6065c70489b282a7231c0a980910a1e22ec95589db0e8a19848078123074a06641fe41538122143c45d92ab13b616bc33097250a760874807837f066e048c7c995cf138a077c0f080e90d361c0c0a949db8122143c45d92ab201e59b409185af0a7622ec9eb92ab29965c944e280e922ae4c9245dc53f085e44ec08193908a1f22ec4ed966d043a143a4edc8bb1e0202446bf85af13c64fc4924801d1cf2054423989c501d2276c7b049e3917602449c1809111762b2c19b821d1afe16bc4f18f010a76385c7c980e913892b2e33386b70c7a18ec7404a61866e1e124f1c4732702450c00e8150938b2d4456c8579159522ee0488d7f0b5e16ec45d91a9138a02446bf85af26ea13a42ff914f2cda3d1409293810a26456435589b2938b02446bf85af0a76) (ReplayFast.packedGroup 6 0x1d1429d8a0702060cec24e96631bea143a0ccc15907c90546022810702b21d14bbe8a072b0e0adc8c5404582b23f2c0838159008a492400e81531f6a5a6c00e8151020e05647038153298a06642df87e283330074b0d4045820e05640cc833b020601140a98f4504d20f949fd911d0a260bfa134c26908ed066618b873b02b2054c226916e808b01140cc815914c62d447e586ab298a11dc34a4385a25e230212ac33525cd066608381592ab101160ac810706720cfc07e958702a63f2c39d8f45298a45bcb62804508e5050637190a0820f0504b368255042e054c188966f02b21d1408387e5033219fc4f5419983320e12083c255020e1d141b1c5fb199909560a981412cde59b40ac83110e8a0d8c12a867f1b161aca1b1c7450aa6040451d42558622574a0a0c2550282041c0ac815306c6487c234842b067e0cec39c804509e248e42249773233201cc94f44698a265aea215c159085627ec1f790d508a60874970436384aa05641b1833b089b01147a296bf08ed0d8e0a98255089e05040ac8363066a113486a96bb13f511363a28a5e86c70564b5f8362885705648b1436382b20ce402289fa84af3704b8c425582a605040ac8257067622ac12a4257ac1a054a12ac7e514450506083815902a6050412a921f06c6095c19d80452739095e0a98255243e0404b4d825708a64cac10b92e084af17ec20c946f0892095c8d280730a850d8e2fd8153067e0ce4967804524721124b5d825789de13c437486e128f2426212ac44d2dfe48e48f24141820e05646dd81010b31041e0a98107062259bcb3681590e8a3b8c8c4814104aa56e4359867f1fb109560a98159020e59b4b378ee30282066618887450d6619fc1b1414186221d148c48553020240f2083c1591f9605040ac8153033210ac9ef8107067e576c19d92730e720c5c12a921f008a281c10e914d295e2f6c12b853b08ed095693990a327be246c10e8fb3295e12ec68f914d17b6095412bd56f13ea2fc45b08b6925222b5a12ac53b0e5614ec234825704aa342c6a28d411a7e33546a48d19098a19d45c444698a7611a43dd8daf1e6a3e1c35d8f8e897752bc78095fd0cc612ec3b39096820f0504215819902b2229c0838a072ca60074452491b885e26da453c53b298a58dc1d987e3aade1a5680a8f608857056421581530e8a1a5431b87e3066a086c4ed47e38d2a06640ac81530672537424e84268d771aec4a84695940e06660ac815303320cec34a815903320cec18b8599a3ce054a0ccc15902a604040cc91ed0b320cd469487848b33159419c41998a76054c0cc83150b3106660a08101033205643a283391dc61f8c10b918926551f8ea57946f08a506660ac815303321f8c19d419982a604040cc833516c906660ac815306720c5424e94b2828305040ac8199067e229c9ed8df512351eee34d87ba923714ec2df9324914f05640cc842b86760c5c18a873b02a645bc2268020833305040cc81590a7658dc4558477048237d4992419982821d14a6289e30c6e1aca0a0c159210614ec0ac815303320cfc19d8315085608743558f45209a12749ed8df508d204b46a281411c2110ae0ac833b062e0cfc45388bb28de114c21548bb9f6658243b395f2914f056419d81530fc7599434ac045240906660cc83150a76054c2ccd4b30b320fbc4fd45998202479a24ec44d2cc90666080853b02b2054c19c849d043a1aac5b293db1bea3d1423481991f1512760ac83390202054c2a98745147510aea3b89b6870b1d14a5b42ffa23216a2108ca0b0ef2280a0b5d1192c5a047a0acc15902d64e0c0ac816b0bfe1d1410883db0ed25df47a294af22b211dc27693b1020609a6b91842a842309a41c2815902d61aac0a993a1298a3d1c6a382ff093a298c1bf81530e8a0c9477a88a700160cf4108873b1e6e5834b6682e90fc50bfe9d0874506664552134c38502b205ac355837f02a60c9417f94c51e8e09a419b93751e8a11dc4ea84e90a264fec9d842698d56351c0bc8ef504223d1479b847713aa5aa42898f210a86391c0388db082b3054c0b5815904d216641bf8b39117516663a280fd0206166229fc21d29ad149e6c5866282b305641ed816b0e8a09a429f842f0ed2040c91b415982b2149c0a98b3902b2149c0b5837f02a61a5445dc33d008a583235bce131f3e351a34ad165201e1d142ccc3330d2a109a0acc8bb02d6149c2cc838506fe054c3a294c50a761adc198821b043a290423b8f01155655bc04d829507ae07847098d4700f604ac96b81588d6f149c35b88bb82d6149c07e8a608a4f05ac1c2837f0e8a09a4b59913b0a7622ec886938d1e8a10bc081833d0a4e396c0fc48bb9e8a05ac134853f085e054c29d810322761d140d0842907de0fd445d833129f922ee1bf891d070a05ac081833d2cca090429348478dd6462a2ddc6e323150bfe2a98e2884d305ac1c28153274214eca6285ba847b4ae400e84bc82d708f41ea83db070a0dfc0a9874505fe2cfc66989bd04d21544b4d8e790dca1ab435494c5062e1da452084eb108e0cdc10e8a09118205ac56c8d83173225dc4bc416b8abe246c0b59669294e16a47f988f1121909a63a2823d05fe2cfc4de8cd307aa0f6c1c2837f11760a643748305229e1aac8c691e1298a084c7c58ecb1ede351c6d88f211f1209a40d780370046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1974893907b1b8a3f3c6f18095012e5e02088c77b02222a2a714c67f067a086c3a2865f00a1387e73a8e199a7e385e3bd891a9bfb10e457380e90eba35ee46b886728361a3c6bd906281a303441f04df197b636d64fc83e097e70cf45ebc21b0e8a18e40284bc9808a389c2118bc4973726c453fc77b1339291e82a8b82917722ec602499398221a4c51e4953948e08b453f467f8cfe0cec19e820312a60bfc2cc833b067a080c33f8ddb12a6264c21c919117922e6a4c9c2ff0872264c8c84bc986761b946e2804508420bfc8a6965f266a13542478fd1200e3f3c1f0809322161dac0b98df0973710e48c882ff04061d1430087690dbe264eb58877b0221254e21c820306d22b9c4a987952dae1ddc091875d1cea235c5eb88950ef248bc5ff4953808a0da44a984210eee264c5b7cf0101d1264e573875d11ae1a3c433899310f6219c6e596b71759254e3a286011c56254a504cb3d17ea26c448d892982ae387a3ddcb1f15c62ef45ce8929176d194e4be87bb120616cc5ec898f16ea18c407a865292fb28245d2495381d22b9c3ae88d711aa219c43d881b0eee254c4c98b6f1b9626b424d897c96df2efc24d8b6e941328945778bef1796265411681131b69254e573899312a62e6c6e5898c92a7153450485db02ae254c4b58a211351264e5e48ba31af6264a5e7c5bd179d22ee59d8be1160626bc9e08bf28cff0cec19e820306d222ecb6b867f14be37fa45dcdfd19ea0cf46e88e17117533d6b4696b919e922ee10d8f9b01de22ea70bc1731bc6382e04f80a1078e4bba703ca25143a27944aa93c113dd04465178c01165e0bdc0884e0595ce03a43ae88d710f61ddc3bc868f15be418c5c08be5165a055c9524dfd867a0cec1018dfd1c0a297c33f4e05adae0da46ff867e9c030f5c7ea87709bff2b9c3bb875d11ae1de444a8a2d17f22ffc9f08a889bfb01142118f009be31dec5178bd3165e2f9c745899c9bb736e49384dd184364e426e1d3271e0136ee5d7840b170536de2ff91369b5f4be491a4d7f978635de215830f1adb1d44aa74d418e8a1554908947b29652f5e57c811317ad34feb728bd29a73300496c8bd29a6f2a5c48d8c1504ee392269ac9ab17be2fbc8558c009a63261c4c7922d13392d3e5a78d0293c358cc386440988122782697c5532c561602694cb3713562f7c5f78aff171a50c4549424d97be2ef45c6824d180110ae2158b9092530c3c49449b7936e3032691c6db0daa1c1c9384d1fa6824c7cab34d1980ca4bea68bd42328a534462af90249a17102c3a786312b7d341653a8b7100ca261a67ec65724d218c46084cfb8c62152496f4cf5824a1dcc04f92da99e730545c88b0517c62a5c4d88bf528622cf2673ccd32675335689d90850c91334e7d490590edd2fc65fd8c05175e52740ff4bdda98a573a365c6cb040121d65fd8beb17b221d457d4bc7851e20dc75e4bbb94d2257c54995c114e92e662af859d20ba1dc25a5d10b169507260b981c930292e2e30b92669713125c221854096d34ebc5b741f7a83a07dc03b84ef012e503a0a3c027028d2d967c68dda96c35164a5944e38926138a232cec308ca00822eec5dd0ed91586bc385608b7f16fca59424597162f741228bba96a31874bc04b3f9d862cfc39e801f1fb52cfe7618021263e1b5436d8707051d2ce62a5840b2e8d2b662aa85f50206558a56bc5530e8a0ccc0808ecc955717d484b4a09963a28242b74a9b8dc246322e4c5c90a964dea1d1c3a30fba027ca334653881650343294449a16a1122531c4472c192986b138e1892cb111cb06896494bf1ddca604a5b882a52ca520c91d034128264b980f51639281e2fd911493c745fc70149bd8c7e435c93886da936f2cc413b8a8e92f33a8c03d809302ed25de1cf839d03261b243b4495d97825b4458f47a18c8a11963d0846888c31524ba3445d88ba51cc4ae8f7908ca3dd222ec45d08c23ddc2338f7292bb11c422f8f80926f5db415f4409926e10245db49518dc245b484486d4881310142048b86926f101c2048b7091ef36dc82f45799f2a15e2259cb4d0bea229482f84b311ed246e58288a782262f8a25dc31324721e8425d48a5803a17d425a905e8fc72474825839e8f77261c58f8a7516e22e94a24806502ae35b2253d29f2c3a129c27846bb925e4a7cb2186ba8dbb1bac6e146bb8c2a344234ac77715be1de45798bc717f119fe0cc85998ef62f4c5978af517f62f9c600830f0b3106660cc8c070b6e2f8a2dfc4b52acd16662a689288a871d14308976300865de425a86cd24721cf2287c95d14b629cc544911f150112ee39c8469247112765c085c116dd11ce5e18bf51536303a234c4af22d911365de85c3180111265c88c0f182645445e1442b88162f0a17fc9b117862fd459e911f180d093e3bd8be6826739d47b081331d9506664d88be3160a2cf460393c117e905ae39c87050eda146c36e41598a361db20a9c3392cda54640224151857a0b14371982082773c847b0824f1e8d011602b8044820f46242d34045918e05640228e6902b23f2c022810702b205ac00f801d02a24c6caed94c5140e1aac7b089372352419409d415182b2041c022816b02a2054c0cc416bac0e085caf8415382b2041c0ef816b03c23d140228153003e007417f92f5126e49ac2a193b901460a5a17fc55d0d56) (ReplayFast.packedGroup 6 0x1efc198946f1c6e0ff2401ca7514d2293c5498a7b152a102c3a786930faf1524b4f47bf841227cc71d8de12c16210c6cb46dd945e282c4e48a1d142a255451a81d9181115be0b585bf00ee1efa253c9c9029a22f20b5c0770e8a05ac36e892902d712a403b874504761cecb318315178e05ac2538bc90ade200a253c23b062a2f1c0b5807709521d1439d966311e64a7c25383350fae5c62254c077095216fc3df843922ce03a4573898f0eba235c46a889510ce206c50188f7940e1de45d380f5132d1efe37596ee8b7f08ec18b83150e721cec3a288f7096a008225dc315178a17d42df8a60895301dc11d83090f7e257457384390952459c25d495d8f7e24a6479892f078a0f1c4814875a2ce21d2254cae722ce12a2481d2e116a123ce022823b2c4e1cec19985808f7f08ec18a8bc702d601dc3a2873b2cc637043df8803a53e129c19a87d78492031c77047bf80ee0da452a47bb949e2a4c3a78e288cbb29cc9ea8a788ca71a4c3c7456fadae0c5c0ba83330662048c4be8929141215bc479807f0ca515beb6b856f0cba08245dd465d92061eec71e93dd2d6915be5058a39142a57044aa44bb81d21d7446b88d5112a219c25d856f14ca24ec3c48633152115be10493e1258a269c5f68dcb177112ee2b084bb14e115862b0856f0a961e246e5899f134115be07a899089772e845b68981172a2c6ca138bb2894f4b9c19f407784760c5c18a804523c615bc1988fb3125e0f141e3865d0d5a12ec5a8809700ee129a32ec65d0ade08ec198892f078e0f1418b8045062a478c39d92e10e1a40c43b6861d0f7e1d9c82f933509191efe39c86628cbb08ec18b8045062a478c780456f84760c5c022831523c61ce4333412fad3a04ba22bc457258a226c44e886d100634c432e87d70ade15245ba465d94ea2574a1e8b7088af2f046089151171d09ee1be8e7e847709ec54395d304762a1c32e827b0672080c07886ad08ae1efc4e391cd02222cfa4e3d41b2d5a5194088856f17ea301c59e8be31362398c43247bf95ce1de43bb8adf28365d7c57e8b2d17fe505c85244578d5a1d1431c9579144108ee543827b2ba62a1c13d865d0672115c10189c70476292455b95e10f7e5c6259fcbe1180a16b45e047bf948e5ab40888a97167a304c58287bf136129263008dc50dbe33cc69496a484772a1c32e827b01e2292455b8ae722ce08ec074875d11ae219c57ed0632f0e506a55bcbd70671292654386011b8a1b7c5244a8784f60ce402292e100122a1ca85841f28de29dc22c853909212a1e13d833900124b840229031150e51bc22c9318950f09ec32e833902021d1410d8f9b147529de970925b07ba4a9c1ef4a5594be37fa524cdc106fa2fca515c6df1af128863728745167d2866a5797d493e7082450c8edd04ee27ca50ccb3715aa2d1c59249f3935e2f845818b8f00ca044c6b749b798162f6457d89b7045a044c71f46cb8d9627ca503cbb10ef22adca344a0390ea27ce3bc88ab950e29dc5248a2114a921d6074875d11ae225410493e1258a2ff23d7c87517d62cc40ab89a48d9708249f08e3b258a2bf22dec5cd0b7a29da254c4a90b9a16f450c44a981d21d7446b88af230a3b5c3bc8a2b140627a49598a1e84f7197413d833712b65a44b6b84a9087239d43268dc1029919367908ef52bf6091c8038f4689531b2c32e827b066e19347f687451d7e382c254845926ca5b5c4ad80452d220da420f8ad92966135c27084911fa2401c1f083a720b2005c100862f230a381454b96b1149e2a4c3d78a5c8c9b5b5c19b969106d2193445584391dea39d44f98929232208240a649f3887235ec0d648ab92b6011419b8745140e107c45549b39c0e28ba455c5fb16c2339c2be46cb84f6197419b895b008a22ac365913f085a27cc89346cba5f22b64b7786eb0b7e3b0c365495ba7be090c1758db49157197403f827b2dae0cdcb48864d12b626cc50488ab125252d417b82091a0e401c77248abadae01fc4d9864d115624a24adc65d0c9a09ec03f96d7066e5a446e0947f14be22ae77a88ab1b623a541048fd11f9e02647658097019218740be949112b537feb6b8dfe9bfb0f6c4fc82431a0129b61048dfd19f9299653290db14d938a65278a9314ba23e44508a009bfb4f849e64d079a0e0824494c9291349341e71e81391a0d24a65f58b312de624a24d9c14d141627248ba8954915757ec9ef89b284f7197471488ab048210e419b969106d2391c14a8dfd2d62394c705827b0d5a46443bd8af518022cbc5178d3f045a09dc71f4e0ba44e4f0c7054e539a6e2cf213dd691087201fcb8c88ab048209ea1a2c77b180109ee78c8d8d07b652bc1ea900725260d1413d4e47866e4f5a714c65d066e011497c950b084647b43c18e292d6254cc694ccf31a5218d43778e2b948e1dec4ce8bd3165e21fc5f34e2980fe0cdcb4883691b822fcc9a0801f04820a54702c7770ef2418c5448af317fe2d1e089822d168d2fce52f8e049793285451f8a0b145e28e451a8d5514392eae2d68af4908321045178a1d0b5a28524c7c779144e280c5078bab21b51a5631894208cff16b44c7465d8cfe0cf45e48203008a1d1432e879528de5b5c09184391cea384c5f98ebf0d2a38625f9c42d224e3f44348c1291d95197633f8bf319ea38a419e8691008a1d1439e863b23da)) (q (ReplayFast.packedGroup 6 0x1904aa5464f88c20d1c32e97190f5e193c0cc86411175197603b81c9068e118402282290e8a18dca01834319e601fc39e83f91fb60cec19e94ef087211147008d8314fd1186114834700ee11842cc80e915be10e43bb874908621de4a0d906317f2152467c4599808a1d1431b83430d52014201fc739007d11861a3865d0b321bb4230465d808a01dca01807f068e18dc0e480e904521d1421c86b31d2a36c4709817f0d1d11863b783a7068e03a411486cb0eee1d242188f9d0f6a1d7446b88d5112a219c23088f3258a082432e48f397d2372c5da46cb868e03a411487770e4a10c47ce87b5142628cc4798cf888c303a44c289a3131a4f544d64347808a08a403b87450c7e1bfcb7e876f03a20f14122861d0f4e0d1c79f85e32e1e1bda1a3c28f24e24b2218bd65f121a5aa4c0f42458dfe18fc23042298452091403b8045062e12b43d78199068e193c32096b08c9f52d48c846418d4a082417b81d704750d1e5178a1d0b6e26ca114c077048a011418b84ad0b321bb43b6876f074e0f1c30e92e1088a0da4baf8a5f0e961664376947f01d205ac46b88d5112a206c26e830f068e08a4345862f0e72190c3208655296655022ccd75f14be1d2ca3f80e902d6235c45784dd0ef21ddc56f92bd151112ee3bb8b2c895b5bbc9088ad90dd612b491c8d40862f1d14211963f29ba1d9c6e8821b1c69091603b863f0dfe0914022876d0ede0f1c18b861d08c3111428d8b450d150c5e25d9532848b1b7c48690952c7e3f8a0b5d1670eb901de18b8077048a24a40b58ae315d62bfc57a8b050c9e2bec6aa85991f862b6a0b5c077062e091449486dd02d65ab4b6b84d711ee0c3c23086e926ca518c3d78599239a18ccb7186ef25c51186b6b84d70bb21184365456fa5ee46d45004561861e08b431a90ef11f21bbc40e891b0695091618b955d2ebe0c5c47b816b01d224a403b84dd28362b9c1b9830f048a1d74374936511ae23542b788670ac124a647b8045062e05ac03b86e7043a4d1c21c895b0d52586483389c30606240e1ea93b291ef0c5c0b58dc109ae28f451c89e513de287450a89550c6a0c3c2a4878910ca4baa479c54b142d22f631a88f90eee235c7ce81ac90ef15242d681fe8b232cdc5928b3b16622cbc58f8b150a9216b48a5431782d60c5c03b80912dae256c67a971904da16443dfcc010ef6304a2c8c22d1c32391218bc07702d6024452f975f15ce0c5ca3f8dc112b633d43bc85910eee2ffa2c8c0e906e61d7446d88a311ae18c411688f91c7239142c89062862f33d44ad80e90ef25d7418b89e88d2b28e450e8a15108233ec50546798ef22b722dfc9e9160e2c420b5c0770cf205ac19896d70b7e135c34a87bf10ea21dc3278ae290ef3f0c230c30f239a506c3bd8a4718022f4c205846090eb50a45db47bf8d2a16fc26b80770cf205ac198826d1f861b2e187941b0bb21b2c6098be30856393a365c77b148e300467d8bd28bb317645fd46958dba16fe0b5955d2ebe16fc26e8ae700ee05ac33c83312dae506c7e182458eba235c433877728fe483c1228b730c62398233fc777175919e60b5807706625b5c36586dd0f5e1a542cc88410cf219fc4ce46798d2a193c8e684d728c61efc45094e90ef630045e98631045a4c2c2c486788c9f2eac57545998dba1a54a31864f06d22e6c13684d7061e16646038c011a7218c4101878920fa0cfa327cb9b0f7e2074450826d09ae5b5ca7488750b3316643bd8be28b33135ca7481570c0a4c2ca7c86310c9e16646094875861e28bc6008bd3045a18c433c834b0b2a4c2a3dfc4d710f634d431888f915d62bbc8558af48d2b135ca318bbd175e261c5718b9d0d2a2e9236ecd9d165d1b2e0b5955d00ee05ac19896d709ba51fc8b3856e8b7f0dcc6e0456f95ce1d7446b941b0ade266431885bf11f225a22dfc54b0a9226222b7cae70eba235c43d8777282e15bc47c8af315da42ac574456f8c6253ea26ec77709b71de459644a98eee2c721fec75d0eee235c58e920f16250cc610e93d6862f2cac590822d2c8905ae03b86e32dde05aa126c339042e41320b5c077012205ac4ad96d7033208ec3bd824c84ab21dc80c424d97ce28bc4ce8af5180234fc0ab93b484771dec597416b80ee0244371816b12b65b5cbaf8faf0ef2374ca698a5f04f62b9c3ae88d711aa2254411881b04760c3c12696ab140a262a126c1570eee0e4c5ff8275245e080c49b423b965608b4790416b80ee51fc048c7e1012101de11d873b062e01dc022816b049a0ff4254833104a9135e26b8aeb0e9a2bfa26bc74f0ea22f7a12ac315052a1d1439d966308721ebc45d89b32322082412a8ed51dba09dc59b822d15a912a602285f726ca417c22bc4dd266a135c2464331847601dc022816b049a2b9c1fe87450e76598c18484390662115c254887506fa03a45738f0d0eba254c46b893b119654fc54844a995ce0df42544457a2ce115a198c439062e048c0748ae706d20cc43ae88d711aa225440d84570d9612a6074875d11ae219c44a88f688af03a457384390eba235c4338779141e287c6e5894e87fb48e46cc8a771fda02540498902849b0c5439c874512a2445499a84d509b612320b5c077047612a40b585bf0ade0c5414a87450e76598c18b8309024610e436e89b7100629b4104889b10da0934349845701e2) (q (ReplayFast.packedGroup 6 0xccc89191e285ff18c42a58f4085532c5459b8b1f16522cc43298b3a84f718d42a5849b0e9e1b12120ca3f141628bc5128a1d20a228f2114c61b121641020eacc07180a2a2c3208a2e821f1d3c116869324564f8207ad29b05cd01de03b804501ea111c087940322c24e8c0ea970b01d21aa417f41d580ee011407a8447021e45849d1815328062344260874508c209ec17f844914c60904198861b19ee5ac415484db045219044ac8a751506241c0ea44db92aa19044af42298452285213dd75f021e01dc022916127461d2c3bc877728361a3c13d89ed0eba1e2c27c446180ee011408791612746137411d82fe8663111c37f86e1212a39ec4df42a98dd2498c922807321820b9a0a9c3c52c61044652c8a5314ae29442a58cf881eb01dc08782a9008a458407a96d7119e054c101821d01d20bfc08896b081eb01dc022810f22c20aa426d807712b6043c15481c9008a458407a42a991de143207ac77701e9050631985c881eb03d4230814114fe0aa4114ca2f0b8608a2154c331045a0aa47444141930e2b8c50a8141174903d659b89ef15aa25d45978b1f045a076407a83711e2237a474e83371fa237f226dc2ff086227b40d688d710ce136c34784f98ef2372c5f244db8ef22eb21a2c54b061e4b92198c4db15e908a65178a2503b240ca0a9c045021e108403b863906621e0c3d092390ac9043e02280770452043c0a9834509f20bfc2a186a98d1611243529710889311244d244f991a2111c2ad86110ee25bf4b4185ab078e13e22a1c07703920d141148153008a043c223823b0e8a1aa4b8596652d623d0c2a146a9868a08a40a98077008a043c223823b11a2589425b85a92d621b2c3548995130e1e3c4d246a98d521122365cb830b862dc2354c77b175e1e3c5f34543885a150a2d4c63f1ef9150e2a18995130e1aa44d245438e8a1dec2248baf17062f9c6dd8bf102ae03d431f86b31b8d11265fd8beb223e2eda1a2c04500ee043c22383452e1603a21a2c22902a61ddc4f687250f6909063b894050b520f1c7fe811e82a701dc08788d1008a111c1148ce312ca559491a8daf0c361d9c00d879505ce498c160972d2b25043e11496d7021e09040a98bc3136203d4224415380ee08a4120895b021e5b5cb8886dd068a18442868771078e054c8c34345839211841a2896d15ea2b8c26dd11f15dd11865f78bbd1356447c6004345861e1d3c1168e89055226544c389a5167225fa120c10f04525b5c03b87450aa62aacb3181c90482304c5fa8b05167a26c451f8141845a0502120c0771556072408787450aa6598c11496d704821b7447983452dae08b47448a7f0553055c1274241839227bc4aa8a0b145e28940ec852b02ae3a0c74981c3217d043e11496d700ee043c3bb89ed2ebe5b5c3a587b482a7469c08f801b0a85043e2a98aab0eee043cbaf8dc129f608f43a29663045a3c6c3bc8adf17ca126c5c0410f955601140e487771b8210c43a285532cc645ac120815315ae481420196272a6a3b0c077810f09b65d7c3a594fb061e08b4744834b2b5e207444a8e3082a701142a987451a5e40c40808a230af6125c0a9843f1c6d09066e286e3008a154c3a2920322fe040456b96271476054a114c04500ee1b2c15482410452118428682e70c020724b4b87af105622ec6098c1517ea2a5c5828b3d136208b40ab8e84917722ec479c77b15e922ee41588778ef630146008b8317ce15be24d856e905728e44f289ef147a2854512845113921d3c31a854b0d891ebe03b80450d960aa411484610a1a1804b4b87038eee0a8e151874b0ef22b7ca0d8a8917fe2cb45f28f3d17011b2e10d8229259114362ad86112ec61dc4177870d20d21474b8944618e8a1b7c31c8dc50c02156c308873d0ee20c541cb8542845301143a28553240e0404a8c87028283055c74440918932453203bc50d0282024411480770e8a5c147e185dd2e320e44b568461239a303c5828d7f17c51186b5685d90d4a506c3bd8af517a636ec18787510fad0e465928b2f163e2cc43458b3b10ee2c520a0c22900ee118404880450d960502048c0770452143404886dd28c65c143d781992d5a18cc1c88bf5160a26c45f18c070ea250821c8d46303325ab4319824f0ef6267457a8bd302ae0c3c3a8872f261620ac30194ab0721066637186ff21fe5bf43b7851b2e2d024628680770452118404888bb0f5e3ebcb588199049e29fc319877b1c562bd45e986ed0ea215343b68603261522ee28686dc8d531e3c4bf468b93de2cf43528b308a1b1aa4aae807704525c14345850d1f861aa407487498eee1d243dac7791b825d7ca0d8bf9160e2e02345c74500ee08a428685dd8dc61bfc87f85dd0ed1143603b82292e0a1aa4345955d0eee14343a4975f01d2370456f941b06e6505c67c468b845201dc31f86e30dfe1b5cb5491170d1611143b697170edd1aa61148077012211843548141008a1aa4365c2170d77488c52d921082835bbc2aa8faf0e8a484468f93410666050418286ba8d531184327465d8b9a5712327ca5f0b3303a4a3f87770e9205ac3bc8adf2ebe418c46b8b2d17ca18cc6c044618c7e1b8c37f86d7068f5aa437b4229845210e4114834708c201dc32785992e32334c2ec96b10cba394c5a593f08cbb190478c464f845211841a3865d0f5e5c643278b3f239a) (ReplayFast.packedGroup 6 0x1b1cb3d8bc8822303f403b80810bf237140b192ab0dbe3eb407d811f08725c6436e811102822c1434c8afe828305046088c1317be044c549827705ee3944af78e4882831a64116891b1a6e5aa4721411188725c6436e811106d2492400f82951ca60dc44794111828208bc0a0941b09ae5ab43bd8c1302222f8a0a0c4d715ea30045d78c0517a604462a4856081fb03f403b80810bf23714b6b86eb0d8e2b9cb3d84390eee1ed207ec077255602042fc8dc50dbe03ec26e877708621de457380e917a22bcc5d68bff1806152445e40fbacd6184468b4081822201dc3a280810bfe4e0cbbe911501f6050407e946303aa1a2c2ec821d046e18ccb8c86a5180e2c140ff8be283ab518c2ec86dd2d5a18ccb8c8205258e19040ea889317ea2c145f18871203108165278a8b150629ec0ffc30f040903f60a988d101fa05ae67b927681fb23740f08071266603f49d840fb822201dc3a280812efa17fc88a93832dae09c42ec86dd01f65ab4319971902d62a5c5fa8b0518260bec963416b8c661904541854b0f7503ee50a8a75178619045e0408180ee05ac08881ff0a7e020410b80fb041a176411b824114161a945c84241843a152c205849b048242d4603856d10d6219442a902d0996188c2ea424188161a9451785c329aa22fa11bca3d0d4a305210ecbf50d4a2892106ca152e562eda07dc53f283603ec52342058ea2095207dc5d929d208143c7934b17e1020603b811102d607fc29f80812dae03ea102c78f2ea103ee10282a901f62e3456d8b7b17222dc45c78b850dde0d1207dc5d905520bc407d878f2d5903ee5718bc3177a15bc5e04081853201140bc8745064a159c08185fd2406462cb1c938b06d25b5c2019627082a09044a196a10bb2080c9ed82b705760084040865919ba333c069889d00561fbc07d87b30f3e019c02580ad04e507fe022820d00ee05ac371918b03fe0444b6b82050dba08745c68adb16f62dc45c38631061e1d3c2a583710e5e232c3c6827a843b044403b816b0dc6462c0ff96d70dba0814a74821d0bb2102c3df86e323164d9c449889b1036227c43693af087245ac6a6836908c2170c57a421d822201dc0b586e323162ebc3bd8bc2840b27944f78a0b142a289451a82ff147107feb828a2b043905ae088807702d6081411b826d139229a453a8a83152a2564547854b03fe1a9454b426d846e081403b816b022209b21fcc99318190bee3a7830f0a964182178cbeb15de2fbc5d28be706e2170c907881d04f72284230426dae3209b460a90b5181e10ac104847284db17643bd81d4846f04447918077008a04440b58205046e1d1431b834303a254a4669826d182a42d45c88b3d17ea09dc24d8f3084db0114088807702d6081411b863703a21d141a1952904da1c24669971105ee08ec3bd8b8317ce301424d82771e4a1c649498f2e84db334c791827b182a2e4459e826d17e909ee36e94e90ef62e0c602826d893609dc799423784da20ac79186dd29d221dc60a8bc3182609ec5c8420580ee05ac0888045046e08341024237808a3c049eb84171bb62832102c20504d908362a182fa840b5c64b6b8205061e53a42ec820d14d229d44ac8d0b1525083618782092836152c52393dd081611343a79746840b2c5458f8b2916622974b3b951a834348fc11b812282d7040c2fe92ab07f201ee751807b012605dca9c4111a2ce0444baf414184e201da088c1a10e8a01dc0a085ff222a4e0cbbe84c1008a0bc40b58dc102222b7c1fe8633061e1d2c074845b035a06cc46b88d5041208341028895115e23e440d930723b65a542a2877914f904466e0874b15be0ff40748111041206ca178c1a100ee05049c187450bfe4454bbe82711b820bc41fe874b01d206b446b88db11aa2254451881b08c2506c56f8633258e518447c42f19b821d2c1fe80e9035a044446b8209112a06cc9178b3284e3011408182f0834301dc0a0938328fd05ae9ba87452efa4e0c2ff8045020658f4b1c841f07f2160c75184e10ab206841eb8e010e121dba0a0d1670ef25d7c0b5827100ee085c27c854328fe0ff43a580e9035a112446b830f2836483c5bb814116fd150e022844711a216a4b1284b689f301dc138816b042e011421c82fb0b31085e02281032c7a17f48c582fb0dd64e2c8f88415042e48ea17dc6ff2dfa1dbc122971682d70bec1388dc122ce05acbaf44db8ef62b820b5c16b07fb1ddc4f6416b8e9628c40b588db11aa228c40d947f07fa11843bc8ba921b62df2230cd4b2a0630e21fec74b14620ff2224c74b0b7e2c6217dc27105f601da1fcc79525f10bee022963906d2462c2fe810324060bec371864e85f728c45738777298205ac46b88d5112a206c4388dc105f622ac5268a81203229e217dc77928fe46f45ff4271808a01dc3a282712e0a18dc9558f49068603a439e83f924920da40e886ed0eee27b40d688d711aa219c457887105f60dce198877915be2e0495b8be485f72c9c58e8ad3165a1d5480c833d0aca2c8a0e8c76d29b61dbc34181d12b0909c6022807721da09c403b92ab0e0509c603b92ab1b82137417d877713da09c2198c779151109c6a7d877917ca2bcc1168373061e1a743a386df035a235c46d88d510ce1fb440d87ad20720d2c101812b04e10bee03b92ab2835087631c80451cd20bec10e96890f06)))) (q (q (ReplayFast.packedGroup 6 0x62eb7e85e31e7d059637f965e829b0f4ca91414187a6045c1b3413ba0ce401c160413381263aba06cca890ef22a5a009c8ff033d002e0098e3300260c4c00587e301b629ac06c874502660a141408e810fca46242d5861919ee0ef4931948e8267002c06d801306261d141de809b12ee1dba005c0d90026036c1898a6b0e8a002c02291a320160ef49fc8db91aa607c40b2876f0c3233dc9479289291e525c94997d50b36123a06dc0d90026036c091c61127f1036e0098e3301b6004c06c83132c961f7480540db81b6004c189920b051203643a2804520160ef4b7d891d02e23e843f98d1082273d144ea918113f50446aaf85a281b3004c18980d9077a595453592c281b3004c08980d91f86044418991a31f860ef4aed800b05560f847f78e008227004c18991a3077a036c08982b305560f843a287690626468c1408289077a402c09186011fde35440b685df252a4bba091d7212dde4b0a089c01300160c4c8d180db050a402c02281110d76517a088c31320160f3c3ee410f80ca2a5a07ec955141601944e440fb8eee2e0206dc01301b30ef45ae40818dee28c203bd3a7258901261cf8d5f0ee1004e040804900264c54477861100ee514c022876d088e278206ac41b2dd5004e02480811f86004c03b804901021d1402286ad080203643ca812301b60cdc004903d01aa45c40f083a481b7011420092390d5a1e54022840102a61d1419d80db17163f9471b920d251e125a06dc15301aa1c2407d877124ee0f5c6de40d980ee0204009804501b6012435684ad0872334c200845b02a613043a296070dea222c74083330e7a080406a87090d0203ec93b80d90bd2237207dc6170bca46e206ccb4b0bf217443b885ef07aa06446c680d901d2129c54b86a5151d036673a8f851f12369c7c840d58eda1dbc30a85e511ba496a009c04901023f0c06d8077009202043568cf52dae004c06a8103066e10e40048d1281ab1ab4b6b946f008a116c2fc8dc5098217443a292110872115c73a8f8901aa45dc06c85e52271036646e81a509d2544a06acf910eda602c6d38f8480633f948c7401380ee020402480db008a1ab4b6b8cf50bf2371400981030872115c018873b066647140c58132806301dc19c804901021ab4b6b874501b633d40098103087239d426085d102f23e24018861519a63cdca418f851fd6213c3e180d50e6e010c2f282011d2a090c17590c901b103561b48ef502061d148e29663032219346d8829f136900c6ab6873700861dd43b6968f0401004e35696d70bf2371426085d1067e0cf4908831503f22ab421c919d1e423cdc77a805f03d603ec30a80131f1213842f381a48027384c0188e7501aa03f47c28459226a0f9c7bd801310a23e9c35b91451f1503f61f6925f1fd503ee39d876d2ada47443b840db809202043a28ebe80971c1c38280a48093020403b804901b603ec02480db009601dc04085f91f5a011407e843902260e4409d810f024604443848141041a068435296f30299068660a8c0f160a35dc5f1414d8d4a2fec5c3852b1cde4a4c2a08e5103c2032412f97912cba4d6a0a0c11300ee02042fc804901b63eb402280fd0872048c02581ff1c2e39d209dc9e5141628d450e8a15147a0c3c2058d6c8227012406d80e900ee02042fc8fad008a03f421c804b0e91043e03b80810092036c7d68123009617e4b6b804501fa10e473a8111021e385c0ff41118bf21d143b6876f0c2e18541e28d4d24c6496c1eb806f1bb25e44b2e85e502a1043e022968f1b82043c7a3830517b646b4ace410f9e4217e43a282f3048e094409d8ef51a8e0aec19b8fd1267103f6081938b082a5a8401040db80ee02043a286e326a1012e03b80810bf25a5c024c08100ee012402586112dfa03ea025c08100ee012c06d85f9242d036e02486ff0c7e1a1437f876d02a61d145a285e30f89012e03b80810bf2068402487450c6e4aac02580db01fa10e4022816302a60d0c66980510e7a394c10d85471596100c11d810f2d5a04445348a75151629eca688a4f061e1d4408992dd0d7a3922088c2f704ee3c9c76e94af2faa099468e410f80ee02042fc81a100924aac02580db19a610e47298e750ef634fa07ec0db0092012c03b92ab010217e40d089ef139228740a68a15147a16cc13b8cd31c91036e024804b00ee4aac31b80810bf206843a280e9008a0d0c66980510e7a007c10d854724922b2c19e8369080603c421c8e751e6e06b446b88670ae212a406d84db15b9036e585827713bd012e37f8316809301dc04080fd022205040ea80fb2cf610e42c8804907f2012c57d869315fd012e26b830f0096302c9e68bdf2a9e2ef2025c3710d2608b431a82168093012456d8ae315f62c0c8748aea8093135c18780491822302c9e68bdf0fae2ef2024c371061e135c11682050c6a085c4018635045a0dc4187827714da1fac104810f1126012c02481d703da206c456878905ea352c1a591d301b60eac1bc4217976e2f64b7985491c3508165c78c0d17c233ec5e041ff975e2fec6028bd31b7641da0eac11101fa01dc04085f91b8a1b1cb6b81a12cf610e470f4141822203f403b80810bf201144f289ef139228e451a830f0e9e050407d8a3d0d2a09dc0818e2708065334b13815512860e4c1018825112e33f20a0c0fd022201dc04085f91b8a) (q (ReplayFast.packedGroup 6 0x6749eb82e500fa4f8c171809b0e824c0c1e18255048254b4183863703c203044978369035a235c1ba81330452560c084819e86eb219c3a98215267203c457e43298bfa0f541ed81a3034e03fc2b142e580fa4f5c0ce83290c6e0dd4373830506060b9403c82c30536532c14b93e326060f24945429b8dce0b0c31b82e50e82107414d9619253615dc3b44375865218dc03e93d7033a1d040ea95ef05260dd4ae694dc86eb01f4194819d27ae24d43a0863703aa57bc12a824103d10d16abc810a865301f49eb819d053f0f0c9f182e327650a56a1b8367056e085444041e9821a3cdc77a8db11c260a7c4ab407d83d201f414a819c855318dc3a095cd01460a4a14ac3c329ea054c1f0948f03be02920f4c19d00fa18dc9eb874103d21b9c15f82c505ca01e414a841d242654cc984813326050a6e1429530852b532c21382a907e650920f4c19d07860f740ce807d0c6e4f5c3a081d519a60a4ca7a83c303d209541208369035a235c82195cd0cd60a543b383e11c02154c8f28583061203c419494ea852b0d1471341e9833a5d6c3a0819d27ae01f431b81d506d20f0c66983e110861ddc0f44293863633fa051d0590efa0a541498fa9282607f4051947506ce167c89041d586320edc91894372a7a1df4af6888106cd01f614d807d1c2a01f414d85fd27ae06743a0809b07864f8c9d9876919a60bb41a9841d242607521a9c6670e6e085eb1196e683ab1d0432d81d480fb4f5c0ce821727ae067412083c327c64ecc04a82ed05d201f402a80171a022c020b6c319076e50dc138940b02da2f5217ec55305fa480a19ed3ef286d0bf6a3e961302090a6e17e9499067a4f5c17e809b033a0954120853b1dea3d1c7c583532b921d9c1ba82951e6e0a6c1c986670f6e11749b64393a01e042402b86b72bc653321a9cf471dea57241ba82951e6e0a6c1a986671ef61cdc31d8d8b2b760d547c48f210986091c4dc43538ece1d048078eb30cb6015c35b94cd06a60d3c08e95ed0ac50dd600d94cb0f090bf69eb819d05fa085e3738217057d0cfe1db95c6842f085c19f4349a86e09c4a58433f8dce486c154433daeb6067217ec255048204347a38e13094a255c17b8dc0842b184498141e984aa0434120864b1b1a255c0008de11bda37cc01681e9059202b417e8809100e1f6c3ce821500ce0cec19f4217a4620a1437386f9076e0c643a089e7042e0ada19cc2c50f8e0f92139c3c3125d06760ce825504e60dec54c427386ea0676baf8dc10672067413985fd05465e0c52f42a38eee0cf2139c339033a0e441208e15072611220cec77727ae0a8c0ce82730dce0e4418582410ea612749bc941b0e9617046018be517fe126c2a5822d0c6a43bca86917c866323440b5419d8eee0ce49eb82730dce1d041c882a304821d2c3ae88d51036235c433830b06621da4226840305ca1cdc39c863d0c6e0b9cb0c82bf032a06748f6830301de0d249d9444d8ea61de4a0d93af17c90cc6198840305ca1ce431b91d6866309043a5875d11ae22bc43d886706620ef49af8bbf1746126ca5294b886632da45bc42a384e62f3419c42738eee11349eb8273072209043a9833105460e4c103877915be12747ce8be5165a234424d94dd04ee334c9938eda889b4f5c1c88339048211241c98777162e3e72224c777066109ce13983388863108ca6e4339867209544e5837d06710cfe3bc8a6e867703e498293ff0eb90ce619c825504821ddc19d8ae1153a25ac07c87251b0a1d7446b904310ce0cfa19dc3390ea60ceca0d442b8c6a555220dc6e726f10cee3bb93d706720954120868f2d261d4cb4580f90ef2205440b8a2d1702300c3ff87cd10da0cec57e940708362a24032820723d20a9c0aa827729462cb220dc7410dce1da4a9086010246143219cc25505f65d7c6e083390846488ca6e878304aa09043a087530ef21ddc56f8ac117fe2e045f2822d0c6a126c20d8a890dce0b94ae887372cc60e1c784441b845a0c2c103867710221bb49748d6a8803031c16243f9870e0f921a4c3a706910ce619c86e72dde1ddc3bc8b570b9e1b9c5f28b8104820fe435c849b2ba23e221fcd3d718050eae68d881487271d2cafc945c87231de412a94ba8673459c6e0825504821de43bb868f0e4a5d7c5ab8b8115822a24032945d0616081c40a8819208a1ffc42a88df17a20a9c3ae831704ea2f941c88339099d0e4624c849b229a2b7a1bcceed1a5a097479d434b8dce0b121a2d47d26810d0e1de83e11fde5c848e1433fa59a0ca49fe8ae0867b173c6ea433baebe0dbc0d688d70d1e410c1b787532d16506a19cc47109990cce30895ed27f20c8a18bc5f502464202187d59f1e563bb43f88f3a85ff012c48642fb8ef21ddcbaf836f15810bc6073873c85d7157cab5873c84f709ec49b42b7a8160e7a154d61904f757fc14b4273a7ae026a138d2a129e109b6a5383d5073909563a9800a84834f5c074423b9ce6578cbe480a1097217ba11bc0932a09002e463800a843b0ecc2488f44802748c41e580130402525a10dd085006107e631f87cf03f1085e8f680508413571c16e86d2840b41a41d94201aafe2e641b341d583aa1cf20ffd20d092907e631f818b0e79044e2168497022507b63a2913883d71a944d841d7813e0f4c9d941d584023e6a0d2c5bd29690686217845d1e89) (ReplayFast.packedGroup 6 0xc2ca279715119a203c56f8bff10421bfc76086e30c7e1a24596437586ea2b4213dc27b2c3112b62058572894b03b41b48273094911363ad87772ebe2a242268bfe894b459c07644698afe5b0c2be446195be5ab222ec555114907f60fe8aac886f17d4aa1439186d6591a0a0c31d02810a4e32182928687191423443298aae3a7a154c5231c41075628d912a834317d484040b9817220ca089c3c31399020eba9808281db01f4040834305524c0c0ea811301da06842fe918b05720ca40ef9570865301f4040834305524f8c0ea811301da0c1494541a1855253d40ea807d01020d0c08980ed060a4f8c171875326060f0c9449279034103b69f186ff05c60f0c98180810ea6002c18386eb2c2e026c0f080cf0182031c8c58329026603b4a0a842d29c227ea076c1a70df6067c8ae8765063a03b416883668653462c10a935108723312089c2a927c60754a7a807d01020d0c3a98bdb022649e4371918b060a4f8c17183c329ea4c0c94481a199ee073c21c8e751d9604c48038d4682270aa4a7a81d527c62f6c3a9807d05c60f0c040834326060c1cb0b81e1019e0304063892f0722068421b811323163eac1944437834e067c8ae8765086e242c5cb83668227002ca0a811283430f0c98193e324620c64a1b82710d923ac41b3918b0b4212540d04391855201f4040834303aa4f8c1718307018e030406781e126061d4c10a85f92e964ce40d1816712160e443a18b971b822d3c7b4864c8723002c08441d580fa02041a182a90786523c98193e307c2077c47894f50096029417681d5057a419c22c41d5a7c61bb404086eb231607541e182151f5a4d4439a89cc855301f40408343055211241de845d07b2118425684a507aa1dac1e381791ec63ab49318351036213ec7ae83910c4a48742c38d330c1512b61ea83050ed60f1c0bc85d124b60d4427d8f631d5a3d740d886251a76487222ec461055201f404083430ea6002c22e870909530e1c6a644a78ea61276005838688c301f40408343055211241de8461093a0f6425283c724c642a41c844a58bfa462c15c84a50345127603e808106860aa422483bd08c2129c92d849d08ba234432744a783c24edc0378767255212960d380df2bad12763a9800b0dc64edc162925b0eda146c36a8731210e0fe2230c44905521184182876d0c2a496a230c07d01020d0c2fc8449077a0f14154876d0c2a496c9db8dd900de1d8c485815088bb1d4c00584491aae37041c38ee088931d4c224439181020e4222ccd011b8111260058387125d0e463a987770e4a3e743da42a98ea601f4040800b070e0aa2040c753000603a4b6b80810dfe18fcb54876f03161b5c3b1970e86870e446e04295a9ea4c0c9f183c32e9248c418c943707920a044829263068654b4162876305a20a521c8c45927c61174224849d0722082c3bb8779165a0c3446692ed08c11276a7a930327c60f0cba49231063250dc1e49263050223c4482834307c254b406282c50ec60b4468044738b8a0cea238c9450ee111763a9800b089211649f1845d29d6370410587770ef22a24596830d2a6e2334230cadf0dfe2ffa22ec07d08b24c0c9f18753001648c4a1b87e72aa2320a22cc449072237043a9820b08b20e9c1de87770ef21a3c5c08b2d11a64234201840b02ae506c9118be488b3082c3bb87792ebe5c541858adf119a4e145ff445786160c344ec444d841e4f62224c07d28fd0e4e3a98375801642ea1b9c5cd179d08ce14482330742590428e8e9686af0d5c350955686af27043578a8c86a74b449b542fd990632441258c3485df0bbc1f042e5aeea4c7a154d5511ddd0a7e2dc85b116110a6e20e92131f5a47b4a994255826623c2120c11b13d508ee18c94b1073d07a60578356833b1e0cad8822882db1524b24407d833a09549eb807d02da07a431b94dd26f25c0c04d823b20b20a4c20b874124261d5c8f1423b8ece105c31b87412506484c7328757299a25e48f18e5f047608e41b341e980fa07a40b6842306a507a60ce83c303d24f5c1208303276509060f486e702da1d04162908707c107a60ce83c327ae067414f816d27ae067412a930329ea0f741f081c506d207a430e8fad2f92569418487790eee19fc5e8944b158107a60ce93e30dda4f5c0b68241042a07561fe809b035a235c45787790eee0dcc596416d833a0f0c03e816d084653749eb819d27c653d46f893b282db0ff49eb819d04aa09043a0816d0c6e5c0c03f81d519a607a20b6d3d7033a095412093e329ea1d4c5ed870d13f20f8c1b480a38eee1de4347941b06762b0203ec19d0ea601f405194c51ed217f44f1920301fe08a2051c19d29ea4f8c03e93d70ea653140518bdb02da0c1403c829a82db53d49f18bdb0c6e4c0c3a0961703aa334c0b682930c3a57342a985ca814706741e180a30dce0b143e383e081471d4c0ce93d700fa531412a80a2845310747a7416da14e484491183f12681028e7b480a30aa605b431b82a90b9505b62a982fd0ece1994b04961323d9028e18c92bf2c4205b203ed3d7033a1d0403e82e507864f8c17182291c2a54b41839617013618dc05180c1125e0a4c19495cd0aaa4cba114c19d27ae01f49f1930305c60b943a0875304521b9c182866b00aa532c8078eb306ea58648438cf72f922f721bad4f5286e0584480929c8453))) (q (ReplayFast.packedGroup 6 0xd94bb04013802638b427a800300265d24206822701da091c6419114848f13d42069749044e03b4009911509ea000c918828d06325c1c2c8828b2e9250dc1db83411952324434a82d7075e20b48489399048e0bf450c8ca4875f000c1db8ca907120d041d744f5ae0e5d2481f84f50e8a1d04b6b8569844e320c0c9c1932db113d691883b71e72004c3b44409819e13d20c9c685146e547c52240138eca5d24009974b0679004e1db94372e921a740c9818f2cde0f84a5780130eca23ec2b44013876e50dc34e818f07c248c41459749060e1d9c3b294af11f64a4c8c5903f032659bc146840d044e03b42049707286e064c1db818f07c2031ca5781950eca0c642c880131a051a76ba4876506791a56b0b93ec86cb18e41bf966d11fa0d92342ca35146e2a3a228c0ed08a119fe06a807c8cf340ec84e4677a10e3efa32ec0192765196e07981d92c51006600c847084df1a6417b822d04de51721a4c3190691196617b864e8ca74f4c03e464f840e3722326c21900411916090924b023d19060f98ab28c4701141c3461d8e7a3f94075924c848f0b2c12393988c17031c1f145efab2a4bf2115c3bd045611c22f4c4230f05179637293e88bab2804b8e92cc8b9b111c511459b8b363f921c5c4c91f8a0e2a2e5c0ad22b5172627e84c311c5171604c812489ab1354aa645bfab9e36cc2df8d97027e33a22dfcdb319ae33622dec4772a122302200d067080201522dcd47d020a484ca3845b380fa1094b7545b191920f922d5d5e325964aa22d4cea11d8e3b3c38b8ea48b330a1414945458a8a28fa02cc0591181164695095bd0739155e2ab83de8af30f642b94577a4360082120d213048200822a1c6e70c7a0864334437d86fa150a2b9d4892b2515c67f284128adf5314861810d1c1d15a66e1942c8703163c11c84470e8221a41c091e2861f0c74187437d86f60df22a1c543145d11760f795ac84c318e4a99845d242508fe11f8f5f2da5096e12d82608acb510c00541eb83d625522b1d021031115860aa90ce8abf29d407c895e8aaf43841ee454586ee2b3a2a1c377158514fe37f909484cf00047c682a11bd509866ee826719b5096e12d826119bd1436371850d13e2080c16282bf00c609d40c487c922911436407881710421f348a4818904ea018c8654409a98a102421784af0a763dda283c31d2c2113eea3e8b4c897b4c7c25e44eda9ea3bea04ed57501390f061e0957a89c32b0c9b78ab4895f15e460396bd16d5104e94d893686fb0df44e7440d86d209ca1bcc31b0036406c0894373844e12921a3c5fd2406111c6ac868704720692187c55f21cd08ce1be837b13a508165a1939b0d0d06ce39a977c834b2fdc937418da15a3dfa0bbc753001600fa06dc4af08261914a80403fa9ce00fa040c329247500fe17d808101b617fc2708743199a1d4c0bb803f22d254ea01fc08102ee07840ef84e10e86036c54d864b078a496c01f8cf720d208ccac0403f810205dc0f084e10e86036c6a9925b153641641ec83d7078a077c09281a5035a235c44a81b322e258740e8876d0a3e00fc43084f10806107c32c930700aa080c1bc830e807f02040cb818d007e1a0a0d9c08102ee077c06d83c509c21d0c6a9864b0ea60f5c54d81a525e6483420f81e124b607440d984f083a3118ca5f41b38102138406d81770bfe462c0cb84ed0b0905de0e8808109c21d0c06d8d53153617fc1e283c703660d1c8b08f4502ee23442e7925b237206b403888d7276222bc07880ff266659acbb184990dda53fc55f840d11ce1d2c52541778aa645848c583c7078a4c0410281772bae03fc9d842058bfe068c8dc84ed09d24c4c10241b381b602042708a9b0e86354c0d283c50ea6192c1c383e5060e01c49d880ff2aa206ca0d2c7530cba0dcc0d28f711ed505de2ff84ed201901d62ff86e9199a1cd427c90171f6201d456281a301be13ec0bb83e089f7575c3d3876b23f113e61de8a6b0ffa4fe4a4f876e89c30ff43a983871ec1136e92d876e881b2afc473910514b108ce08f80e704650d1e8258a408467234468841778ee21dbc0e582e321f605dc2f384f4845708cc8e541d18ea64e4a06dc0810ea6192c07680ab04063fe406d81d10e8617f48c582bb0dc606cc11181f503e6479452f41b38bfa06b40d988d7157e22549b9865901e2100c7138ea283a31d4c04080ed0c9602ac06d820329d61ddc3bc80fb2836239459640db877a54ec182830305561dc41d081cb19ee05a496140b5803e088a055c22701d9020605a82fb015603a435380811e8a543c37f863f0f4e1bfc31f81d0816b1d4c06d40ab8ea6036c04080b50e8617ec66680ab29d61ddc3bc975f1f462a2205ac0ab29d602d411587792e2a283c185874b0c665a2c19d8815101e22642b4878884575c54acd40b5a9d602ac4b486790c661d4c07c833b016a2772055c081068e1ba48c6834729d62b7c2268081053213043a987770ef25d7c347941b0e4a24cc596833b01f258bc7ce880f102e23bc816881b0f9a2f94516854b21ba055ca2093bf045606c42ed91e9081a141c055444d877a11c21a3c34715be2a6c0404347a9d602043a98adf0ef21a3ca0d86e1067611341a3971a89af20d487b40818c961d4c0058080899f00740b840fb8ef203ea040c08105f6129410194eb0ef21ddc113975f1b82) (q (ReplayFast.packedGroup 6 0x3bf40628d0f00b600f43758f0b0a0211f405380970126322c26084c9002a4c447828ef907e24c9c16484b90d7202e483f87f90f524c840db8e411d0e039432240b9853a0b2401e827d03ca493403b85cb036e06ec74380e51c8101de847875a80db016c01e86eb1e1611f403680b90d96343c06383f71df901b600286eb1e16140423e86cb1a1e031c77e82cd05923c0c77c813f10ba216c845884b0f3a01b478483ed098a5984402849f0b2a3a1c2e88e4107323b62036c6eb1e16029c04a86d1002a493c76981f123ba057414c83990cf601b200ac4c1099246ac1f88f04800b00f43758f0b0a0211f40538f13002a3bf406580c71d32343c0028f0907da1314297838d10ba216c05d884b06c9001678980151dfa031c68780cb1d3200f423e86eb1e16024c03b838b11c22164441800512c604f42c386c68717005477e80cb1d3206c40638d0f0dd63c2c280847d014e025c378838b1e0a02ec42e88870a5e182426085d1264d02ee23e8093211610ec80e85871c8204f436340779d323c4c02d86eb1e1611f405c870f1e21005602d803d0dd63c2c280847d014e025c64582f3059e1c5c05d80b910ba216c42c8e99211e1e74448808f1a1a03140a381bb1e063a1c687859f1c82008c78480e50d92130426495e31e0a5bdc7f2924c801b0104783803d1e1e11f43758f0b018202fc77e8e99001a3c2403080151e260b3c38b80b8802b3c241f680bf1d32030477e80bd1a1e00f43758f0b1e1e140423e80a70dda01dc7828015098201c4275852f071a216c16682c910963c0c77c960f232a3a1a03bc50100521724261913110ba216c1c68d7304ba20ec42582c9082201dc7f340159e12018405f8e9901823bf401e86eb1e1611f400a8ef9059202e41fbc71d1e21005678480c11dfa02f4687847d0dd63c2c04a8015028e0ac40f8807f23ba4f1c7888df5285a1c744fe84172be1051e6878d21028e3b4a00ac3ed0dd63c2c280847d012e024c04a8c8b0f2220f486984350cda161c2ca870d1c821b3c739400d817e3a640d880c11dfa00f43758f0b0a0211f4053800d0f221e64847883d10c6456c00a852f01763be41f384c123563c4a006c0c11dfa1bac785850108fa0034362401588fa1bac78580c11dfa02ec7898501014e14bc2609311017e3a640d880bd1a1e025c64588c30cda4f3c77c9005111218242e895c30e79003605f8e99017a00f43758f0b0a0211f4053885d10b2422c1fb80151a1a00344b18e87086a137e2c395e287ef030477e809719160b3c1648f131df21b441fb931f09710fde0608efd05923be41678f13017a343c37584df1e1501063758f0b1e1e14043aa80411e120fdc35e8d95017a03046878efd059e0b2409f8f131df221748d5908f09bf01cc26f8d5b1e0a34840ed46bd9e1e1bac78585010d7a1e94431813f0b891af6787875500823c241fb86bd1a1e031c0628efd1d320b3c1648f131df246ac36884c12002493c49f85f71da63794b7481f100411af60208f090dd63c2c28086bd1dfa032c36946bd87ee11f416782c9027e3c4c77c885d2356423c2608f7f05ea20ba33dc17d1d0d01063758f0b0a021d5c42e885b211e212c3ce80410b8b3bf406580c70b89174e3658d0e808311f43758f0b19160b3416782c91e063c4c77c80411b2a13149278ed303e2174c782875b1a1e031433d86bd1d31174e7d391470ba2174c0bc87a31d0d19ee04b83ef090e0084229867b2af11d6e6d18f7e80833be43758f0b191602f405f8d0f1d323c446b0813d12c63b4c6f282b100811d5e23e86eb1e16029c29784c51b2a03043628efc8eab00e43a5cd950e9302f405f85c58da6343a09fc47d0dd61b1478540398dd63c2c787850108fa029c02d813f1c8200e40dd88910f622164446852f098213147848fc10ba2181c2c5c58b1e1904fe3758f0b1e1e140423e80a7012e025409f8e99018a214c6878efd0046171402787990e5f218c362d7bb1e2117163628d0e8b3f343c01180371dfa016c3758f0b0a0211f40538095098a07a4297913105320a7442c8d211df2343404792711d0e0e64781413f80b61bac7858f0f0a0204fc2c3859f002a00dc68785c51e223f2c00189388b3f11f43758f0b014e216429784c9098a3c147848fe31e1a121c0a48d0e827f3c3c0d8805b0dd63c2c280847d014e04fc448954910b2174429784c1098a1cba09fc47d0dd6322c01b8d0f018e24642438f0d11ea249409f8ee110d210fc2cf8de51fca0904b53447d8dd63c2c786847d1e211d1e6f287031e111cbe7e08f088e0705e40be8e8701be4ea237acd5b1df11bce73b8e408dd7032468780cd0da73a64365c1491e191b260358069053a05e493f8ef88d8f39dc6f246c59b463bf235ec93f1bc91aee74c8d0f12c604f48328de4816f35d405b46af98b61da2356d2d1213500fe206803f124101d603a8ccd03c2077c398804b0f4d1aa639887a68d4f382469e92f48d3b0e1c2ab469586062034b0c4685a7ce2b3a23fc47f2261179e909835e8b2317fc3a08ccc8ac703cc80481d90ac50eae17b945d040e0eaa2afc38718e5024613a80910bb513d618c84f888ef25840bb90c2870b0e1423b43af8bce59fa133c26716c90d9637984a085fb2c1401f8af8851b47b4bb9428b8026026a123c55f1489004e918828d06325c1c2c8801306fe) (ReplayFast.packedGroup 6 0xb4c155824880d30c0c00a8e990532465c3cd8f030072322c0ef926300d20b4c16d82af1e261da491992530a3a063c6f28f0f1e12035c74340699e0602bc02d80151d320014448808f037206d47878e411d0e146c072891d2bc6375c5ad83192c05011e00a8e9907b23c0c01c8d0f006e02bc02d8005008e05e48a3879b106a0c1cb0b82c705ba0b8c448808f1df23c4c0dc81b51e1e0ed47208e871e120394306891c808f005474c961721c101060068d0f1dfa365403b84c90f3e213442e882f249e3fdc14c829d1da63c4c77c81f11ab60ba41488f090d72600a01cc5030a023c4c9298f0e802b00143658fcf1a1d00360028fce800f016c147815d05323c4c03382db0f0d00160498007002a3a640028d95017a343c0068179027a1aec6f283110b7100360028d9501823bf40068f0f002a3a643758f0b0c4a140423e80390e5e1f5201cc00d1e1e005474c86eb243a3c2a002c00d1e1e005474c86eb1e161894280847d014e00e4297885f0fa648740208de5002a3a64002809302f205f409f40398dd63c2c26480391e0901063758f0b001a3c3c00a8e990c4a140423e80a7005606040a38f05007244b40344039800a1bac7858097098213149938f08802b00546f280c5005f343c0a18f0c802b03140658005001a3c3c3ec8e87036e37d4003801503e6024c04a80972386365402d80c51a1e008c0658efd0dd63c2c0068f0f0a0211f47bf8d710f260b3416782c90f3a3c0c7898ef91b5a0e5414786d10532359c78440158126025404b91c31b2a016c0628d0f0046032c77e86eb1e160034787850108fa029c6908ed31efe35c41508793059e0b243ce8f131df2359c03580151e11001600385d1000a00bc74380391b2a05fc6f2800d278a05e439c8c8b0d6500e600680070e76174401785ed0bee1d9c9e285f31d0e00140bc80bf1d3205ec6f280e100fe042c19a831324720c5425a827a805f00140bc8007012603ac0b78319005e365405e80bf0d7500be2e28007000a05e4075809302de0e6c77c805f072e3c0c169800d1e1e06f4179829d005e343c0628e9903023b246f2402f8dd63c2c0068f0f0a02001c39c873b08fa029c6458047006e008cc0790f91fea348478484c90c3a3c12002c6eb1e160034787804100da3a6406580c5005e36540068f0f02b6022401c859f1e0e0014784415b814e1bac785847d001a3c3c280802f1b2a01b474c80c51a1e032c77e81ab000e181c2c3815b1c82039c49841ab8046221c4428889211e1e7442f8f7f00ce0bdc299415b801a162c7874147899244b48a3406d801a3c3c3758f0b243a003478781b10dd63c2c31285011a7500be3758f0b001a3c3c2808007014e024c05e80c1017e343c77e8e99006e18940d8802f00da3c0c166921d0fa2220c686860709be3a1a036c0e7250900be05f80bd12c50036786802f1d32003400387390126322c09a8e731c8100be00680070e72024c64580c51a1e39cc09b400d828e031474c800d1e0e168478681351c8100360068f05017a365401786eb1e1613242c38fdd107e212c3ce806c828f003478286eb1e16343c0198f071e1a47bc3a540338b4204da006c6eb1e16003427f8f070b4200cc05c80c7018a0f8a019c6eb1e16003427f8f070b423c3401980b9826e343a006cf0d001a001c0198d0f029204dc0a18e9906b244646f24033800e1cec23e86eb1e16031c0628efd1d3218a401985a707de121cadc866d0ed613cc7894033800e1cec1ac80e70b4245ba006c007012e025478187491b2a003474c80c52392343c77e82cd1e1a00cc0da81b91d0e39040a1891d1bca0c648cd40339a1e008c77e805b08fa029c6d187aa801b074c365860b1a1d001e78680071a1e00346ca80bf02923a62006c0071a1e3c3400686eb1e16024c0198f05026e050c8f78de51e0e168473b4033828e025c006809500663a648e480071a1e3c343758f0b0126322c09b81431bca39dc06e85a10b3a421481e80b91e0d051e00686eb1e16130426284c91e123c141f896992d96001c6878f0d191604dc0a18de5028e037476141478126037432240338ba6001e786800d08fa1bac78580a7012602f40628d951d3218a40038f05099200cc0bc818102fa379474387030fba3c242e884fd09ae3e9a019c0bd1b2a1bac78580071e0a132478680c51d3218a40638efd08fa029c8a387a510c60fdc29a4007800e3c1c23e84871e89001e05e8d95018a3a64786800d0dd63c2c0538c8b00663c1400384c1098a3c241f885e32d325b2c1d785d11d0e05f40d5814702b6034c76641478c521ef43e881dc800f1bac78584ff018a3a6405e8d951e1a003423e809322be217442d908b10961e7449f8de500da001c21a85870b1a1bca036c0bd1b2a031474c893f1bca029c049806900da05e40be85d1027f1f747434033818a3a6405e8d9508fa1bac78580a7099200bc8af885d10b6422c41d879d266e39ac01980691c82159c6f281791f9902eeb86927081733bf47698147215a493a036c0a7012624fc0348feb0e8d003600686eb1e163c3c020c61f1e1900363758f0b1e1e140423e80411e0e00346ca806d1d3203140658d0f1dfa008c0028f09098a167c0f482f5226100160628d0f0046032c77e80050dd63c2c280847d014e02e4297913110b634843ce882f05320a7437a40b98196))))) (q (q (q (ReplayFast.packedGroup 6 0x2c14c820f0136528c0aa82af056e0c24185839d05fa1df4284861101910ade3018327102a203c459902d0f121b042eb827517ea48c43088b050ea22f8a157c77b1362083c14c8633077a1dbc376836900161cb4193881511661b0413a923123462c1439a8739063e0c847a88333053b1f045f1428fa57a540caf2427d9cf215da133c207213e523211cc75f0471096e25d903f165d08e611c8b2c8487512c57242398eee2cba09bcd2101fa04da071c1250f7e2a7c4eb8d57070e038a119d3e3070d07b60f9800b0e861dec5f18233172208e458281ed20320db43e0849b10e626c423090430bfa462ca2795770dbe2a9460742398ef62f8c302854d03e6002c2e8840d260653d427683c31faa072ca1b8b3d04860f8411c85fd23160ae40d142338ef62f8c0f985d10e8617ec6668f2304662c1498194f509da0f0c7ea8243ac2e0f8211cc9b108964efa119d01906da1f0443989b120864e0ca8e8c0e83e7002ca5e41ed9f2e40620f5c0f3133907a6900807c83bb10340bb41bf88462dba0ddc51f24b906de0098176836b5aa482782be836326bc4ca849b12fd06ae18c82b68323103417d418fa09242c48dd418187760f820bfc01b2a8905ee3df8a1d086627fa0b7c19318e505ae0c98eee82bf1da439a839c82bb0ca40104125801604920adc4472ce648d20a5d6912a0e057a09fc565027d051e2fe9782827f510c0924137a1860f42092c40d05f6577420682fb13ae0db44f240d782a6035a00cc3bd003103ae08f80e71a21039606f81910209038e116800481af18dc36f816524e21992067c0b32486009c3fa40c9879608ea05ec1eb134902e60f68226815f55440c9409d8ebe233c03e9719015e163c9bc87410c6e1d7c467807d29ca0bb4a6e841701721cec4ed8239013a1d9c218804700161c240b580bd019e538205ec09329c2486492c8e65070e069c861825b1bbe37bc12e8ce081734a0c3e240af808e02e437680bd015e1dba05ec0b90dda011c680876f0786355a05cd3d7008e032468080bd017103269eb809d008e52bc5ed877f27c64f7a05cc0b90192352412e8ef6819309ac12f8d08817b5a3c17683c32a5902e67a58d2704ca3b9a057c2e127c60f541218248813b1d7c467807d27ae011c90d93452e061b9c20191e30c5e18dc3df89e7013a018c05782bf126e03047d680b9017a1bb403440bd84921dfc1718902817328f451f8a0b15621bbc8fa86be815f018c13a82ad1a0228f451f8a0b292a22d442b84d10a5628ba04ec6e724365c0c31b93d70d2a0d2a03bc6e70585011e00480770916011c9eb875f1f9e025404b808f070e0e0438693e2811f1d7c0054077808e19ac3b39783119e4d143af866727ae01dc7e74089860e0b848bd408787860f8203bc63d0c7601f404a80970192031c06282910972002cb059601021a430c4e2826714d101a64cd876c808f011c310858f0ebe1d047e78095012e03248f690d100d23c04386800b0eda087c2cd848c80d3011c7e791ed21a2032404b8093012a3f4480386210b1e1d7c24384210846105c8f18fb303e607c408490670e8257b4506870d27c61bec1c3808700d20bec03b40878f7e08cc422846b1bf1011e02384870e82197c175407780ee16a40a5875880ef2c141b88a3e80d301a4002406d9e3a3e3c33a8f8080d73c7c3398f8280d3599c7aa4047808e3c0400d875f20ce3f3c8038fd1012a002caea86e7058252b414b40478ebe011c08d849c808f401c8338f01003a18843af800b070e484c1b3801b06fe0cfcbbd95d4807302541719444806f0e64ae340338ba212fa00ac5b509c1003629180a4800b005474c80051e1600346878f0d026e050c6f292cb223200cc81f94c50aa6495c9fd4033802a3a640028f0b001a343c09b8f0d02863794965911901ba00cc00a8e99001a343c78681431bca04dc1e19118806755fcad992571eca4584084402f8a2e1502003c10d020a038c2be4005800e419c00380151d3200bc6f28197000a3f4c05c4007800e003405c402b898a3d32003c0151d32001c01981c1024a0f6404e4007802a3a640e080371e0a001402390651bca001c7868143250e343a003cd95002a3a640e0804720ca3794015891d1d0e05fc01980390b0e02bc29280051e0e00f40038f092382116c02a81be800f005474c81c120ca3794015891d1d0e05fc08f80d3003a006c1ec8f03036a41ac77c82dd23e6001a023c033002a3a641ec8d95006e3c14019804700d205e46f2802b0a0e161c00a8e9903822d6c18d806b07de179a035cf111e0e119c8e0924d1e1101a600a8e9903824382023c0371e0a141c0198d95002a3a647888003008e007c1f983f507e20fbc6c88f091e0e3ffc08484c508ce3f2c0d284191681011e1ec85e6806700cc0bc8d95000a00dc7828fcf1a1e008c77e80af1e2237d424097bf0f261e7488492551ac6019c7698f091df20a641f881f12be242c2019cefd07ee3c440028fcf1a1e3bf46ca80af002a3a64ab9803309021d6c4a687970f32202c4318fbf1e1e14042988065060100ce6ca8d0f2ae6008c6878525002a3a647868137092a050c0438de51e1e00cc965404193da42d201bc005006e116c23a80551a1d00de6ca800d0082005474c80391a1e00dc057805b07b23c0c0238299232e1e7c3ce908f1efe01a487081a90f52) (q (ReplayFast.packedGroup 6 0x8a408386e90ece4624214857c820f06ac114815d003a154c3a191e5020e080480d86492fbe169a100c10702ba06ac200827906ce09ec169815d23ca00741148649089e52cc4fd853b23525b1410042d3835605748f281070c86438a13dc1ab26ad041e0ae81ab0e86041a13cc15d0aa6169c2d283ef2b72154c3a182db248d06ae114815d0aa61d0c08d81ab210a10a4010929b04f201141a741aba31600742a9874303563ebc120c41304f506ae8c5811b035645e408241ab82360d5482e9223035508a612086e705a6046c114866a85a705748f280471b1509060ae91e50cbe011c31d8553298e38541208e270c9a1be4169830e84830904023815d23ca3f7c6c5424182ba479431e8553298e18ec3a18240869f0b6c082431d8c9200c42094249864e0ba20aec15d063a0c442a99331240906c60be81b082bb154c18d831d00420fbc2d3834f06b60c440ae84150a760ec42068249016a015c690872b13e909262a9831b063a00841f785a7069e0d6c188815d082a14ec1d8840d016a3f1c395824913e90ec618e8228803b0ec418e86e3011e00748c5810484431b5c87a86da803b1b8c8c583b106360c7437183cb00420c6400e82210e72493436a83e3169a067404782b92e0e103425280572b2200441d78d0113de275c5178a250cb62552110c3b1063608821c0c38112fd0f8e20a920487970ec439c808f0dc60f2c33183d18636088a1e5c3b106360c74047822904450ed6193818a8763479404783b1060a0bc21d8c6390c8e1b8ca8886cf27c50ebe0768fc7095e14ec6a28e111eba0f6c09e8ec687572d4c5538b0d16b2196c4bd42db823659cc18e801b07860d9cb1d876e84031ba4162951100e6471a04ec6112aa65932023c09d0786080431c863b0c6e1ce416d93e3260656943fb80470925080616d808f0402007c2ae843f2bfa12ac82486e7030a023c9f193cf043e53d4981874124c61b9c16083e1017e19da100c7412b06484c010873d03de0802175c41724261d04223863705d6276a16dc09d082e484c3a0865f022a1cf40f783c305b50bc68b5927700d21c1c67b411f8ab608543088eb52ec64a8c9fc8771123a073421f84432aa648a4946811f09721b343b282f08747150428b8068873f31543b4419b83360f92006c1c500190e7605a842c87370714b804399821a419c7e89600872f419c7e880992c0a068a1a9c3532a390e5616182388723039c7fe438d8036407c93e438b9ff221221b5c22d06d600121c1c2f71c950e065548b7b2cb62c5212ad437079648c4a1581cb04aa1dba1b8d09d047107de27d81f686cb006c07f80e107450d6690889948697069c8338518867f1c6c18a4333a4e65d84a6f43298616416a190c6310722082c34992d2800f001c2c2431f86162d7a18ac75f0627370451f400f801e4e22067c25d019d09be1b5826e860317bc9bc40fb81f6291a00ec55500390bd600992be85d7190ca5042e9a9d62b3a007c701001d0b867a8911085bb353c3b642db8e760802083c55d020d0b4e888911a84e30d34138401d803a12ca163c45b0a510b0e07c854b02ae4efca7b91fe80ab3f1ca47805485730e0c3b042b7aad22bd20d9c47315c9065614493f9077a08ac4a281950741062ea75875f1585035e37f93e501ad061620b92fc82bf3c8c3bd8af503e60dac13787bf024e1b7432c846102be5bf20b2d7750761057e79181f3024e1b74186800b2056057c1d383c30ed62bd40b2881d206a2f4c8549763030a203c41095e5071e118413a863f0d121b840c592610ec6260a0c2c1f328ba28ba0b2c1f3024e1b74186904310465474af2838f17f6118413a816482bf07cc8158c071e46049c36e876f0dfe118432c8a2e824f054c0f983bd27f21dbc38486ff08c2049c6038185133a06cc79194a3053a2bd4517820728ba0eac40a806511321ffc5c193f529862fec13a87410dca3d442ef815e853b0ef43b793f90dfe4a7418c850929e6184411d41b3824e054c9fc83bd0ede1c2437f8185133a4a741b481f3036605540e5926326a6074c07981830f96204c966832f15ea080c14a41b3877a4a74005930f070d061623083bd0ede1bb4301809b251213e40b0861b0c2e06cc1d08bd317ce291c13a8aaf2575049e1de876f0dfe1c249fc81530ef6061460787410c6e0adc0938309073a0e7c1e7829d25120aba15bc77b03e6080c15b8f23040e28fa15bc77b030a106c60741278ef606146078741077a1dbc37f84610dda4a741b493f903e60c9c40a8817116621b40938275053a4d8415b977d179a291c7d28bf4856f0ef43b786ff08c21bb436087290ef6061460793f900160adc5238fa517ea18442fa8be328361a1491642b78ef6500c2fd8b6b28361a149fb42af920a5d9214ec09b0fce528a093c77b030a303c3a083bd0ede1bfc38493f902a607cc91891a307422c14190812701363d444d886110539049e0e5874126c24a2409341858ef60ef43b786ff08c21c24376929d06d24fe40a981f30c9618cc1578a97056e0ae419393a5102a205c45987cd29fe1b0413a83a102aa072c385928924c649144d89353148e074c26381848573082c51f42b7877a1dbc37f84610dda4a741b481f300160c24185839d09f20bf413a82950d82080c22593f2855f0ef43b786ff08c218cc325877b0dda4a741b493f903e6) (ReplayFast.packedGroup 6 0x3732111c3e5060a3f3a0acc3c70dc60c1492d804b02b21b6210dc03f13c907d64b6895512be09bc4d841e383162b441da41dd8eee53ea0e1c7bf15f6279454f8ad504161ab40d541818bca01f20b0c09f077605840c081a3204e4a041d0407980f205ca037c3bd04560a243b8964100de0e840e5804a83630e1c1b541ab8d2650ba0d0c439298a3ad4814804712390656554896700ca29120b4c9f9236d01d61a694f280b7016c03a88b682cb48c4a1b837f2cde4f1c1998fb905661f6438a415d821a1d0cb6740758eee016a030c2072225017ea1b85df2855017607b8ae480b701d402f875f1256023c48782a500c2248c02d81d902c9016e02f80750ebe24ac047890f00c2248c152805d00b60574493854d0c0a21e40b2d18b11d50576047813f00ea017c3af892b054a243c02d8743231600c447585630cb6244c19e891680c3018402e94e3239d01d63af893c80bf017402d808f02ca1d7c4878169122e23b441487cd00be23ac8f482a52dde248a02fc08f121e05a448b88ed104e22cc42a87ff00b6017c2fc815d128220048ed8909128e01d448f91d512950576047874102b905a604783bd1aa2048c493819511d605a4aa391f717160e843b788f105521b44b1a4195921e017402d82a52dde248c07c941f23d10596047805d00b624f40c5816511d240fc811891082cb1cfc047815d854a4d420a8c34b1fa21ada08cc77902ee192c14c808f03ba062c001820f11ce235c08c8777011e1d4c11380412982173cbb880ec8233000c206875d0e4e1c8c9694107877236d2034c371031500ae01885bb005500c63a1801d005600c4075916b00121b8cb778a9b096e43fc229808f05e20c14034853b058228349e48f45261a0eca075c08f02c901a6034802b0e861b8c1788a9b2dde06ac8b58031001200742a984b7004243fc22980eb0aa61d0c3b597f301ce59e2075c6e3060a0254047890d1e8a4c3408381510802030c1d940698ebe002400e8623125d00c601586e323161132015c75f00123ebc0758317003a154c0188faf01d608f4047819101d200242c3874302321b9c02b8387253a24bc0e480f5078e0f142bc853b07ca0c14bb5926300d233dc2908f631ea63d747ac872b1b5600ac74841198062023c7d784a50e86154c9bb40eb803a00c470a822081a3395c69581391eb500c601885fd011e002400e87432ece333429d84af0d5604941c38f5c8063002400e8623006101e693284cf074100c67d7808f001200742a98743253a03d40d081c9047a00c40e190e103c602fc03c96ed0dce11a2018c4af0a760f94092976b1d1e3d5c01881b11b5101e60e190e10ae500c629d84af1d51002600e85530e860024211808f006248d4ab2815b00361d9c48e811901ce26fc468900b24c603d4a88403180f21d7c00e808f0012105421191610aa61d0c08f80eb0ece15c4010803105e20c140684031803a00c40bb875f22c203ac03c87bf0c62002420a842308061d0c00d8d11071a0c24073967d02ba54ac30d820324c6195c10d889d291607ca075c079011e00242118743240655dc11140798aa600742cb8a2308861d7c04784a8806300c4371875f011e0024211801d0aa61d0c08f918b0ed20654a3f8bfb134a07645638afb134a2fac598807906da58a2068c6e3070e07d419c40318aa600c4181830519ee0b72018c009084600742a9874305ba186c30c80eb0b4e1214243824100620f84068806f24b500c62a9859701fe1d0c00e80090846047c20a919f032e03d415e8fe50061090600485530e86007421182dd0c3603ac2d38487011e086c11185bf13f20f5c9d94223820a0384688421b8aa60b7430d8009082a108c8b087430aae0f9494e83c50f8e03d40a896ed1fca086c90180e10041080685c82c483f703c4079859706b101e607880f30b2e2692004d20500f234941008ffb22fe07ec692920500f2400c19b965d049a00242d8843f019a123a110c17728fd08063af81fb1a4a48148bf801d244645843f0947d070e04941f280090b62207c41880cd1b4a03ea03cc07903f745841828fcf1712124a03cd17f0ece34948b084a5240a03c400e855324461d0c15f82c504ea4f2403c8f29012641941d283690ebe0f841d381fb24da07cc33c86dc83f70b14794807901261f74b1a82408357007c3718647035507d6371822303ea06ae143822082bb1d9c49b87672c320a5c04a91e0806300c40478322803b00743a182290aa63f94083c08f0445007608391610452057400e85530e8606ac8f281fb24060f8c2cb8767063907ee00e81ab045205748f2966d020e45842a9874311b217f40d2929b246207ec30983ff237e4c5c30795de83f700740d5822902ba4794083966d11b206940fd8e2f0e860074083815d0aa606ac11491e52cda23640d2929b246217f476c8dd9040216849814201a2c20e8ca8941ab820e154c3f9811b02ba1d0c923410784520ae40ae801d0aa61d0c08381ab04024e7471384bd094a103402b82790a761aac25783af1f0e34042284201835605742a98743040209e616893e2840306ac11487432d0a0d8c214403782360c3c01b836683573ebc29d8f45020e08a40ae801d0aa61d0c8f28cd52dce160c0d5876723120c720d5c1070aa6160c1d987670801041e0d581070dd23d1429d8057118106ae3a1855302ba))) (q (ReplayFast.packedGroup 6 0x5dca5183bd302905de0db947e82cf059c9fc8619077a186c93183e100ba0f3467b80bf04f6023c94e8753050e57620b3c3bd08e203a402e808f14be4fe494e92c306d2095415281cb02ee0e84a6f8167094906861e6880c82cf3ebc3bb8163934653ac19d8bb480b301649f182208193023c99180b5265210a410e405980b2032428b93fa819301640648f4526460e1202cc0c9034e068402c870d29ea14843a98f45011e00fc311816680b301640b1870524c60d6a02cc1a101923d1404983c72df649d402c41a785c60bba0d0c51722b205a41104163811e058c0bb80c91e8a2d543bc817715ee062c9dd8a8515e20dbc3ae88d720865174513416382c606840b4d303078605a41f041a1811e0d140d08f45011e13ec02b82688343015c7a294f50192114c460416780ae1caa0b1c40d011e02ac9f182e3172653d40648f4502c6007c229816682c705940b14167ac2e5f544604165a53a004c18c826c82c74f8c17183c3019201749d984652c2e0b6c27640c984423d1402e83c327c65c1c0b181650392059c7db836703fa173c064416780ba0594b8383c302a6059a0b2d303053a0f240b2829482cf3d142e781c9040a032600180c882c74c0cb8383c30006054c02e94011fe250dc10285cf019356343bc825a8183023c17284be8113484421c405d80ba088404480c9011e017401f81b30c220d2c46b904301820c9c90840c1811e058c1a54089811e0cac16981b30c2e185430880c900ba1d4c04492630182078492d80a52a760efc17686a71f5a03b41e891a08183023c99f40898ea6023c04480c103c24cf4a4740c18112023c02e82270366185c30a875324b602947e7953b077e0bb422c4089a2d20b4c06495ef011e06cc195805d0156089c2fc861503424f8c0448bdb0182237414981a702ce0204084432781e20c9a195c05d04290b4e0d986170c2a0b4c02584da85a706cc169805d011e078410a832b06b70f841a4c3c304410cae18280aa85a717e430b861505a612c437087070ed60294a47807108110856047803e83674c0c0d0c17700ba51fa091c41f09e103261de8d5102461d4c047892f0ede0e1c00183190692032452f8cc505a105460a8868e82c7235c0b1868e8323023c52f835882c7219c0a8c75320c6506ca7694ea823f5d7ca75868f06de06cc7a2409d81d2023c03dc72500f501761ad87410ea6023c1b1805d0bf24e0c5e6935102c6068433086df16de3eb40848b170242054202fd3d1078a156c3089763024608543a090372a42017c31c93110e1a110c04e405f8e82023c39e86410b490176047835b021a1d4c1b6811f00ba06446fc83870696017c195405d86b6017208fc7532b1e047c21c405d811e01721b6c35b011e01741ad875303420d8c101808f29d62b941bd832f272e4c1440c840311be2dbc3ae405d80ba53aa1b1c74100fa17dc887435b8b6615542fa97670e8206121acc2fb03c7023c0f181ac8657235c82183278ef201a2192d0492c1239e4ae4416d8e9a05b2035c06b0ce219bc78b4301953e08b44eb41158cf22b54592964f163d014e029863706321d0408a8050853f1dc47b695f485370f4c361877084e71d04b674185811e520203dd4eb21661372021c0510086061417a40518c6e010c3a0831900a6014412a405384321662021c0430ea601ec2d780530dca18dc1ac840d0696235c82184dd2136080c334840304e6164403d886705361ddc8088a728537081c6e0405386b20d2c46b9043081a0a6c03e82032136014a14dc359081a0d2c46b904300fa080c84d807b0086219c3bb8b1d1646404c7a2427380f6010c1ac834b11ae219c8218003081a09cc03e820321360a7c14d83270e5a2b9419d856d080a25ba14dcb0f067625c2139c07b00861d4c2d7875304e601eca0d42738dca18dc0c082030cd2100c33f834b11ae219c31b87410ada151c941418180f60d64206834b11ae410c84d8325065e1ddc550407b86b218dc0f4807b0696235c8218203081a0cbc84d877701e625ca03dc5fd00f618dc0f4821906b20d2c46b904304063e6c31b8741081a57340c0873c80f701ec021863703d21b7c4de8fe30a7d01ee5b383590696235c821863703d2080c03d85fd081a54cc14d818080f70d2c46b904306b218dc0f4840d04060c94a2d85fd2baa01ea0c0c73b06120cac2c1404386b218dc1a588d72086103402181810406426c26e404384e6010c0c2c31900260edc1a6404394be1b9c1808637030a060410c96570e824a0c86880431fb6568400186b686b3231ca75434da9e608ea175c2eb25f90596a1b8165050d0d2e3bc8777000610340d694c113da173c00e8f451512011c08c8bf8868b1034055433d8dca57da19cd3f929460ef4091809b079a186c0b8945700f10cde3a0834480b7016c3d5433380b6414a18ecb8f14d209dc58a43179b4a0e02156c2ad03350bf60c593eb04710b7611c87790db90b4e3548ebe8123208481681570122477a0fcd71b0ec607e215ec5430f06571a144c2070705093e12782890ebe2fd2152d72126a50a5e55d8bcb16524d3c5d241e38ef2235c82181e285131de45f242879ff205c213dc53d094901be1de806f08e109e631c8f011b0e4c9a127c75f0eee093a126c28b067907060e0926a844b212419b82248483229c17e423da186000c23b422b83b2) (q (ReplayFast.packedGroup 6 0xfc3df808f194e070c0029577045a0c0418a8a3508ae4d24101854f224a0ab43e34031844e05aa00cc227032604fc77740178ebe023c11987051eca1c1c382808f0ebe0e1c98181c523860f6c0068017011e089c05a8ff90dc6059a00bc7070e0a023c3af8387260607148e1800d2dae0f6c01f854f0326012c6c78ef3018a078407e84a31a024a8400b400d8ebe003429d86390dbe00fc3df84af27ae198c22e9323220600ec382812500865d9c00c803103be07840254031807e023c2b7803f011e17d401885bd0755010e31c86df0cc64f5c3a0808f064a063c10f842726a245cc908403b80d601b2006c03f011e003404a80c503c2032c05f803b27c6597c515827500861efc0928387000a0adc02980bb00a1014e047803f070e049400283010dbe5d9c00c82c507ba0e9c02985f5006207b41274043a6e21dba01dc00d019a02fc06581e1018a029c04986df00860a6400c820121960b14acb8275279e01742ab875f0c721d0401f808f070e011cb6784ed1ce6098404490c31c1a379c6fd8dbf19ca383c6f984fd00760b5c0dc8e2506650176bb381d3007e023c1d383c307ae3f2c09280e300a617d4211831680a7023c10182fd007e5d9c30090c300be0452021c00d012e1b7c3a080430ed101462f48136808718e436f8741011e562ca16873d0bc209e2006c0430e0a1c1c92d800d0ee1010e021890d0506118c3b64043921a597c36f8db908c61dcc9fc9409106d00fe021803f013a014c03c805d0432014452f8305078e0f149318cf703760442028c09d027e010c0298079060a01741fd815900a2080c03d405d807e0274028807900ba01f49c181c9268a00fc03e9383013a0c14bb391e100ee26ecb8193d70c7a082203cc05300a200fc04e97670dce01e403e90bd058a13ac15e407b81d2078a03cc08f0ea6010c1fc803f013a086402983c7078a0144bb383d700f2066c0f08d4d2dda074417f82e680f300fc04e80530dce010c0da976700ba01ec5b780e90dee197c34d8079037e180203dc0510406010c03d808f06b101ee029803f013a086402880430e82023c03d8639014655747cd873d064655e42c084231ed1028e04e802b07f901ee04e803f04321b9c1e383c500a2010c52f95c70582470c0dd86190221014e021844880a30e4c021c09d007e0f0c02183190ffa014c32e4043807e017405180510086036a028c03f013a0144051840d045201ea051c05127c60f0ca7a803f013a5d9c02e8707014608a4b7d8b488147027401f97070c72014403e86e708ba080c1a588d72086103402e8753011e13b414d8309076a1dec1244051a6060f0c01f809d0e820174a8580a300a213b47b690af03ae0f8411f93d7055605041a1864c8147017401f938303920274a85808f021a0c3c13e409d807e0174047809d2706032407680ab008e103408f80e92b1e028a055c08f00ba00fc04e93830192047c05580ee823f04bcb6a8132815700fc04e80ed015601749c19161049e04fc04787530ef21a3ca0d839529d5028e3a980a281df023c074811e8183147406040ed807e03b4329803f0c6e058c01f87390e6e054402e809d270603b405581c923d6396407741638192017406d4151807e02749c1808f00ba0324076810d02671b940f485fb084a07da076c2030156032407481910156032401f809d270601740c080db83ae13b2064c03f013a4e0c3a0805d011e03241de93f90ede0b8480586e52b15032601f93d7013a00fc3a086390dca348c9d69772813b017404e80ab007e01f46ed808f20922834074820301da06448b380db049e04cc064854b15c904ce0a987130b1d027602e80ab007e01f46ed808f20922834101874101da04cc17d809c8267297c2a9818481db017401f807d0156376c0479049141a080c206809d14be011c151407b807e01f4101807a81b7563c04e40c980fa080c3a994eb08c25d7c21581dc80f703a404783fd00f502ae94e803f0e82093425340799b0e1a6a039cc6b18c204c46124059a2d20f7201fc22100e600fc981807903be4f8c0f088f100b253d4206808f24a61c2c97a80ed0a82032405a8fcf085a125a03cc07300b200fc9f19303078653d4206805d011e0f840d392892df6072c8d780ed1ff2042415a829e80e70d2c46b9043007e1034047807280b30d2c46b9043081a00fc047805900e70a2c09940598bfa1d0c98183c3081a01740158cef09da3db407681cb0576068a01fc059007e08840a886e100f201740e483c329ea023c0b180db22c25bec086830f01560bc4931807302cf0804010416384420544055930300ba13b40e783c31eda000c3a9808f1f5e043421c8e750d22384a0a8c221069600fc46b970700061294101889528fe48bc0ee403f844200fca7a93e317b60f0c6da93b282671de408cca430316426c11c403f869200fc055c7790eee51fc08c8a88807f00fcb7d8a5f01d2023c10a81ad11ae219c05584a51f5e0542055c771007e07140e7808f07c203a48038ffb0a3100fe3b7870902a601e402e8059011e00fc385926308920f842768169018a02fc004844704f641bc05a9245085a087201fc08f007e02ac03c876f0ee203a402e80590e1604cc8b0877702ce058c5fc85c11769059e08c850e82670174099407982ce0ef402e8177294606cc03c8171003636e414841b382ce) (ReplayFast.packedGroup 6 0x30d401c8ca50166025c02d402980e600a203cc03904b2094c61140678e821cfcb6b40298052124c03c405d8cda5b5a014c0a300ce01e402e80390e821d0c6188ca3195a02cc13591b10f2e202c0148c592de20894647829905960be2014c02908b61d0439f87430e8a5b5c11e866d088e01ec0958c6280f700e465187650156052c647834100f5028e03c805d092602940518e8d183102963a087430e8a0e2c0a4814302721cfc3a18c4b189e0f5c21c85a10ee1019e03c845b00ba00e43b287410e861d8c0339739186a329401480b3014a1abcb788c9104a20b2cc1987971016436411240a5ae9a3312033c07908b6017401c87650ec630d46528caf196e00a41f480670d5e04ac63280ab192202943c99832815700e43a087630e8a07bc1aa96a9014f544411340a5807232940598cb70eca1d0439f87430e8a324412882d91996029464b91330f020d04069910d123a545c23b40a5838204f463640678072329405987410e861d14b788225021a3244424829902f260cc06987930f021e7464b80670562311a051c7410e861d141c540799e8a01ac61a808300f102863a08743013b0fc4269842c81131d043a1848521a901ce01c87410e861d8c3a28227016a46cc21684e70401017602e8c2500e6329a03dc251059608d4c19407380723264135833e80d71d0439f86aa807301ac01c87410e7e3f1c3558c3480d702240358073277a01ea039c06b007202247f187650ec601cc01c87410e8610bc03d408980723d140448cb7012f11b4662408980723d14241846f1969020e2418479195d01ee01c8f4500d61cfc3a185af00f332b423d8cc480ef00a40138c7680e75ccc277406d8e821d1402fcc832aa2017a028d43f10e900563a0873f0e861d1400a8841157a082ca1f8bd8807300fc39f81250e6a01b404f80a100720f6c1ec885303be0d84028403980da01e439f8077024a00e403d822307be0734039407b8e821cfc3a1820d0e8a274407b806b0eca1cd41c383d500f60d9c0418399021a029c0b080bf213a205c436808918ba30741328139012d022639f80f7017e427440b886d0e82022460d82650292025e51a8a1d0ca23872044c135026230c2041c7410e7e1d0c106874513a203dc6278c4b026a316203dc73f0e8a0e1c3a08743041a274407b87650e660d540e381cf022e08eca8b85ed0d16043405e8c4d02ae0a5a03cc73f0e8a04943b287430ec631b465380ab070e31940e381172a2e043486186ae80db1cfc03b87410e8a01b40c98303014a01e403d94f5070d01ee39f81250e821cc4653822318d60f7cb6b8c2500e61114866808880f31cfc3a2812500d61d943a087310e6a1d0c3b183db07b2329cb6b89d1041a111407b8687073e41e49658361042501b639f8745024a1d943a087430ec601b41ed8ca718e627441068ff900f101b639f806b0e8610e439f807700d61d943a087430ec61d1463f80831ff23f3c0849601024201b4861809c80ef1cfc3a2812500d61d040498097018e032c1828077007e028c0c98c67183e01ec09e8e7718a1031634396d6817f1d0439f874516622a8c10589ee817b1d0439f80bc80731d04398873f2c2e52bc183805f00725b5a05dc20f2e6d01ae02e806a80ef1d043a29263044d01ae03b806b0e621cfc3a194d9298a01f466240a78e82029c60d8c1d183e5bc472a40a78e8201ec62e8c6702565bc4627407b8e821d0c3a2813d0262312c1c58c5e80ef01dc05383db06aa01ec6368c65015704c48038c3480f71cfc03b80a700060d541ed87410e8a01ec113892d0326319c60f813118bd01ee03582df00f5029e03580770eca1d04398873f0e861d8c3a28ca70006028c18289d10d56083422394db01ee0e7c0869415078212241a8814507324c62051c7410e7e1d14113816e813b30640988c4e81131d943b1813d02620e7c8328c6080a31d943a0873f0e861d8c3a2810d00a101f63a087310e7e5364355407780d601dc181807b860a0cc203cc10901ee0e7a03bc7410e7e1d1411380770326157a03bc741044101b63a0873f0e861d14632823d189501ae3a0873f2dae017465383d52df600fc02f805d194e0f54a97926280bf1d0439f87450ad1017639f812480b3064c628405188ee0e7a006c00d26a50066a56800d800a003401d8051077a00649fc4051ae420ef42ab89f9000a003401d875f00a235443a1808f0ede4ecc1c3805386320b4411d4051877a3db201dc02b067100363af83bd000a00349e8803b007e049c0d0403b801a00141de916906721d7c04784f52a7500369fc83bd2e420014047800d27c6454c18c943704760d3427682a90bbe09c4340829507365d9c1ce84e2801b1d7c1de800d00330aa43b7400d877a5c84047869c800b001437f876f07ae3f2c00286ff0ede0f5c1de83a722d25bf40a991b72e0e00fc00681e103e6023c09f81d3007600641c0976316e900ee04781d30076112c5828c0713622cf42b1850d021d00ee047813f03a60144bb1937f1d56393401d96e480a304fc3bd899d002e2f9cb148238801b04fc37f876f077a5bf401f82f1253e0914006404395d62f8c53d831f17b100ee11787c11b3d006656d8b830f8225fa00bc1eb0315003629d84af1c063d6a002c03f011e00343af80172dae00643af8125001a1d7c00b96d700b20ef41e183d91aae)))) (q (q (ReplayFast.packedGroup 6 0x1e44350865120e2083450e8c9b046202342168ca3098216b423f402f8e7e00540168313000600bc01acc2f0e3a30d2017c73f002a00b41898003005e323438e8c90805f008c39f8015005a0c4c01a80270cda000c3a0974120e21e44c19845b0d4600bc66081db2e8500d60018c7d0e3a320a016c02d006a307c1288c6e806b09741d4402d8072308c638824b191100a6011866d002a000c01c87410e7e3404189806d0d4600a438e8c2f191a31f4baa82d52e8100a639f87410e8a00e40578c708047005400180390e821cfcb6b8c35194a330464882510e3e0c4a00ac0390e821cfc3b18745002a5b5c9508c35194a008c64182bf04ba37040c9402380721d043b1874503de029a00ac015004600a4016402f80065d5a016c7410e8a089c02f40238046005400187410e8a1a0461a8cc119961c5c18a825d2d0e320a014c015186a005465b8023002a19b400180390ec63304bab8f4509225cf41628c831b26009c0168cbd21e6434a011c0150072329200ac7410e8a5a1c0118039002a308c39f8c7104ca0c4a011c039002a000c38c8ca0802b19b4001801500461c4438e8cc30d0232cc2378f4509225cf413580392eaa1d0439f87630e8a31f40138dcf1972364c62182c505420d5c0c94023802a09ac0174015800630bc38e831504be5cf460f4003807200a400a806b0046124c0018c231862307c041825f0069000e00a806b0046124c01480390006328c6388c9b04ca194401ac7410e7e1d0cb6b8a351422111c50d4003802a01ac01184930e821cfc3a1826b00065b5c2238840805f1cfc189400380d6116c0148023006a02cc00a826b009e1e5c454880b0f2241c42498c7f195a19440178cbb007a01440018711198e3edc9e786b9019e3252001c7410e7e303c13f80031f323252028c45b0cda59c435a8711198d00f60148c7f002a1d0439f8c8f2dae19b4ba0402f805231fc00a8023195a1944035845b006a02cc135804f0f2620e4249851326d20fac6228411018613042a040238046028465d806b004630c401c8ca3005231fc0138485196a00546cd866d00ed008e0358485007201cc017802300a200f4058809d18d10146014801500d612143a087430046441c017807300b6009c0288c570e861d14084405b890a1d0c3a28c7919a201463a0873f00ba366a01ec029002a00e43a0873f193a31c4132802700ba373a011c02f00e600a400a806b090a00f4033845b00721d0439f8743098214dc27381ff00f606a40118c9d18e2099401387e91b9e161c8e6868d00a1008e03d826b011231e461d85050046016c3f482cf059a16246428c750ed63202044c027005a1e443c988350f3a493c61f8d9b0a0a0fb4336866f09425944624402f80e601ac22d8029007200bc26084d309ce31ec64f8097188100be0398029002a01ac242845b00721d043a180890186364c6588c7b193e10b4013802d07ce1e4441e843d005e32fa044c7410e86441c0398029002a01ac22d80390e7e1d8c3a282c50112042c25280a318e230f46298d05032a02ec12340a3805212943b18039058a1d0439f87450146064c61d40a3802a09ac01484a50e7e03f2044c07b007205e40508c7b193e310412f9193215a4422039c073014230b2033c73105da1a0c0334073811201ac2428073244202240358485185600a460f80391846116c00a87410e7e305c051817922121e7c845805d2d81028e60f80391846305c1508763058a1d043a191070e7e1d1408584a5048e3062044c06b090a30ac1f6850500e600a460f8039184600f422d80150982139c60b924f0f3e1e6c845883524825b042508c370cda1ae4176870c80d701ac00a4083983e1944614407780ce005201ec0150e821cc439f80c4802b587400a8cc4805b09744a44015807a116c0148015090a00d461a8c830072329412e80b3009e1e4c3ce802d00ee030c92d4077990600e465287410e7e1d8c3a282c5188e064c1b984c1249d005661a803d08b600a401c8ca51906124c65b825d0166009c00a85870fd2028465e4015805200546414073985630c439887350e7e1d8c39985110a2e145429b8c2d0daa30cc2d1952514be1624a54403d805230d46418cc5010602a2016c029190630d40448cb7004e01dc044802d198a116c33680390e62028c6528ca90d0e515412e80b3059a01cc176804f007a03343c88cc9107a118cb608cbc81470224249802c807b06f4051402d811200a47a280a5198a3d1401480390e821d0c0548c23184e30ac166803d08be30a421784d309ce13046168c170a0a00b405682a11fea06bc0de8c1d223a30ca054cf4500721d0439f87430ec611e42368cab193a10bc27382c5187e0a8416340a5983e31e42368c7e811301dc0148c351906331404184470029020e7a280890105028e236850b00b5027601c80b300f63ca47468c52812f09740c6924e80f700e405980a9187901de3b88515005200e403d8035195e30d46528c830166097403b80cd223a150422d84c1009e1e4c3ce8839249e311c26c8cbd07d6103c3b287630e8a33142b5881f0d5d01de01c83e0806b01dc6148035183d01ee7de8029007230d46528c83195232dc059825d004e01cc88e91b708b62d8c02784c109ce1e4c623879d249d01ce61a80270072329412e82cd0e821d0c63681af00e6141404e8cbc80e7) (q (ReplayFast.packedGroup 6 0x20543ff8e4b05e600320c6c0d9040e02f40668163102a1ffc42a8005031a031c03f8065054e09d48a68499099a18ac3138d88831b0c3436f80bd2316063401641b3811e04820c6c18d25625062067c63527964bda025c6ed0e16012c08492c108c102de53380cd0422033c0b580b682671184075853b1e6a3e1c24d813283530c844fb81088337045c0604031824a00c20c4c51d1c45060694e849d051613d4047805d014905ce06981518ef6038a053c0af026e4614053811f065a0c2c0c04031870e00c2081d0470206062208fc20f25a60222081c1030169025e0d480970ae9040e03280b6811b04fc012808d03361dec514408d95922ffc4d4865b166901e6131815c8087028408f4021804206bc3554021835e04dc0d985250806001c20a8485046e00840db80bd019a038c0218605075a06d2021c007080606cc0d781372c3a1054242823700423d9424580a1030e15fc02180df252e017c678807902060e1c1d240798142061c2bf81b3000e121420a82370086037c91391fd00f1010e0c380a1032a5c2ca494021800e154c00481510b4e02340c3920301ba4a5c010804329b10236b8584610c6603e408a8135021e03ec1078173011a34620dbc77b035e04dc35280c0836b5c2c2304099830e02620d9c75f035e5b5a081c1030b2d06be211923c835b02840c3857e804b00940d68314832f061409e8196809b01347a241ad8d3e3d120d4c5c71e89069e2968f448347120c7a241a188663d120cdc6b11e8906662e8860082e717440b941758ba205d20cbc5ed049d06562f8824e832717cc12741918c2e093a0c7c5df049d06362fc824e830f17d412741858ab6093a0c0c40d043505fe0bf836482f704fc1334177827e24520b8c13f0b2505be09f864e82d704fc32c4169827e44a200ac0151455059e2fd833c82c704fcad14161827e17520afc3770df9056609f965882a30d1cb1e407380e606620a6c6e705d654820a5c6ff08c105261a980ba828b101c7a24141841e426c40a880f11662084186828e827b1844127413b840e0dac05640b1827e5c5484d80b08153461413b80a8811b130424c849b049e559c04641399046410c84d944d229100fe01f9734826f00fc2ec402f807e00ba01cc03f007100c601f8030802f00fc00b4135807e2e6a099c03f063904ae01f8194824f00fc0fa4123807e0902090c03f0a89047e01f81fa822f00fc0af4115807e049a089c03f03d9044601f82b6821f00fc0f9410b807e05ea084c03f0f7d03f601f80fc820300fc56640f9807e3c8a07ac03f154903be01f93e681db00fc6dd40eb807e12ba074c03f0895038e01f8be281b700fc59240d3807e2f4a067c03f1551033601f8b90819700fc5c140c9807e2672063c03f1361031601f8aa2818300fc51740bf807e2a2a05ec03f180d02ee01f8af4816f00fc58a40b5807e2972059c03f167902c601f8ad4815b00fc52740ab807e2c12054c03f13dd029e01f89d6814b0e1c00c40a3824a196a050c555049d027670a8ae480e317fc03840298052093a04cc5eb049d025e2028f44811b10dc713408b81f247fa044c20f065d000e001818480a7000c029408580060932041c0030721020600180ea80fb000c157407b80060de203cc003252901de00180f480e7000c2ee407180064452036c0032ce901ae001941280cf000c666405f80064a0a02ec0032ef9016e001966280b3000cabc405180064a62027c0031ad1010e001901a807b000c94d403580063f92016c0030ed1001e3af808f000e00b200fc0032aed001e2fd841f0b0a001c370918a800f001c9128081003e17ec20f81031b6e15f401a819700e20e1c87240358006007c01e9225000e00d40918fe101821db201ac03d244a458429c8537006a3f5c7b6808b0ed900f60018d53011e00b201cc043157100d600185fb0ed2135427485592551001e7d7841f0bf6458481f8035007215f4912800705160e5c1e1822709da4c0c01f8f6d039e064c67540398072107cb754039806a3ebc8b0821f2baa0c6c0f78112806b3ebc01a85370a72107c188966f020259b41bf828d220205341af4035a44a458401a809909d900d620f8496805f1f2c0c381570db900b620f80078bf6001a014c00326a1009e2fb824e802b1b7c05b8014804b1a5c7a24023881656a42564001866e000200ad6a92e4d000e00187410ec61d1400a8227236607c409d4015802a3a3401f800300721d0439f87630e8a31fc0c990670589005600187650e861d141cc876300720054162803f0e821cfc3a28058802b419c001c015000600e43a0873f004619b40138029062600b46118c9319125d543ef90710f2200943518ca4804b00e43a087430e8a464c0278c71004a3fe40848c52805b00a401380230cda005400180390e821d8c3a2802f044e0a64a8881e5005a5d5401a8c8d059641d4b9f403580725d543a287630e82089ca8881e505323fe439f83130cda1d943a1871d24f600d4027802502121aba01ac7910f2e41c4405973f05f20b24643402d8e7e00a41898003006900a600a803d005a00a201ec039002a322403c8ca4805b09ac1288c908053308403c8c34804f009c0f891b2804f008c3368015000600e43a087310e7e1d0c0168313005e32846118c711912009c0f386870052329414c86ab00fa1a8c6b080850882) (ReplayFast.packedGroup 6 0xcebb386ef0c6a00c457286e7011e062c18685490e9a05b445c880f11624b041be80292c5e0322018c0031c2a061c069887f019100be0658017004a5d9c373800d011e062c186801508c20df401780031c2a061c06980c9093615340ab902f0bb609d443e89371026526a017c08f002e0094065800d03160c341c48ae5011e0df407b944b00d2034c40b814d10da025a012c00d011e062c00a8461026e03043528170802f0054230800d011e062c05f816b0181005609280250dc600341c480150dfe5c1c87f807301025a0200ac08f004a062c0178005001a00c4069801529ea0f0c98183e10c06498c9a78191013a15340648017277d00560608109011e062c05d8015036100c6047818b000a1b8c006800305e245ac04a8093060a0f841d383c3021202ec3a780c1022239b4194881d007e50e409c402f801a04dc012802f000603b40b480c0805f0c34039810902b20302012c00d004a0c3405f802f026e2d7c0849707033500be01280bf0c721b7c06b8109005e00a401996090142017c0184033817e032c0648065007e0002017c0d70212009405f800d005e034c060830d05ee1a640bd8117008e0132017c0250dbe032c006830d0a9a00bc064918b048500c605d826f018100be05f80910ff60a240604025811e062a000c08f0c7201fc000400d801a0b7404780850149003601282dd001a0c0c08a880c80570584060402580de0b72011c02700cd0076a9793aa80370c6481f8181286e48c41db8013050a006c00e82b3005a4fe49f283cf0092063c03e890500a65b1c33e8036803b40fc0c0829480370edc918828100264eca008c18100210066107840b065a50cc40b886d0045004600d80190156000ca0c810f01de4a74008836900824aba00dc319002650dc91882f5076e01d41b3811b023a5b1c0c2803d01890066042877b0335004609e93f880170504230400985d204dc07a806d0351000e3af800b00121aac3af800b026e002400185530022006c01580eb0bf6049400c84030af90066012801d00320d4c0d380aa804b03640d380be803b062c0d382e88037002402240118022006c004853a80371d7c0058137231a1ba427286e1273a118407c810f01e20494319811e8033062c0a480be80231d7c00e400b8ebe002400186230ebe0494004800b241203ac29d8df7002234ac0a18f5a80230024991800926261d7c092800b241203ac29d812d1bee000c75481291cae24740cf80a280170d743af8011001200ac00c80ff003600bc78091ed0136002c0128108805f1d7c00480eb0a760076092801d1eb9006e3af80090006006c0d78125005e188c7ae402f824a015c3118d2b03463d6a00dc75f001203aa00cc0110056002402296d48023006c008800900324b3c372842519da03543c196152b0200bc0b3855101ca146c019818c805f002421286e500223f2428a80c309ee00cc6ae818c80330024017875f024a000c2a9853b01d600747758019298e0424015810f00b601fc09d80fd02a50066004801d008a00bc8b9800301c20064191402f8ebe0024001939f01d614ec00d812500ae188c068401d800600243af86228037006c212800301ba107400891ed20ca000c88c85530126071c03c802b25fd006e8bf8011802203742bd87672b4d00462bd87670012149a005c0030aa6588402c8035066a0c8a004c553000600242e6801080130044078875f0012042400e81372dae18c4005875f026e000c0578655113a206400d401d8ebe042400880f10012000c0a39783030e043c093802f003a00c480480ad040e3452018c13f065d00be04780070bd242c4824914d0312597a00ec01101e21d7c0048007102603e407d813500760194017401b826e03e4087820f00360cb43bd8374803704dc07a82e9287602aa008d203030e154c90292070012001c3af8003024a00440ad923519c6247405c808301ce5e2c97c863f070e02bc23080511dd2126c05b4011adae002c0184003857200442a980030846015c212841d084606bc00d8637009e54c200dc0eb021200946a2804d04ad000e00180f30022023c00e855301d21d9c37297830b0604140ae811b01be05fc31b801b00d602340ca40e98aa60074008808f01d219aa079c011011e00742a9819d01d300d410f4003803a154c00180110aa6085a046c08d0265028e00b80878ef603a200dc55303aa437a008c01d0aa6004405c966c80231d7c043801b0aa6004400e85fb0bfa01fc01a803d030e48c40ba80a2810f00741138087002217f400e8553018a378c84940c5a462004c0b281070521021e00885fb003a17f40628843126a021a051c0f9026a02bc05140c5802217f409a80f3026e0314107810e81e7007407c40c5802217ec00e85fd030e03e4051c137014650dc20680c504720764079810320420222051c1571afa04ac03280a3019500463af814b240603fc00e81ab01e203e400880071a4a105487e8846802304dc206810f05ba00440a0814508c201c407d414b869e480a008c137081a043c07c82dd271e05049f1814b002106ae00e808483534e94230418d830e065a0a9c0eb0a7636a2036c0d9062a063409b81a901660c340b18815101e226441081ab02125c1c0a986ff0ede0e9c1c7827500da07e20d4c013035202aa0c6c0d9040e03340c680b30026060405580c728ba))) (q (ReplayFast.packedGroup 5 0x3c45a684551de2068401c808501b500160878125000200140c082dd00ba4e0c03880f9001604da002c005001a0024092808f077a04549f2952f021200540378013002200e200ad52d17b6041a002d41b00120b7407b812500024274407882102e6001407b8125213a205c43694c905860322006d41b01ee00240928001011e003406480d3002a08e4034880f10420b0c002c027027a00140cb4015801a00240698011011e4a7400d8386801b0004372941b01ee049400693f9005a180c01394c910ca21bc8168819299e0554a35900a801b506c2e180f70012049400082dd026a1dec86281d901c6009c5cf8155032d0026a0d800100121b942c38125269e0b741de944b27f200b4a9783091b424eac0134009824a506c9a782dd01ee049409b92b510de20640448587000203e41de811500464fe4037801d013e4eca000c0150ef60002002c5610ee100060478121011e0024000800d05d24d3ca0c4001801a023c000801705d2038c00c80050dc60bc418283e507c20da41d3801f276e511caad401f80020064002801701c60bc418283e1074e0f941b4801f0012506404782e9019a003400a80c701de0664b17850d0116061409e88150c5605f40aa88550042133200cc017011e048400c40218932064a00cc461001a023c00b82e9061a0024a0c80e3019a0e240008015062a057c09b86e701ee4ac40c2813d005201dc9818771018e04342bc83870455005e3bd80148003005c08780150ef600840bc800d061a002406680ef01b25064032802508c2000400c8136804b033401080d900ca003413b831500c2058a010c00d061a005407d877b026a03e40108461062a058c0b78815101e0bcc45988212bca0e9c3b796fb0ee2523c025813c804306cc036401782a20052004c015000605440878009011e0054043808f001a00240928003002a427409a81130ef6205c0ec87c1030e02840d687cd015651f40c193e300be05549888194801303ec8c585fd002a16dc001800d0056005c3dc810f0226028401281ad0afa2054407840310aa2084004853b01d6132c268849900c602640ca85ab0c060554737862d20e604c41d380551a85002600680150006044c0128815113202842fe857d0806043c02181ad0ef60c34092808f0846069409b800900f6007c091969108c2053c983862b004239ba00bc00d2086005c012c125004900ae092800d111e410c00b8025821e010c84e40178006044c00ac0bd002e0094bb3800d011e062c186801508c2032c01781090dde18d40188ae50066034c015849b0a96549c0678603260602ea015c6e7011e062c2308029027a00fc981802b0175) (q (ReplayFast.packedGroup 3 0xc0058115000d002e31b938304e604ba003c003000200142fd806719a61184003808f044e02bc3558edf0152000c230808f000200142fd8067015e04dc00386ab258a2254462889d1032334c1138edf020204fc0b880b1023202cc05a83c325aa069c39040038002001400380090006003a004c009000a542c0004009811e0014b6b80010bf6001c03380af044e002c087813f021204dc3188001000a17ec0338655113a20641908009213602ac04280b28017042409b8631015e195444e8819044e0014001810b014e3bc40788d648013042409b8631000200142fd80670caa227440c808f000e000c09f81772136) (ReplayFast.packedGroup 0 0xebe001404780090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38557 : (runProg 6 (evenMask 217) (s38557,get4 s38557 0) p38557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h66 h69 h76 h84 h94 h96 h108 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38557 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5138 u84 84),Z859,Z859⟩,⟨Z1706,(R Z5845 u112 112),Z1706,Z1706⟩,⟨(R Z2396 u112 112),(R Z7148 u108 108),(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3739,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z5289 u120 120),Z1051,Z1051⟩,⟨Z1837,Z6390,Z1837,Z1837⟩,⟨Z2658,Z7304,Z2658,Z2658⟩⟩,⟨⟨Z476,(R Z4227 u112 112),Z476,Z476⟩,⟨(R Z1208 u32 32),(R Z5503 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u7 Z1986 7),Z6795,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,(R Z7586 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1424,(R (R Z5735 u112 112) u120 120),Z1424,Z1424⟩,⟨(R Z2186 u108 108),Z6925,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R Z7825 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3589,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z913 u66 66) u84 84),(R Z5167 u84 84),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1750,Z5978,Z1750,Z1750⟩,⟨Z2461,Z7188,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5337 u120 120),Z1088,Z1088⟩,⟨Z1894,Z6514,Z1894,Z1894⟩,⟨Z2677,Z7439,Z2677,Z2677⟩⟩,⟨⟨(R Z541 u76 76),(R Z4563 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5552 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z6829,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2901 u54 54),(R (R Z7628 u108 108) u116 116),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R Z701 u94 94),Z5043,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5762,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2233,(R Z6988 u108 108),Z2233,Z2233⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),Z5198,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1794,Z6078,Z1794,Z1794⟩,⟨(R u121 Z2547 121),Z7217,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u94 94),(R (R Z5400 u112 112) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1924,(R Z6682 u116 116),Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7475 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z560 12),Z4687,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6872 u116 116),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7719 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5067 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1585 96),Z5784,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2254,Z7050,Z2254,Z2254⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3694,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z984,(R Z5255 u120 120),Z984,Z984⟩,⟨Z1821,Z6194,Z1821,Z1821⟩,⟨Z2605,(R Z7261 u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5470 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,Z6738,Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z7512,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z628,Z4946,Z628,Z628⟩,⟨(R Z1390 u123 123),Z5698,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z7764 u108 108) u116 116),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u96 Z798 96),(R Z5096 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5812,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2326,(R Z7091 u108 108),Z2326,Z2326⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5145 u84 84) u120 120),Z877,Z877⟩,⟨Z1726,(R Z5854 u120 120),Z1726,Z1726⟩,⟨(R Z2425 u63 63),Z7157,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3754,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R (R Z5295 u112 112) u120 120),Z1058,Z1058⟩,⟨Z1851,Z6406,Z1851,Z1851⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7330 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z4247,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1235,Z5523,Z1235,Z1235⟩,⟨(R u7 Z1993 7),Z6805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2868 127),Z7591,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5021,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,Z5743,Z1447,Z1447⟩,⟨Z2194,(R Z6942 u108 108),Z2194,Z2194⟩,⟨Z3327,(R (R Z7838 u108 108) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5173 u84 84) u112 112),Z917,Z917⟩,⟨(R Z1761 u66 66),Z5998,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2472,Z7195,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z335 7),Z3799,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5371,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,(R Z6594 u116 116),Z1899,Z1899⟩,⟨Z2681,Z7448,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z547 12),(R Z4623 u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5564,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2042,Z6841,Z2042,Z2042⟩,⟨(R u57 Z2945 57),(R Z7641 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z705,(R Z5048 u120 120),Z705,Z705⟩,⟨Z1564,(R Z5769 u112 112),Z1564,Z1564⟩,⟨(R (R Z2240 u108 108) u123 123),Z6996,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3384⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3661,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z972,(R Z5215 u112 112),Z972,Z972⟩,⟨Z1802,Z6098,Z1802,Z1802⟩,⟨Z2556,(R Z7234 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z367 71),Z3833,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5409 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R Z6702 u116 116),Z1937,Z1937⟩,⟨Z2749,Z7482,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z564 12),(R Z4722 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1364,(R Z5669 u120 120),Z1364,Z1364⟩,⟨(R u57 Z2086 57),(R Z6883 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z7729 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5793 u120 120),Z1591,Z1591⟩,⟨(R u12 Z2258 12),Z7061,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3451⟩⟩,⟨⟨⟨Z269,Z3710,Z269,Z269⟩,⟨Z988,Z5266,Z988,Z988⟩,⟨Z1825,Z6306,Z1825,Z1825⟩,⟨Z2611,(R Z7276 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z428 65),(R Z4095 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5478 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1966,Z6749,Z1966,Z1966⟩,⟨(R u126 Z2818 126),Z7525,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z635,(R Z4959 u112 112),Z635,Z635⟩,⟨Z1394,Z5703,Z1394,Z1394⟩,⟨Z2138,(R Z6899 u116 116),Z2138,Z2138⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7787 u108 108),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5108 u84 84) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5825 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z7105 u116 116),Z2339,Z2339⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R Z5151 u84 84),Z885,Z885⟩,⟨Z1735,Z5864,Z1735,Z1735⟩,⟨(R u127 Z2439 127),(R Z7165 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1072 u69 69),Z5303,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1867 u116 116),(R Z6442 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2669,(R Z7360 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u12 Z499 12),(R Z4343 u112 112),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u121 Z1265 121),(R Z5535 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,(R Z7595 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5750 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2204,Z6959,Z2204,Z2204⟩,⟨Z3351,(R (R Z7849 u108 108) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R Z5178 u84 84),Z940,Z940⟩,⟨Z1765,(R Z6014 u108 108),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z7199,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3805,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5377,Z1108,Z1108⟩,⟨Z1905,Z6630,Z1905,Z1905⟩,⟨Z2685,(R Z7457 u108 108),Z2685,Z2685⟩⟩,⟨⟨(R u12 Z551 12),(R Z4659 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1316,Z5575,Z1316,Z1316⟩,⟨Z2053,(R Z6852 u108 108),Z2053,Z2053⟩,⟨(R u121 Z2951 121),(R Z7674 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5054 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5774,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2245,(R (R Z7032 u108 108) u116 116),Z2245,Z2245⟩,Z3390⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3670,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z976,Z5225,Z976,Z976⟩,⟨Z1813,Z6114,Z1813,Z1813⟩,⟨Z2576,(R Z7244 u108 108),Z2576,Z2576⟩⟩,⟨⟨Z386,Z3841,Z386,Z386⟩,⟨(R u7 Z1141 7),(R Z5424 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6720,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2761,Z7490,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z570 12),(R Z4917 u84 84),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1372,Z5678,Z1372,Z1372⟩,⟨(R u57 Z2102 57),Z6887,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),Z7749,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5082 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1597 127),(R (R Z5799 u112 112) u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2295,Z7075,Z2295,Z2295⟩,Z3469⟩⟩,⟨⟨⟨Z288,Z3716,Z288,Z288⟩,⟨Z994,Z5271,Z994,Z994⟩,⟨Z1829,Z6358,Z1829,Z1829⟩,⟨Z2620,(R Z7285 u116 116),Z2620,Z2620⟩⟩,⟨⟨Z440,(R Z4131 u84 84),Z440,Z440⟩,⟨Z1177,(R Z5488 u112 112),Z1177,Z1177⟩,⟨Z1972,(R Z6760 u108 108),Z1972,Z1972⟩,⟨Z2832,(R Z7550 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R Z647 u69 69),Z4968,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u12 Z1402 12),Z5715,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2160 u58 58),Z6904,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7798,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5127 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5832 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),Z7121,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z5158 u84 84) u112 112),Z897,Z897⟩,⟨Z1743,Z5958,Z1743,Z1743⟩,⟨(R u127 Z2444 127),Z7177,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3780,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z5320 u112 112),Z1076,Z1076⟩,⟨Z1871,Z6494,Z1871,Z1871⟩,⟨Z2673,Z7413,Z2673,Z2673⟩⟩,⟨⟨Z532,(R Z4485 u112 112),Z532,Z532⟩,⟨(R u121 Z1274 121),(R Z5544 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),(R Z6816 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2895 64),(R Z7616 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z691,(R Z5037 u112 112),Z691,Z691⟩,⟨Z1487,Z5757,Z1487,Z1487⟩,⟨Z2213,(R Z6978 u108 108),Z2213,Z2213⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5185 u84 84),Z958,Z958⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u121 Z2538 121),Z7204,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3818,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1118,Z5388,Z1118,Z1118⟩,⟨(R Z1920 u69 69),Z6654,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2719,Z7468,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z555 12),(R Z4665 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1336 u94 94),(R Z5581 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2069,(R Z6861 u116 116),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z7692,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5062 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1581 96),Z5779,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2250,Z7043,Z2250,Z2250⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z3689,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z980,Z5231,Z980,Z980⟩,⟨Z1817,(R Z6154 u108 108),Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7253 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5452,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z7500,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨Z1379,(R Z5691 u112 112),Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z6891,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3089 64),(R Z7757 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5088 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u96 Z1640 96),Z5805,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7080 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3733,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1038,(R Z5282 u120 120),Z1038,Z1038⟩,⟨Z1833,Z6374,Z1833,Z1833⟩,⟨Z2637,(R Z7292 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z459,(R Z4170 u84 84),Z459,Z459⟩,⟨(R Z1203 u32 32),(R Z5496 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1976,Z6783,Z1976,Z1976⟩,⟨(R Z2849 u63 63),Z7568,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z652,(R Z4999 u120 120),Z652,Z652⟩,⟨Z1409,(R Z5729 u120 120),Z1409,Z1409⟩,⟨Z2171,(R Z6913 u108 108),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7810 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),(R Z7133 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5141 u84 84) u112 112),Z864,Z864⟩,⟨Z1712,(R (R Z5847 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2401,Z7152,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z306 7),Z3750,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,Z5290,Z1053,Z1053⟩,⟨Z1838,(R Z6394 u116 116),Z1838,Z1838⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7305 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z485,Z4239,Z485,Z485⟩,⟨(R u96 Z1210 96),Z5504,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1987 7),Z6796,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z7588,Z2864,Z2864⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5016,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1427 96),(R Z5736 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2187,(R Z6928 u108 108),Z2187,Z2187⟩,⟨Z3321,Z7826,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u66 66) u84 84),(R Z5168 u84 84),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1752,Z5986,Z1752,Z1752⟩,⟨(R u64 Z2462 64),Z7191,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3789,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5338,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,(R Z6518 u108 108),Z1895,Z1895⟩,⟨Z2678,(R Z7440 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R Z543 u76 76),Z4583,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1282,(R Z5556 u120 120),Z1282,Z1282⟩,⟨(R u71 Z2023 71),(R Z6835 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z7632 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z5044 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5765 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6990 u116 116),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R Z5201 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1796,Z6082,Z1796,Z1796⟩,⟨(R u121 Z2548 121),(R Z7223 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3825,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1127 u94 94),(R Z5401 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1925,Z6686,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7477 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4699 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1349,Z5663,Z1349,Z1349⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6874 u108 108),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5068 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5786 u120 120),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u12 Z2255 12),(R Z7051 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3446⟩⟩,⟨⟨⟨Z247,Z3696,Z247,Z247⟩,⟨Z985,Z5256,Z985,Z985⟩,⟨Z1822,(R Z6218 u108 108),Z1822,Z1822⟩,⟨(R Z2607 u116 116),Z7262,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z6743,Z1961,Z1961⟩,⟨(R u126 Z2807 126),(R Z7518 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z629,Z4947,Z629,Z629⟩,⟨(R Z1391 u123 123),(R Z5699 u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z7766 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5099 u84 84) u120 120),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5814 u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2332,Z7096,Z2332,Z2332⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R Z5146 u84 84),Z879,Z879⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨(R Z2426 u63 63),Z7158,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3756,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1064,(R Z5296 u112 112),Z1064,Z1064⟩,⟨Z1857,Z6410,Z1857,Z1857⟩,⟨(R Z2665 u123 123),Z7346,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4287 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u57 Z1239 57),(R Z5529 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z6806,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2869 127),Z7592,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z679,(R Z5022 u112 112),Z679,Z679⟩,⟨Z1458,(R Z5744 u120 120),Z1458,Z1458⟩,⟨Z2196,(R Z6944 u116 116),Z2196,Z2196⟩,⟨Z3337,(R (R Z7844 u108 108) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5174 u84 84) u112 112),Z922,Z922⟩,⟨(R Z1762 u66 66),Z6002,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u64 Z2474 64),Z7196,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3800,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5373,Z1103,Z1103⟩,⟨Z1900,Z6602,Z1900,Z1900⟩,⟨Z2682,(R Z7449 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u12 Z548 12),Z4643,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1312 u58 58),(R Z5567 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2044,Z6843,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z7648 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z707 7),Z5049,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1565,(R Z5770 u112 112),Z1565,Z1565⟩,⟨(R Z2241 u123 123),(R Z6999 u116 116),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3385⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3663,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z973,Z5218,Z973,Z973⟩,⟨Z1803,Z6102,Z1803,Z1803⟩,⟨Z2560,(R Z7236 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z368 71),Z3835,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5412 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6710 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2755,(R (R Z7484 u108 108) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z565 12),(R Z4723 u120 120),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1365,Z5670,Z1365,Z1365⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z7732 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5073 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1592 127),Z5794,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u12 Z2260 12),(R Z7064 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3454⟩⟩,⟨⟨⟨Z270,Z3712,Z270,Z270⟩,⟨Z989,Z5268,Z989,Z989⟩,⟨Z1826,Z6310,Z1826,Z1826⟩,⟨(R Z2612 u116 116),(R Z7279 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5479,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1968,Z6750,Z1968,Z1968⟩,⟨(R Z2821 u120 120),Z7526,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z637,(R Z4963 u120 120),Z637,Z637⟩,⟨Z1396,(R Z5705 u120 120),Z1396,Z1396⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨(R u127 Z3257 127),Z7788,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5111 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5826,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z7107,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5154 u84 84) u120 120),Z887,Z887⟩,⟨Z1739,(R Z5866 u120 120),Z1739,Z1739⟩,⟨Z2440,(R (R Z7168 u108 108) u116 116),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1073 u69 69),Z5305,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6450,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2670,(R Z7390 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u12 Z503 12),Z4363,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u121 Z1268 121),(R Z5539 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2886 64),Z7596,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z685,(R Z5033 u120 120),Z685,Z685⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5754 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2206,Z6960,Z2206,Z2206⟩,⟨Z3352,(R (R Z7851 u108 108) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5180 u84 84) u120 120),Z941,Z941⟩,⟨Z1773,Z6018,Z1773,Z1773⟩,⟨(R u57 Z2512 57),(R Z7200 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,(R Z5379 u120 120),Z1109,Z1109⟩,⟨Z1908,Z6634,Z1908,Z1908⟩,⟨Z2686,Z7458,Z2686,Z2686⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4661 u112 112) u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1317,Z5577,Z1317,Z1317⟩,⟨Z2055,Z6856,Z2055,Z2055⟩,⟨(R u121 Z2952 121),(R Z7676 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5058 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5775,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u12 Z2246 12),Z7038,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3671,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z977,Z5227,Z977,Z977⟩,⟨Z1814,Z6126,Z1814,Z1814⟩,⟨(R (R Z2581 u54 54) u58 58),Z7245,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,⟨(R u7 Z1143 7),(R Z5428 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R Z6727 u108 108),Z1951,Z1951⟩,⟨Z2764,Z7491,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z4918 u84 84) u120 120),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1373,Z5685,Z1373,Z1373⟩,⟨(R u121 Z2112 121),Z6888,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,(R Z7752 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z758,(R Z5083 u84 84),Z758,Z758⟩,⟨(R u127 Z1598 127),(R Z5800 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2310,Z7076,Z2310,Z2310⟩,Z3472⟩⟩,⟨⟨⟨Z289,Z3718,Z289,Z289⟩,⟨Z996,(R Z5274 u120 120),Z996,Z996⟩,⟨Z1830,Z6362,Z1830,Z1830⟩,⟨Z2623,(R Z7287 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u12 Z452 12),(R Z4147 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1182,(R (R Z5491 u112 112) u120 120),Z1182,Z1182⟩,⟨Z1973,(R Z6762 u116 116),Z1973,Z1973⟩,⟨Z2838,(R Z7559 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z649 u69 69),(R Z4976 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1403,(R Z5722 u120 120),Z1403,Z1403⟩,⟨(R (R Z2161 u46 46) u58 58),Z6905,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7799 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5128 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),(R Z7124 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5159 u84 84),Z899,Z899⟩,⟨Z1744,Z5962,Z1744,Z1744⟩,⟨(R u127 Z2446 127),Z7179,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨Z1879,Z6502,Z1879,Z1879⟩,⟨Z2674,(R Z7419 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z535,Z4539,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5545,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z6817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2896 64),(R Z7621 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z693,(R (R Z5039 u112 112) u120 120),Z693,Z693⟩,⟨Z1490,(R Z5758 u120 120),Z1490,Z1490⟩,⟨Z2226,(R Z6980 u116 116),Z2226,Z2226⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z5187 u84 84) u120 120),Z961,Z961⟩,⟨Z1790,Z6046,Z1790,Z1790⟩,⟨(R u121 Z2541 121),(R Z7211 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3821,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨(R Z1921 u69 69),(R Z6658 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2735,(R Z7470 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u12 Z556 12),(R Z4666 u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1337 u94 94),Z5582,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6864,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2963 121),(R Z7693 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5063 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1582 96),(R Z5780 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u12 Z2251 12),Z7044,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z981,(R Z5232 u120 120),Z981,Z981⟩,⟨Z1818,(R Z6162 u116 116),Z1818,Z1818⟩,⟨Z2592,Z7256,Z2592,Z2592⟩⟩,⟨⟨(R u1 Z402 1),Z3862,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z5462,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1955,Z6734,Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z7506,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z621,(R Z4930 u112 112),Z621,Z621⟩,⟨Z1381,Z5693,Z1381,Z1381⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3090 64),(R Z7759 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z773,(R Z5090 u84 84),Z773,Z773⟩,⟨(R u96 Z1649 96),Z5807,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7083,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3735,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1044,Z5283,Z1044,Z1044⟩,⟨Z1834,Z6378,Z1834,Z1834⟩,⟨Z2651,Z7298,Z2651,Z2651⟩⟩,⟨⟨Z465,(R (R Z4177 u84 84) u120 120),Z465,Z465⟩,⟨Z1205,Z5497,Z1205,Z1205⟩,⟨Z1977,(R Z6789 u108 108),Z1977,Z1977⟩,⟨(R Z2850 u63 63),(R Z7576 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z653,Z5000,Z653,Z653⟩,⟨(R u12 Z1410 12),Z5730,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2180,(R Z6915 u116 116),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7813 u108 108) u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5134 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5841 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),(R Z7141 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,(R Z5142 u84 84),Z868,Z868⟩,⟨Z1723,(R Z5848 u112 112),Z1723,Z1723⟩,⟨Z2402,(R Z7154 u108 108),Z2402,Z2402⟩⟩,⟨⟨(R u7 Z309 7),Z3752,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R Z5292 u112 112),Z1054,Z1054⟩,⟨Z1845,Z6398,Z1845,Z1845⟩,⟨(R (R Z2661 u116 116) u123 123),Z7320,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R Z4243 u120 120),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R u96 Z1222 96),(R Z5506 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1990 7),(R Z6802 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z7589,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5018 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1433 96),Z5738,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2188 u108 108),Z6937,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3322,(R (R Z7828 u108 108) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u66 66),(R Z5170 u84 84),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1755,Z5990,Z1755,Z1755⟩,⟨Z2463,Z7192,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3792,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5360 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,(R Z6526 u116 116),Z1897,Z1897⟩,⟨Z2679,(R Z7442 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R Z544 u76 76),(R Z4593 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1288,Z5557,Z1288,Z1288⟩,⟨Z2030,(R Z6837 u116 116),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z7637,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z703 u94 94),Z5045,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1499 u125 125),Z5766,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6993,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5206,Z969,Z969⟩,⟨Z1797,(R Z6086 u108 108),Z1797,Z1797⟩,⟨(R u121 Z2550 121),(R Z7225 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3827,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1128 u94 94),(R Z5405 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1928,(R (R Z6694 u108 108) u116 116),Z1928,Z1928⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7479 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4711 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1358,(R Z5665 u112 112),Z1358,Z1358⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6876 u116 116),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7727 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5069 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5789 u112 112),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2256,Z7059,Z2256,Z2256⟩,Z3447⟩⟩,⟨⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z986,Z5260,Z986,Z986⟩,⟨Z1823,(R Z6226 u116 116),Z1823,Z1823⟩,⟨(R Z2608 u116 116),(R Z7263 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5474 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1962,(R Z6744 u108 108),Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R Z7520 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z631,(R Z4949 u120 120),Z631,Z631⟩,⟨(R Z1392 u123 123),Z5700,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2131,(R Z6897 u108 108),Z2131,Z2131⟩,⟨(R u126 Z3205 126),(R Z7768 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z811,(R Z5100 u84 84),Z811,Z811⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5820 u112 112) u120 120),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2334,Z7097,Z2334,Z2334⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3551,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z880,(R Z5148 u84 84),Z880,Z880⟩,⟨Z1732,Z5858,Z1732,Z1732⟩,⟨(R Z2427 u63 63),(R Z7159 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1067,(R Z5300 u120 120),Z1067,Z1067⟩,⟨(R (R Z1865 u108 108) u116 116),Z6430,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2667,Z7350,Z2667,Z2667⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z4303 u120 120),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R u57 Z1242 57),Z5530,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),Z6807,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2874 u120 120),(R Z7593 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z680,(R Z5026 u120 120),Z680,Z680⟩,⟨Z1461,Z5745,Z1461,Z1461⟩,⟨Z2198,(R Z6955 u108 108),Z2198,Z2198⟩,⟨Z3339,(R Z7845 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R (R Z5175 u84 84) u112 112) u120 120),Z926,Z926⟩,⟨(R Z1763 u66 66),Z6006,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2476 u46 46),Z7197,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 Z337 7),Z3801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5375 u112 112),Z1105,Z1105⟩,⟨Z1902,(R Z6614 u108 108),Z1902,Z1902⟩,⟨Z2683,(R Z7451 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u12 Z549 12),(R Z4651 u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5569 u112 112) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2047,(R Z6844 u108 108),Z2047,Z2047⟩,⟨(R u57 Z2947 57),(R Z7650 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5051 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),(R (R Z5771 u112 112) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2243,Z7016,Z2243,Z2243⟩,Z3386⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3665,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z974,(R Z5219 u120 120),Z974,Z974⟩,⟨Z1805,Z6106,Z1805,Z1805⟩,⟨Z2563,Z7238,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z369 71),Z3837,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z5413,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6713,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,(R Z7485 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z566 12),(R Z4909 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1369,(R Z5673 u112 112),Z1369,Z1369⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7742,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5076 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1594 127),(R Z5796 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u12 Z2261 12),Z7072,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3456⟩⟩,⟨⟨⟨Z271,Z3713,Z271,Z271⟩,⟨Z990,Z5269,Z990,Z990⟩,⟨Z1827,(R Z6342 u116 116),Z1827,Z1827⟩,⟨Z2613,(R Z7281 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),(R Z4123 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5485 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,Z6754,Z1969,Z1969⟩,⟨Z2825,(R Z7527 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z644,Z4964,Z644,Z644⟩,⟨(R u12 Z1397 12),Z5711,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6901,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7791 u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z833,(R (R Z5112 u84 84) u120 120),Z833,Z833⟩,⟨(R u1 Z1672 1),Z5828,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),(R Z7114 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z5155 u84 84),Z889,Z889⟩,⟨Z1740,(R Z5869 u120 120),Z1740,Z1740⟩,⟨(R u127 Z2441 127),(R Z7172 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1074 u69 69),Z5308,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6478 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2671,(R (R Z7393 u108 108) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z519,Z4379,Z519,Z519⟩,⟨(R u121 Z1270 121),Z5540,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2012 71),Z6813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z2887 64),(R Z7608 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z687,Z5034,Z687,Z687⟩,⟨Z1484,Z5755,Z1484,Z1484⟩,⟨Z2207,Z6961,Z2207,Z2207⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R Z5181 u84 84),Z942,Z942⟩,⟨Z1787,(R Z6022 u116 116),Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3808,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨Z1914,(R Z6638 u108 108),Z1914,Z1914⟩,⟨Z2689,(R Z7459 u116 116),Z2689,Z2689⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4662 u112 112) u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1322,(R Z5578 u120 120),Z1322,Z1322⟩,⟨Z2056,Z6858,Z2056,Z2056⟩,⟨(R u121 Z2953 121),(R Z7680 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5059 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R Z5776 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2248,Z7040,Z2248,Z2248⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3675,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z978,(R Z5228 u112 112),Z978,Z978⟩,⟨Z1815,Z6130,Z1815,Z1815⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7246 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1952,(R Z6729 u116 116),Z1952,Z1952⟩,⟨(R Z2766 u125 125),(R Z7497 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z599,(R Z4919 u84 84),Z599,Z599⟩,⟨Z1375,(R Z5687 u112 112),Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z6889,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3076 64),Z7753,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5085 u84 84) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u96 Z1637 96),Z5802,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7077,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3475⟩⟩,⟨⟨⟨Z293,Z3719,Z293,Z293⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨Z2632,(R (R Z7288 u108 108) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4161 u84 84) u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1183,(R Z5492 u112 112),Z1183,Z1183⟩,⟨Z1974,(R Z6775 u108 108),Z1974,Z1974⟩,⟨(R Z2846 u63 63),(R (R Z7562 u108 108) u116 116),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R Z650 u69 69),Z4977,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u12 Z1404 12),Z5723,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6906,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7801 u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5131 u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5835 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),(R Z7126 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5163 u84 84),Z908,Z908⟩,⟨Z1746,Z5970,Z1746,Z1746⟩,⟨(R Z2449 u112 112),(R Z7184 u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3783,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R Z5324 u120 120),Z1079,Z1079⟩,⟨Z1885,Z6506,Z1885,Z1885⟩,⟨Z2675,(R Z7421 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z538,(R Z4543 u120 120),Z538,Z538⟩,⟨(R u121 Z1277 121),(R Z5548 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),(R Z6825 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,(R Z7625 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z696,(R Z5040 u112 112),Z696,Z696⟩,⟨(R (R Z1495 u94 94) u125 125),Z5759,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2228,Z6982,Z2228,Z2228⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R Z5188 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,Z6058,Z1791,Z1791⟩,⟨(R u121 Z2542 121),(R Z7213 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3822,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1123 u94 94),(R Z5397 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1922 u69 69),(R Z6666 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2738,(R Z7472 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u12 Z557 12),(R Z4667 u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1339 u94 94),(R Z5584 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2078 u112 112),(R Z6865 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7695 u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5064 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5781,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u12 Z2252 12),Z7048,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,Z5233,Z982,Z982⟩,⟨Z1819,Z6174,Z1819,Z1819⟩,⟨Z2593,Z7258,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5466 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z6735,Z1956,Z1956⟩,⟨(R Z2771 u125 125),(R Z7508 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z625,(R Z4934 u120 120),Z625,Z625⟩,⟨Z1384,(R Z5695 u120 120),Z1384,Z1384⟩,⟨(R u121 Z2123 121),Z6893,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3095 u58 58),(R Z7761 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z782 u32 32),(R Z5092 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5808 u120 120),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2323,Z7084,Z2323,Z2323⟩,Z3495⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3737,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1046,(R Z5285 u112 112),Z1046,Z1046⟩,⟨Z1835,Z6382,Z1835,Z1835⟩,⟨Z2652,Z7300,Z2652,Z2652⟩⟩,⟨⟨Z472,(R (R Z4179 u84 84) u120 120),Z472,Z472⟩,⟨(R Z1206 u32 32),Z5499,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u7 Z1981 7),(R Z6791 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u63 63),Z7578,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z654,(R Z5009 u120 120),Z654,Z654⟩,⟨(R u12 Z1414 12),(R Z5733 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2183 u108 108),Z6918,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R Z7819 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5135 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5843 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),Z7146,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R Z5144 u84 84),Z875,Z875⟩,⟨Z1724,(R (R Z5850 u112 112) u120 120),Z1724,Z1724⟩,⟨Z2423,(R Z7156 u116 116),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z312 7),Z3753,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1056,(R Z5293 u112 112),Z1056,Z1056⟩,⟨Z1848,Z6402,Z1848,Z1848⟩,⟨(R (R Z2663 u116 116) u123 123),Z7322,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z4245,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5522,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),(R Z6804 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2866 127),Z7590,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5019,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5741,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2189,Z6939,Z2189,Z2189⟩,⟨Z3326,(R Z7835 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R (R Z5172 u84 84) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R Z1760 u66 66),Z5994,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u64 Z2471 64),Z7193,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z334,Z3793,Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z5361,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1898,(R Z6562 u116 116),Z1898,Z1898⟩,⟨Z2680,Z7443,Z2680,Z2680⟩⟩,⟨⟨Z545,Z4615,Z545,Z545⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5563 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2041,Z6838,Z2041,Z2041⟩,⟨(R u57 Z2941 57),(R Z7639 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z704 u94 94),Z5047,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1553,(R Z5768 u112 112),Z1553,Z1553⟩,⟨(R (R Z2239 u108 108) u123 123),Z6995,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z971,Z5214,Z971,Z971⟩,⟨Z1799,(R Z6094 u116 116),Z1799,Z1799⟩,⟨(R u121 Z2551 121),Z7227,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,Z5406,Z1129,Z1129⟩,⟨Z1931,(R Z6698 u108 108),Z1931,Z1931⟩,⟨Z2748,(R Z7481 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z563 12),Z4715,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1363,Z5668,Z1363,Z1363⟩,⟨Z2083,(R (R Z6879 u108 108) u116 116),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R (R Z7728 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5070 u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5790,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u12 Z2257 12),Z7060,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3449⟩⟩,⟨⟨⟨Z268,Z3708,Z268,Z268⟩,⟨Z987,(R Z5261 u112 112),Z987,Z987⟩,⟨Z1824,Z6294,Z1824,Z1824⟩,⟨(R Z2610 u116 116),(R Z7268 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5476,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1963,(R Z6746 u116 116),Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z7521,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z632,Z4950,Z632,Z632⟩,⟨(R Z1393 u123 123),(R Z5702 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7772 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5103 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5821 u112 112),Z1659,Z1659⟩,⟨Z2336,(R Z7103 u108 108),Z2336,Z2336⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5150 u84 84) u112 112),Z882,Z882⟩,⟨Z1734,(R Z5860 u120 120),Z1734,Z1734⟩,⟨Z2438,(R Z7163 u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z317 7),Z3759,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1070 u69 69),Z5301,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1866 u108 108),(R Z6434 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2668,Z7357,Z2668,Z2668⟩⟩,⟨⟨Z493,Z4307,Z493,Z493⟩,⟨(R u57 Z1248 57),Z5532,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),Z6808,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z7594,Z2884,Z2884⟩⟩,⟨⟨Z682,Z5027,Z682,Z682⟩,⟨(R (R Z1469 u30 30) u61 61),Z5748,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2200,(R Z6957 u116 116),Z2200,Z2200⟩,⟨Z3341,(R Z7848 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3610,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R (R Z5176 u84 84) u112 112),Z938,Z938⟩,⟨(R Z1764 u66 66),Z6010,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2507,(R Z7198 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1106,Z5376,Z1106,Z1106⟩,⟨Z1903,(R Z6622 u116 116),Z1903,Z1903⟩,⟨Z2684,Z7456,Z2684,Z2684⟩⟩,⟨⟨(R u12 Z550 12),(R Z4655 u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5570 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2052,(R Z6846 u116 116),Z2052,Z2052⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7673,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z713 7),Z5052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1575 u32 32) u63 63),(R Z5772 u112 112),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨Z2244,(R Z7029 u116 116),Z2244,Z2244⟩,Z3388⟩⟩,⟨⟨⟨Z164,Z3666,Z164,Z164⟩,⟨Z975,Z5220,Z975,Z975⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨Z2570,Z7242,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5415 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6718,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,(R Z7488 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4914 u84 84) u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1370,Z5676,Z1370,Z1370⟩,⟨(R u57 Z2100 57),Z6886,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z7743,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5081 u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1595 127),(R Z5798 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u12 Z2262 12),Z7073,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3458⟩⟩,⟨⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z992,(R Z5270 u112 112),Z992,Z992⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨Z2619,(R Z7283 u108 108),Z2619,Z2619⟩⟩,⟨⟨Z436,(R Z4130 u84 84),Z436,Z436⟩,⟨(R u71 Z1175 71),Z5486,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1971,Z6759,Z1971,Z1971⟩,⟨Z2826,(R Z7529 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z646 u69 69),Z4967,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1398,(R Z5714 u120 120),Z1398,Z1398⟩,⟨(R (R Z2159 u46 46) u58 58),Z6903,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z7792 u108 108) u116 116),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5113 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),Z7118,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R Z5157 u84 84),Z895,Z895⟩,⟨Z1741,Z5954,Z1741,Z1741⟩,⟨(R u127 Z2443 127),Z7173,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1075 u69 69),(R Z5310 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6486 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2672,(R Z7407 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z531,Z4415,Z531,Z531⟩,⟨(R u121 Z1271 121),Z5542,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2013 71),(R Z6814 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7613,Z2888,Z2888⟩⟩,⟨⟨Z689,(R Z5036 u112 112),Z689,Z689⟩,⟨Z1485,Z5756,Z1485,Z1485⟩,⟨Z2212,(R Z6969 u116 116),Z2212,Z2212⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z5184 u84 84) u120 120),Z943,Z943⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z7203,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3809,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1115,(R Z5383 u112 112),Z1115,Z1115⟩,⟨(R Z1919 u69 69),(R Z6646 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2691,(R Z7464 u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4663 u112 112) u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1328,Z5579,Z1328,Z1328⟩,⟨Z2057,(R Z6859 u108 108),Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1580 96),Z5777,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2249 12),Z7042,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3427⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3677,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z979,Z5229,Z979,Z979⟩,⟨Z1816,Z6142,Z1816,Z1816⟩,⟨(R (R Z2585 u54 54) u58 58),Z7252,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5450,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1953,Z6731,Z1953,Z1953⟩,⟨(R Z2767 u125 125),(R Z7499 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z609,Z4921,Z609,Z609⟩,⟨Z1378,(R (R Z5690 u112 112) u120 120),Z1378,Z1378⟩,⟨(R u121 Z2117 121),Z6890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z7754,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z769 12),(R Z5086 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u96 Z1638 96),(R Z5804 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7078 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3477⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3722,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1032,(R Z5278 u112 112),Z1032,Z1032⟩,⟨Z1832,Z6370,Z1832,Z1832⟩,⟨Z2635,(R Z7290 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4163 u84 84) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1195,Z5494,Z1195,Z1195⟩,⟨Z1975,Z6779,Z1975,Z1975⟩,⟨Z2848,(R Z7566 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R Z651 u69 69),Z4997,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u12 Z1408 12),(R Z5725 u112 112),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2167,Z6908,Z2167,Z2167⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7808 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5838 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),Z7132,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u66 66) u84 84),(R (R Z5165 u84 84) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2459,(R Z7186 u116 116),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨Z1893,Z6510,Z1893,Z1893⟩,⟨Z2676,Z7437,Z2676,Z2676⟩⟩,⟨⟨(R Z540 u76 76),Z4547,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1279 121),Z5549,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),(R Z6827 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z2898 64),Z7626,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z699 u94 94),Z5042,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5761 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2230,Z6985,Z2230,Z2230⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5190 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1793,Z6074,Z1793,Z1793⟩,⟨(R u121 Z2544 121),Z7215,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3823,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u94 94),(R Z5399 u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1923 u69 69),Z6670,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7473,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4683 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1340 u94 94),(R Z5656 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2079 u120 120),(R Z6867 u116 116),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7714 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5066 u84 84) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1584 96),(R Z5783 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2253,(R Z7049 u108 108),Z2253,Z2253⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3692,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z5248,Z983,Z983⟩,⟨Z1820,Z6178,Z1820,Z1820⟩,⟨Z2596,Z7259,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z6737,Z1957,Z1957⟩,⟨(R u126 Z2803 126),(R Z7510 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R Z1389 u123 123),Z5696,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2125 121),Z6894,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R Z7763 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u96 Z787 96),(R (R Z5095 u84 84) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5809,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2325,Z7085,Z2325,Z2325⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3738,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1049,Z5287,Z1049,Z1049⟩,⟨Z1836,(R Z6386 u108 108),Z1836,Z1836⟩,⟨Z2655,(R Z7303 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z473,Z4211,Z473,Z473⟩,⟨(R Z1207 u32 32),Z5501,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u7 Z1984 7),Z6793,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2862 127),(R Z7584 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨(R u96 Z1421 96),(R Z5734 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2185 u108 108),Z6923,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7823 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),(R Z5136 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),Z7147,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38557 ok38557)
