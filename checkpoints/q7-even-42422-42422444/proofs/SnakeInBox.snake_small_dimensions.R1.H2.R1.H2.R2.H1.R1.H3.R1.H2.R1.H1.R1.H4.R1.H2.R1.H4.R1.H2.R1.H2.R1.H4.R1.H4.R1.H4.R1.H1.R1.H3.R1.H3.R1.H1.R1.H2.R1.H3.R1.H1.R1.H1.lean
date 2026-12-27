import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 855771895499833376) (lf 90117)) (node (lf 2617548835) (lf 94566456442924) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 9150593979034708475980) (lf 1614019) (lf 1614019)) (node (lf 7047274597) (lf 1103473179177041956) (lf 7047274597) (lf 7047274597))) (node (node (lf 80999653353768227677749252) (lf 94566456066059) (lf 1071953475720118320) (lf 80999653353768227677749252)) (node (lf 10920940896786848202788) (lf 9150666023434607001652) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13490495625) (lf 136347898544218) (lf 13490495625) (lf 13490495625)) (node (lf 16175186096) (lf 138001058168888) (lf 16175186096) (lf 16175186096))) (node (node (lf 46732801187861) (lf 117656200593419) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879678096) (lf 1008908577555349562) (lf 11879678096) (lf 11879678096)) (node (lf 14430150867) (lf 1130534357481406472) (lf 14430150867) (lf 14430150867)) (node (lf 137455329837244) (lf 882780300735184904) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 837756402579759242) (lf 9150539909450900865052) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120639543) (lf 117656200593472) (lf 8120639543) (lf 8120639543)) (node (lf 105785658228184424395685918) (lf 1130494776001740822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522845) (lf 8781559983183671934988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7231916400593078714404) (lf 1204363)) (node (lf 6778363941) (lf 8264961099116549947444) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 1026937269984641108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032777) (lf 137999715991588) (lf 8121032777) (lf 8121032777))) (node (node (lf 253963) (lf 1053942377691824182) (lf 999900279326097464) (lf 253963)) (node (lf 837764100167843978) (lf 918834384642506806) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 8855491123045232099428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 1130534361507938372) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 136347898544139) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 1008908577555562554) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 1103483073171226636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 666609716033650700) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 1053928083168247836) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 1080989262411497536) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 137998776467478) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 6789149498030877360148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 792724800862027814) (lf 4630814725)) (node (lf 1368103) (lf 1080962874132135988) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1117009264277127252) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126029114627145898) (lf 1130534359494672422) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 3288473613) (lf 116557561364544) (lf 130849266532440) (lf 3288473613)) (node (lf 103915728511147) (lf 918834385582129206) (lf 103915728511147) (lf 103915728511147)) (node (lf 120960038027460) (lf 1130480481410842632) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147479) (lf 16442523736) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 8633886960198017777692) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 954873077803057216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1103466581033435156) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 6125039685380314759180) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 7379535393577343860780) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 918844283602698312) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 6272631657866327261206) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 7231916403891613597738) (lf 9740205138888510980100)) (node (lf 3825606695) (lf 963869284760207412) (lf 3825606695) (lf 3825606695)) (node (lf 117661570236610) (lf 1080981566769725526) (lf 117661570236610) (lf 117661570236610)) (node (lf 132507192090831) (lf 138000521101360) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1543675923) (lf 8456241163) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 9150593966940080570422) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 1103483072902791176) (lf 1958095) (lf 1958095)) (node (lf 8121032793) (lf 6494001586253917896712) (lf 8121032793) (lf 8121032793))) (node (node (lf 101165137297544) (lf 1035913683047809052) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642841255) (lf 963886874261880896) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 1130514567077117972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 7453250294686092181516) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 94566456229932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 9150611991234194735176) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 1130504672277626912) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 6789149501329412243482) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 1071944679627227168) (lf 155655)) (node (lf 11476967587) (lf 8855464070661142249516) (lf 11476967587) (lf 11476967587)) (node (lf 1663171) (lf 9150611993433217990732) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 1130500274499485732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 1026919677798285323) (lf 855785090176237624) (lf 112711552868493)) (node (lf 32438747504683) (lf 7379535399074901999670) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 8634112177562782056544) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 134702925742142) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 8456454155) (lf 10537312403) (lf 10537312403)) (node (lf 16107577488) (lf 1080966172667019322) (lf 16107577488) (lf 16107577488)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 1071931485487693832) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 963856090620674076) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705081) (lf 128649974726720) (lf 8120705081) (lf 8120705081)) (node (lf 123160269340878) (lf 1103483073842315286) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277089) (lf 1071933684510949388) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3391845) (lf 8781442902787499622436) (lf 1597587)) (node (lf 99517413499043) (lf 837768491032854580) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 8855446078252865290324) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 1130500274633703462) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 102263910039610) (lf 999903577189843006) (lf 647215)) (node (lf 1053944578863022218) (lf 1008906378532094006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 1080989263351119972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 10256777031044682629126) (lf 774704902110019612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 102263037837370) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 6862999537914772619308) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 1080990361923141696) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313184) (lf 1103472078994309146) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 8781442893991406600212) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 828753596270444582) (lf 13221568645)) (node (lf 6912663591) (lf 8265042163909842763828) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 8412724221582542372950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 1130507971483648042) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 123151745286151) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 918834387998048310) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960037978252) (lf 1130485978969063432) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523800631) (lf 1130534363252768862) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 7527091322972686172188) (lf 10134659209) (lf 10134659209)) (node (lf 34638441930775) (lf 1053952271081603136) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332425) (lf 1103472078591655956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 720652913172807692) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 9150539933640156676168) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 137999044771866) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 6494019608349008805910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3383707) (lf 7010591503803715354666) (lf 1138699)) (node (lf 7046897703) (lf 9150593965840568942644) (lf 7046897703) (lf 7046897703)) (node (lf 126458200178882) (lf 1117015860944044122) (lf 126458200178882) (lf 126458200178882)) (node (lf 1080995317913796814) (lf 1130534360165761072) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 1008916274136809483) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1103489669972656136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543862660726840) (lf 8781397851398063046664) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50029725442067) (lf 85770363207708) (lf 50029725442067) (lf 50029725442067)) (node (lf 7010591510958326464662) (lf 1035944469373550656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 137998642118676) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 792710507210866700) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808796176) (lf 9150485875051465343020) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819284126) (lf 1035937873914544200) (lf 12819284126) (lf 12819284126)) (node (lf 13208400238713586335782) (lf 1103492970118201376) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3457357) (lf 828746999737548826) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 8781397866791225835556) (lf 286739)) (node (lf 12013854883) (lf 9150638997438796218412) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1035940072937799756) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 1103489671851704356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7526974222789667537028) (lf 837769590141796359) (lf 882806689014251576) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 8264979114614571089974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1053965466563592288) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312389) (lf 123154631475296) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 900822188511789114) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1130491476795719692) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040449) (lf 6051198665889813790732) (lf 1040449) (lf 1040449))) (node (node (lf 10477894764999764770828) (lf 9150593952646429409308) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711622837) (lf 1026943867054456896) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926440472734) (lf 1103489670912180246) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 693635713455046676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3539301) (lf 855774095059959844) (lf 872488965)) (node (lf 125906229502117) (lf 918833285130879028) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 8855464092651374805076) (lf 117111747322053) (lf 117111747322053)) (node (lf 13355938164155175485482) (lf 1130514568285077542) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695889) (lf 1053944576715079738) (lf 107759119564868) (lf 1695889)) (node (lf 24741897609229) (lf 1080963973643763766) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 9150666050922397696102) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 134705073340496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546515) (lf 8264916049926136627228) (lf 10671546515) (lf 10671546515)) (node (lf 1387139475112755220) (lf 9150620990736868098106) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134423) (lf 1103503963892465676) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 6789077436038792790028) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 8855247897879028072492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150619963546) (lf 1117021358502264896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 1103475377529241626) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 855765300040679444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 8781478932684030279718) (lf 11074183301)) (node (lf 15436406946) (lf 9150503893848021368884) (lf 15436406946) (lf 15436406946)) (node (lf 14430052547) (lf 1008923972731666518) (lf 14430052547) (lf 14430052547)) (node (lf 69826438324327) (lf 134701583630378) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 125353654517824) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 9150548930943806783542) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1130491476527284232) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376969) (lf 7527109337371195686940) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730989123407855654) (lf 954875276826345536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1103475377126588436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 738667310608580620) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 954857684640202796) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 963880279876485192) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134550210374361710628) (lf 1103472079396962336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 6125039693076896153626) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 85771235622940) (lf 7010591507102250238000) (lf 614411)) (node (lf 7046832165) (lf 1026919679543509044) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 1080990361923141722) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 1103492971728814136) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1117004867103031372) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 137997836746760) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712106168) (lf 8781442887394336833544) (lf 16712106168) (lf 16712106168))) (node (node (lf 85231410240267290920763402) (lf 9150485866255372320796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 116556688949312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 828739302619283468) (lf 3162395) (lf 3162395))) (node (node (lf 123705863954589) (lf 7896161321232462676012) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592313) (lf 1117002667207360584) (lf 4362592313) (lf 4362592313)) (node (lf 15504007335) (lf 134700912541728) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 8781505947684724785178) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 765702101975515172) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1116987274044571692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8265105231896812109908) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258185) (lf 137999715794980) (lf 7047258185) (lf 7047258185))) (node (node (lf 139275) (lf 918834388870463542) (lf 101162049732664) (lf 139275)) (node (lf 102815948431523) (lf 8855274924974350483510) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 8634112179761805312100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 134703328395332) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 126452293746699) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 954865384040333370) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 1130494775330652172) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 925793) (lf 6789068428839538032652) (lf 925793) (lf 925793))) (node (node (lf 88521223397525) (lf 9150620974244193681436) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629418) (lf 1117015860944044096) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 134700241453078) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 720657310145576980) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3539303) (lf 1071946878650482724) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1008905279020466228) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 9150621005030519259220) (lf 125907571875973) (lf 125907571875973)) (node (lf 129207851638955) (lf 137999850078246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 113260302041226) (lf 112155286831115) (lf 1071967769371410506) (lf 113260302041226)) (node (lf 1351106279510458380) (lf 8265042165009354391606) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920055308) (lf 1080992561886003306) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007221) (lf 134706147213392) (lf 2007221) (lf 2007221))) (node (node (lf 14429708439) (lf 9150359765465805717532) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1053944575842664506) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650839) (lf 1103512759985618956) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 819749694476828716) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 136347898544192) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 1130504671874973722) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7010456384819777716246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3408249) (lf 999890383050309670) (lf 188423)) (node (lf 3288653861) (lf 9150539922645040398388) (lf 3288653861) (lf 3288653861)) (node (lf 15503909065) (lf 9150621006130030886998) (lf 15503909065) (lf 15503909065)) (node (lf 69826438291503) (lf 1130534359763107882) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456905) (lf 128652189450304) (lf 11879456905) (lf 11879456905)) (node (lf 846771849111306380) (lf 1053942375477100598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695947) (lf 1130494775062216712) (lf 1695947) (lf 1695947)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 837755301054070812) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091751) (lf 1035940071326974016) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1103486372243030036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 6789149493632830849036) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 1035922479140831276) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 9150593976835685220424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 134155788370116) (lf 1103475377931894816) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 720660609754202138) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1663115) (lf 94567328645164) (lf 8781478938181588418608) (lf 1663115)) (node (lf 3825606665) (lf 1035926878798266420) (lf 3825606665) (lf 3825606665)) (node (lf 57730333810761) (lf 1117021358502264922) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161873) (lf 134702523154488) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161240211) (lf 116556688949259) (lf 14161240211) (lf 14161240211)) (node (lf 7583703085) (lf 1116992771602710582) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 1130525561388253192) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 828737105206640648) (lf 2056381) (lf 2056381))) (node (node (lf 102814874558611) (lf 9150503880653881835548) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825655861) (lf 1035945568885194816) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451415) (lf 1130491477466808342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 7453340366678639755276) (lf 3326235) (lf 3326235))) (node (node (lf 123705863938193) (lf 8486466138791496826924) (lf 123705863938193) (lf 123705863938193)) (node (lf 35737953509409) (lf 1117004865827717196) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 134700912672800) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 7010510433512864399392) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 855771896036704288) (lf 155653)) (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1008918475173527628) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1130494776941264932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 819754097556504628) (lf 1071953475720249392) (lf 81000833945388945089052676)) (node (lf 10920940896786177097736) (lf 1080962875072053300) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 13490487432) (lf 8486529217773582450784) (lf 13490487432) (lf 13490487432)) (node (lf 16175186096) (lf 1130534360702631992) (lf 16175186096) (lf 16175186096))) (node (node (lf 10182836931262867980292) (lf 123154631229530) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16107577516) (lf 1026922976333267002) (lf 16107577516) (lf 16107577516)) (node (lf 14295916739) (lf 1103463281961631756) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 74772696924168) (lf 8523735135) (lf 8523735135))) (node (node (lf 837755303000948874) (lf 954848891365916700) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362543157) (lf 123151745499200) (lf 4362543157) (lf 4362543157)) (node (lf 105785658223678075989245982) (lf 1103475377260806166) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178785) (lf 76972793921548) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3342687) (lf 792723699739787300) (lf 1335435)) (node (lf 3557072901) (lf 8855256909476329340980) (lf 3557072901) (lf 3557072901)) (node (lf 97926681115943860034904068) (lf 1117009263874228308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205487820872) (lf 1103512761596231716) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 385035) (lf 1116992772475125814) (lf 1071957873766760504) (lf 385035)) (node (lf 1053936882281627786) (lf 954863182198341686) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9150639028225121796196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 134703731048522) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 136348771008632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1053944574500356154) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 1130507969470382092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 666609716570521612) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 9150666010240467468316) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399583387) (lf 1117018059967332416) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101313244) (lf 1130534358420930582) (lf 15101313244) (lf 15101313244)) (node (lf 3375405) (lf 747678908983590932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 7010591501604692099110) (lf 9463472261)) (node (lf 3691307043) (lf 1116991671687970868) (lf 3691307043) (lf 3691307043)) (node (lf 8412670172896167502018) (lf 1080981565830021206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444022773874507946) (lf 1130500274902138922) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957261) (lf 117653516058635) (lf 1071978764487688286) (lf 5435957261)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713499443340) (lf 1103463281693196296) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 138004682096728) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 810733703289798684) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 963880277192015936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 1130488178797658132) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 7527109346167288709164) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 7896161336625625464904) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 134700509823002) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 6493992586751244533782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 792726998274670634) (lf 13490004101)) (node (lf 3288653833) (lf 1116991671688183860) (lf 3288653833) (lf 3288653833)) (node (lf 126457663258818) (lf 1117010363788755030) (lf 126457663258818) (lf 126457663258818)) (node (lf 132507192058063) (lf 138000521166896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 9329164352) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1008906380545622070) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1130504670667014152) (lf 16040845519) (lf 16040845519)) (node (lf 8121032761) (lf 6789149491433807593480) (lf 8121032761) (lf 8121032761))) (node (node (lf 101165808402568) (lf 1053928081825726492) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015642841239) (lf 116554273030208) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 134700107169812) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 765688908372852748) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 7822320301741961707564) (lf 1318945) (lf 1318945)) (node (lf 105015844192414) (lf 1026930674659786824) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029942616103) (lf 1103486373048336416) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 6494019610548032061466) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 6494001601647080685604) (lf 548871)) (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 1728707) (lf 1026932873683042380) (lf 1728707) (lf 1728707)) (node (lf 8121032807) (lf 1103483074781839396) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552835717) (lf 1080962874132037643) (lf 855785091249979448) (lf 112711552835717)) (node (lf 58827026571307) (lf 7527109351664846848054) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829040083011) (lf 8855473106447699329120) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 138001460625470) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 9329164378) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 1116994970222854202) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 1103466580496564236) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1040505) (lf 5534689831825006821388) (lf 1040505) (lf 1040505))) (node (node (lf 18143888236557) (lf 1008892084881145884) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 131948912263232) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926440472734) (lf 1130504671606538262) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326241) (lf 6125012668180596998164) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7010591500505180471332) (lf 1597603)) (node (lf 125905692565667) (lf 8633913994989921583156) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 1103483074916057126) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 918836587893719098) (lf 104460584681534) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1026920777310011446) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1117018060370149476) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 138002266128458) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238822162438) (lf 7379472334386467536924) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387139475112869924) (lf 8412724206189379584058) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 134699570298892) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 6051207673089068548108) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 810742495222071340) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 1117019159478976576) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101296800) (lf 1130493676758532122) (lf 15101296800) (lf 15101296800)) (node (lf 3309873) (lf 828743701202665492) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 828753596807315494) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8412616116499787612212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 8634085150467459645526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929871) (lf 1130514568553513002) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288604689) (lf 123151745286155) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 8265096208204882935862) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1103466580228128776) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 138004682096744) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 9150404801462079504412) (lf 12416376981) (lf 12416376981)) (node (lf 31339772698647) (lf 1080973869248479296) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 1130493676355878932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 6493992581253686394892) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 837764097147093036) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 963880277460566088) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 1130525562596212762) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8781478923887937257494) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 9328656391) (lf 7453313361573549899818) (lf 106507)) (node (lf 7046750217) (lf 1008905281033994292) (lf 7046750217) (lf 7046750217)) (node (lf 1646665) (lf 123153758814298) (lf 1646665) (lf 1646665)) (node (lf 131957436268750) (lf 1103486374658949176) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 9150620988537844842550) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1103492968507588616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712122612) (lf 6789194527430081380360) (lf 16712122612) (lf 16712122612))) (node (node (lf 50031738724379) (lf 7527172387765978988572) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 1053958868151468096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1103503964429336596) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7010591487311040937996) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164884652048) (lf 900814491930394668) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015844192414) (lf 1053952272424058952) (lf 105015844192414) (lf 105015844192414)) (node (lf 13208400242012188368934) (lf 1130514567882424352) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3490125) (lf 828747000811290650) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 6789167521225479897124) (lf 548883)) (node (lf 15235080355) (lf 1053936879261270060) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 7584161893) (lf 1103492970386636836) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046280383705464964) (lf 837769595577647158) (lf 8781532985775163473976) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 8412553067204515938358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 9150666047623862812768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 138001460822078) (lf 2023669) (lf 2023669))) (node (node (lf 12147990677) (lf 1035953267949748324) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 918836584605384762) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 1103472078054785036) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991345) (lf 6124985642184786214924) (lf 991345) (lf 991345))) (node (node (lf 1279039888305635340) (lf 1008892086894460956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136351858475188) (lf 1035951066443415616) (lf 136351858475188) (lf 136351858475188)) (node (lf 122609909481630) (lf 1130514567211335702) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408169) (lf 8781343814799604269076) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 8191210142822503530532) (lf 1409359877)) (node (lf 125905692565637) (lf 954862082686713908) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 9150611997831264501844) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411962059) (lf 134701315129382) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 1071964470836527172) (lf 1302667)) (node (lf 26941055082509) (lf 1116992771199598646) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1080990362862747750) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 138003608223824) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 8412490002516081475612) (lf 12282159251) (lf 12282159251)) (node (lf 101716973740197) (lf 1035930177333149754) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716439) (lf 1130525561656688652) (lf 16577716439) (lf 16577716439)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 9150395803058917769260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224218816401005428890) (lf 128651317035072) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 1130496975293464602) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 909808493958610964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 855775195645329446) (lf 13221666949)) (node (lf 126456052375714) (lf 918833288486420532) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503794371) (lf 8855464093750886432854) (lf 15503794371) (lf 15503794371)) (node (lf 61030076833871) (lf 138000118513706) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10805715085) (lf 126450682822667) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580123812) (lf 963870384271835190) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 630578721601978376) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805747849) (lf 837755298638151708) (lf 10805747849) (lf 10805747849)) (node (lf 93696104730989123407855638) (lf 963882476215304256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495457864) (lf 1130496974890811412) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244303) (lf 738667311682322444) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 963864884029161516) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705583) (lf 1008916274136957000) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603336999258325028) (lf 1130493677161185312) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 828759093828583472) (lf 1155211)) (node (lf 3825508361) (lf 8634112153373526245428) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745221) (lf 1117019159478976602) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 1130514569493037112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 963886877818667092) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 1053942376819408950) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 134699301928968) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 7231952413996934955016) (lf 2056427) (lf 2056427))) (node (node (lf 85232590831888008332066826) (lf 7822338307344378200092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 117653784674368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 1103466581167652886) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 828739303156154380) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 9150539918246993887276) (lf 15100813471) (lf 15100813471)) (node (lf 35738356162593) (lf 9150539935839179931724) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 137999447425056) (lf 16577847527) (lf 16577847527)) (node (lf 3260753) (lf 6493992592248802672672) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 765702102512386084) (lf 1204357)) (node (lf 1351717) (lf 819754092523339828) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8412679184486756958292) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 134701180977188) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139271) (lf 954863182198259723) (lf 1071957873766563896) (lf 139271)) (node (lf 129204227498147) (lf 9150422830154240180278) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 8855473108646722584676) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 134703328460868) (lf 2007219) (lf 2007219))) (node (node (lf 14295670933) (lf 1117021359777448042) (lf 14295670933) (lf 14295670933)) (node (lf 12550856883) (lf 963872580879171642) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103475376589717516) (lf 117112149942421) (lf 117112149942421)) (node (lf 925761) (lf 7010429357724455305228) (lf 925761) (lf 925761))) (node (node (lf 88521223397517) (lf 1035913684658733084) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629402) (lf 123153758814272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 137998776336406) (lf 6510338129) (lf 6510338129)) (node (lf 3195179) (lf 720657311219318804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 6789167522324991524902) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1026919677798383668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1035944470984310868) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126030764498763978) (lf 1103503965637296166) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1187857) (lf 112159514787904) (lf 6980042832) (lf 1187857)) (node (lf 1351104630041640972) (lf 9150485880549023481910) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849541) (lf 1117021358905032810) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 138004682096720) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 774704906270769180) (lf 14429905047) (lf 14429905047)) (node (lf 103915996881045) (lf 9150666026733141884986) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 1130534357749841932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 7231817308207136849932) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 9150404810258172526636) (lf 2214846487) (lf 2214846487)) (node (lf 12685107357) (lf 918844281186779208) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 1103486372645683226) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 8191048005539336503318) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3449251) (lf 1071947978162110502) (lf 319495)) (node (lf 3825524773) (lf 954862085505450036) (lf 3825524773) (lf 3825524773)) (node (lf 14430101699) (lf 1035945570495938646) (lf 14430101699) (lf 14430101699)) (node (lf 110621361578709332299202606) (lf 1130504673351368752) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 131948912050187) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580074636) (lf 1116992771199811638) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 1103475376321282056) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 6789140484234552836104) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302433935496) (lf 954848888547180572) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 1080976068271767616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 1130507970007253012) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 7010510422517748121612) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 1053936877918748716) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 1008916276150272072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 134155788370084) (lf 1130496975696117792) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227973) (lf 8781370839695903424538) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155085) (lf 94564040146951) (lf 7231979457584931782704) (lf 1155085)) (node (lf 7046897713) (lf 8855491096656953032756) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852041) (lf 128651317035098) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454063665) (lf 1103503966845255736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1008923973604081750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834161) (lf 900822184887844922) (lf 7583834161) (lf 7583834161)) (node (lf 5839151171) (lf 134699302060040) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 855758702970912776) (lf 2007261) (lf 2007261))) (node (node (lf 102815008776339) (lf 7896161312436369653788) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 1053959967663112256) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451359) (lf 1103472078725873686) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 882782499758440460) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 8855401020266358947884) (lf 15100813457) (lf 15100813457)) (node (lf 4362477601) (lf 112158642487372) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243941) (lf 137999447556128) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 6789194540624220913696) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3473751) (lf 8191210140623480274976) (lf 286725)) (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1103475378200330276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 98960341893131) (lf 7453340390867895566392) (lf 81000834017446539126980612)) (node (lf 10920940896786848186376) (lf 1116991672091082804) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 1974448) (lf 1130511271360757822) (lf 1974448) (lf 1974448))) (node (node (lf 10182981046450943836164) (lf 128652189450330) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131953275011216) (lf 1035930175722225722) (lf 131953275011216) (lf 131953275011216)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 74773770665992) (lf 8523735103) (lf 8523735103))) (node (node (lf 837756402512576650) (lf 8265105201110486532124) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524816023605) (lf 125351037190208) (lf 66524816023605) (lf 66524816023605)) (node (lf 123710025162959) (lf 1130496975025029142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 1071933684510752780) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3514795) (lf 792723700276658212) (lf 1597579)) (node (lf 6778429477) (lf 9150404814656219037748) (lf 6778429477) (lf 6778429477)) (node (lf 112713432342723) (lf 116556688998484) (lf 112713432342723) (lf 112713432342723)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 100064887291958) (lf 104459510874174) (lf 385055)) (node (lf 1053944578930204810) (lf 963870381587300406) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1053955576194228362) (lf 1053967665586847844) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2056419) (lf 138002265931850) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 1080966172667232314) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 1103489670241091596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 8191020978444014092300) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 1080949680932519964) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 125352782102592) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709958095008) (lf 1103469879971020826) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457325) (lf 7010555462912068419604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 3691372583) (lf 98964502741044) (lf 3691372583) (lf 3691372583)) (node (lf 7822338331541218279556) (lf 1117010363385856086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 1103483075184492586) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 6040322059) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 8486421108292781178934) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960038027404) (lf 1130484879457419272) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523800679) (lf 134705073422430) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870386419851410) (lf 6863008536317934354460) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1499191) (lf 1026930672914726976) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1103469879568367636) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 7231844329804901122060) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 7896044227642150830124) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 8265096218100487585864) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 137999044706330) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 6789149499130388987926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490069641) (lf 3219847) (lf 792726998811541546) (lf 13490069641)) (node (lf 7046832167) (lf 98964502954036) (lf 7046832167) (lf 7046832167)) (node (lf 126458200129730) (lf 1053965465221333082) (lf 126458200129730) (lf 126458200129730)) (node (lf 131407411994831) (lf 1130525564072607792) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 918844284475113544) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 1026920779055136822) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1103486371437723656) (lf 53331750395977) (lf 53331750395977)) (node (lf 8120901689) (lf 7010510420318724866056) (lf 8120901689) (lf 8120901689))) (node (node (lf 101165808386184) (lf 1080949679992602652) (lf 101165808386184) (lf 101165808386184)) (node (lf 100617327796375) (lf 1008922871206674496) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 137998642053140) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749213) (lf 7896107278036934131756) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819316918) (lf 8855473093253559795784) (lf 12819316918) (lf 12819316918)) (node (lf 13208400242012188368994) (lf 1130507970812559392) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3260747) (lf 7010528444612839030810) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 6789149506826970382372) (lf 155659)) (node (lf 15235063971) (lf 9150620983040286703660) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 8855473095452583051340) (lf 1859779) (lf 1859779)) (node (lf 7047274569) (lf 1103486373316771876) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552966797) (lf 1116991672963498036) (lf 7453367412465659838520) (lf 112711552966797)) (node (lf 58827831877675) (lf 7896044233139708969014) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1035951068054077536) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 134702925807678) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 1117015862219309152) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 102263037624378) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130488178260787212) (lf 1744981) (lf 1744981)) (node (lf 1040497) (lf 5682263784414951669772) (lf 1040497) (lf 1040497))) (node (node (lf 15944730714125) (lf 85770363420700) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 136347495645248) (lf 136901614297269) (lf 136901614297269)) (node (lf 123160269340830) (lf 1103486372377247766) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950750852) (lf 3457381) (lf 828752498369429540) (lf 873787397950750852)) (node (lf 125906229436579) (lf 837768495193604148) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1008922873220038740) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 1130504672680280102) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 102263910252602) (lf 107758045757508) (lf 1187979)) (node (lf 26941055131685) (lf 1035927976698970166) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9150639029324633423974) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965446) (lf 7895981168451274506268) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387139475112869908) (lf 1008908579568877626) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12618104422856315822162) (lf 137998105182220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3285391) (lf 6272568601973985820684) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 810742496966901804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029098) (lf 126452293746752) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1103473178505953306) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8781478922788425629716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 8191183122324250886182) (lf 11074117765)) (node (lf 127005875298467) (lf 9150485879449511854132) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 8855446079352376918102) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574823) (lf 134701583564842) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 123154631229504) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 9150539923744552026166) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1130488177992351752) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 5460866824533992112136) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764233) (lf 819740902544556060) (lf 10805764233) (lf 10805764233)) (node (lf 30239992635415) (lf 1117002666804314176) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 1103473178103300116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 6789140486433576091660) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 900814488306450476) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 8265105225299742343240) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727339076) (lf 137999044902938) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244351) (lf 8191210135125922136086) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 819740903416971292) (lf 828755796904312874) (lf 221195)) (node (lf 3825606693) (lf 8855464075059188760628) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852101) (lf 1117018059967332442) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235982) (lf 1130507972423172152) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013707411) (lf 112159514902604) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 1035927978309894198) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 1130514566271811592) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708437688) (lf 7010555456314998652936) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738740763) (lf 8265042150715703230492) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 1080980466318344256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 1130525562193559572) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 7231952416195958210572) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207516225552) (lf 9150503889449974857772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356228145) (lf 9150666034429723279432) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911075) (lf 134700912476192) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 7453340374375221149722) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 7010528450110397169700) (lf 548899)) (node (lf 12013887651) (lf 9150666019036560490540) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1080976069211586636) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 1130514568150859812) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 100059853537291) (lf 909828285167910968) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 8486340043499488362550) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1080987064327864416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 1130534361105285182) (lf 2056437) (lf 2056437))) (node (node (lf 14295474325) (lf 1117018061242564708) (lf 14295474325) (lf 14295474325)) (node (lf 12550840499) (lf 9150503897146556252218) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 1130493675819008012) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991329) (lf 6272559594774731063308) (lf 991329) (lf 991329))) (node (node (lf 1279038238836817932) (lf 9150611967044938924060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 1053965465221333056) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 134700241387542) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 6125039689778361270292) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 855774096133701668) (lf 2483101701)) (node (lf 125906229436549) (lf 963869282075672628) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1026937271729553492) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407411962027) (lf 137999850012710) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 102263910547514) (lf 999910174259544138) (lf 1695883)) (node (lf 11068262641749675245580) (lf 100064014368822) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104516) (lf 1117019159881777254) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007269) (lf 16442523728) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 8486276978811053899804) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 8855491099955487916090) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 134699570495500) (lf 14967038103) (lf 14967038103)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 810742499382820908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 1117024657037197376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 1130500273828397082) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 1071938082557460500) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 882796793409601574) (lf 13221798021)) (node (lf 15436529831) (lf 7896161325630509187124) (lf 15436529831) (lf 15436529831)) (node (lf 14430101705) (lf 9150611998930776129622) (lf 14430101705) (lf 14430101705)) (node (lf 69826438324303) (lf 1130525563669954602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456909) (lf 128649974513671) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 1008906378532306998) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7010456377123196321800) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458901) (lf 8412553052910864777244) (lf 12416458901) (lf 12416458901)) (node (lf 93696104730988573316399126) (lf 1008918473160097856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987498056) (lf 1130500273425743892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260687) (lf 8781388846397831544844) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 1008900880973955116) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672815) (lf 109959619231816) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727093284) (lf 1103473178908606496) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 85770362912779) (lf 8191183127821809025072) (lf 1269899)) (node (lf 7046897701) (lf 8855473082258443518004) (lf 7046897701) (lf 7046897701)) (node (lf 48933166948361) (lf 126452293746778) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210993) (lf 134702523088952) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 9150666024534118629430) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 137997836812296) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 7453313342881852227592) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897477251082) (lf 8265060165114212745244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 1008923970718318656) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1130488178931875862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 828739304229896204) (lf 3244315) (lf 3244315))) (node (node (lf 10805813393) (lf 954857687458938924) (lf 10805813393) (lf 10805813393)) (node (lf 4362592305) (lf 954875279644983372) (lf 4362592305) (lf 4362592305)) (node (lf 16040911015) (lf 1103503965234642976) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 7010501426313609642016) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 765702103586127908) (lf 1335429)) (node (lf 3557072931) (lf 7527091336166825705524) (lf 3557072931) (lf 3557072931)) (node (lf 46734412128261) (lf 8855401042256591503444) (lf 46734412128261) (lf 46734412128261)) (node (lf 8121098345) (lf 1103503965503078436) (lf 8121098345) (lf 8121098345))) (node (node (lf 253969) (lf 100064886997046) (lf 101162049798200) (lf 253969)) (node (lf 129205167038635) (lf 837769594705231926) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 9150621013826612281444) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056439) (lf 1130525565414785092) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 1117024658312331376) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 8265105217603160948794) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 1130496974353940492) (lf 121510330671253) (lf 121510330671253)) (node (lf 794689) (lf 7231790286609372577804) (lf 794689) (lf 794689))) (node (node (lf 86322065875085) (lf 8855491083462813499420) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 1035953265466703936) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 1130525562327777302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 8781370836397368541204) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 6789194543922755797030) (lf 4630618117)) (node (lf 1026919682161262724) (lf 1035926877187342388) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 9150666041026793046100) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126030764498763946) (lf 1130525563401519142) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1140957193) (lf 116553870213127) (lf 1071978764487606352) (lf 1140957193)) (node (lf 1351106279510409228) (lf 900819989488533558) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 1117024657439916144) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 134705073340504) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488019) (lf 810733699129049116) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 1080966173606936634) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1103464382010146836) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 693631314334793740) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 819749698637578284) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 8412634141893413404744) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 1130507970409906202) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 8781343815899115896854) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3473785) (lf 6789194546121779052586) (lf 1122313)) (node (lf 2617548809) (lf 8265105214304626065460) (lf 2617548809) (lf 2617548809)) (node (lf 15503909059) (lf 1053959969005453398) (lf 15503909059) (lf 15503909059)) (node (lf 110621361574202983892762670) (lf 1130507971886301232) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 792721505079361672) (lf 136347495432203) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719403) (lf 100064014581814) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 738665112659066888) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 87970997764232) (lf 85767947288604) (lf 87970997764232) (lf 87970997764232)) (node (lf 101717107859607) (lf 1117004865827602496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 1103489670777962516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7231871351402665394188) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 1080958476085624876) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608588390430) (lf 8486529204579442917448) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 1130500274231050272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260741) (lf 6272631660065350516762) (lf 3260741) (lf 3260741)))) (node (node (node (lf 24740152582149) (lf 94567328858156) (lf 855780693203468336) (lf 24740152582149)) (node (lf 7046832137) (lf 9150639001836842729524) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874249) (lf 1117024657037197402) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974510) (lf 1130525564609478712) (lf 1974510) (lf 1974510))) (node (node (lf 1220629) (lf 1026938372113596502) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 963872580610555962) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107586627) (lf 137997836943368) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 882780299124572168) (lf 2007229) (lf 2007229))) (node (node (lf 6862900449933387776138) (lf 8265096193911231774748) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543159) (lf 1080981565829988416) (lf 4362543159) (lf 4362543159)) (node (lf 105784551419033653416149022) (lf 1130493676490096662) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 909804095912099852) (lf 3440925) (lf 3440925))) (node (node (lf 1008894837821505680) (lf 1053936877918961708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1103512761327796256) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 7010591498306157215776) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 87967910264864) (lf 548869)) (node (lf 11208532131) (lf 1008900882987483180) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 8855464088253328293964) (lf 15235326147) (lf 15235326147)) (node (lf 7584161895) (lf 1130496975964553252) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000834017453136398098442) (lf 98965375156276) (lf 855785089639366712) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 837769590544482358) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 1026943868799320160) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 1130514569895690302) (lf 974947) (lf 974947))) (node (node (lf 10182981059645083369476) (lf 136348770959450) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131953275011216) (lf 1053944574500143162) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134467) (lf 1103464381473275916) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 74773770731528) (lf 8523604031) (lf 8523604031))) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 126450683035712) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 1130500273559961622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 76972793987084) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3375461) (lf 792723701350400036) (lf 1335443)) (node (lf 55528894341157) (lf 819754096684089396) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 8412724220483030745172) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 102258876825611) (lf 999903577189777470) (lf 647199)) (node (lf 8633913990596238000266) (lf 100061598449718) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053954476615417994) (lf 9150666049822886068324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2056403) (lf 138002265997386) (lf 2056403) (lf 2056403))) (node (node (lf 10256632915856606773254) (lf 6715389547731715719196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 1116994970223067194) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 1103492968776024076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 666609717644263436) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 1116978477951549468) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 1053968763756265536) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958095008) (lf 1130491477735243802) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506477) (lf 792714905257377812) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7453313359374526644262) (lf 11074084997)) (node (lf 6912598055) (lf 7822320306140008218676) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 117656200626262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 1130504672948715562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 9328869440) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 1103464381204840456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800663) (lf 138003608305758) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805764245) (lf 819740898383806492) (lf 10805764245) (lf 10805764245)) (node (lf 34638441930791) (lf 1035937872303685696) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882121) (lf 1130491477332590612) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 720652912099065868) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 837764094731173932) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 8412670170690432434248) (lf 35738356244527) (lf 35738356244527)) (node (lf 8634112179769926238370) (lf 134700509888538) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 7010510428015306260502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960827576452) (lf 3416479) (lf 792726999885283370) (lf 109960827576452)) (node (lf 3825524745) (lf 8412724202890844700724) (lf 3825524745) (lf 3825524745)) (node (lf 126458200178888) (lf 1080987063388209242) (lf 126458200178888) (lf 126458200178888)) (node (lf 131957436268774) (lf 138000521297968) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5570224147) (lf 1008916274136809479) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 8634112154473037873206) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 1130507969201946632) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500640313) (lf 747672311913824264) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 1116978477548437532) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1026937269984591936) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 134700107235348) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 792710506137124876) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 900814489514475564) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819316894) (lf 9150620998433449492552) (lf 12819316894) (lf 12819316894)) (node (lf 108203214782563847118798886) (lf 1103489671583268896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 7010591495007622332442) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 747687705076613156) (lf 286731)) (node (lf 11476983971) (lf 1035922480751755308) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1130507971080994852) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 98964502642699) (lf 882806687403638840) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 837769592289312822) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 9150639026026098540640) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 138001460691006) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 123153758814219) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 900822186095870010) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1103469879031496716) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040481) (lf 5903624713299868942348) (lf 1040481) (lf 1040481))) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 8456454208) (lf 16711622839) (lf 16711622839)) (node (lf 123160269275294) (lf 1130507970141470742) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 693635712381304852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3506533) (lf 7231979450987862016036) (lf 1089541)) (node (lf 99517413499013) (lf 900818886352961588) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 1130507971215212582) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302673) (lf 1008908580441292858) (lf 107759119499332) (lf 1302673)) (node (lf 26941055131661) (lf 1053942375476887606) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1053968765098475622) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 16442392656) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 774704903854850076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 1026922978078392378) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 134699570364428) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 8264952087519248678956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 1080992560946430016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 1130494776270176282) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7453340371076686266388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 828753597881057318) (lf 13221601413)) (node (lf 12215181474) (lf 900818889976905780) (lf 12215181474) (lf 12215181474)) (node (lf 13893181635) (lf 9150593984532266614870) (lf 13893181635) (lf 13893181635)) (node (lf 69826572574799) (lf 138000118448170) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219409) (lf 125351036977163) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511117) (lf 954863185017077814) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 1103469878763061256) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6051162634893771505672) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458903) (lf 837755296893321244) (lf 12416458903) (lf 12416458903)) (node (lf 34638307581975) (lf 109959619084352) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1130494775867523092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7010501415318493364236) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 918828887084367916) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 9150548940839411433544) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603338648727339044) (lf 1130534358689366042) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 1071939182069088278) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 85766202163211) (lf 8781478934883053535274) (lf 352267)) (node (lf 3288637449) (lf 9150611980239078457396) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 125352782102618) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877774) (lf 1103489673193881656) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 8855491097756464660534) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 134699301863432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905708437688) (lf 792708308187611144) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738707987) (lf 8412616103305648078876) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 1117009263874179136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008927826794610844) (lf 134700107366420) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326231) (lf 7453313345080875483148) (lf 3326231) (lf 3326231))) (node (node (lf 10805829789) (lf 918828890439909420) (lf 10805829789) (lf 10805829789)) (node (lf 35738356228129) (lf 1080973870188331080) (lf 35738356228129) (lf 35738356228129)) (node (lf 131407143526567) (lf 137999447359520) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 8191210137324945391642) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 7231889378995314442276) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1080958477025542188) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1117004866230616140) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121032805) (lf 134701180911652) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046286980775231620) (lf 100064886784054) (lf 909828286778523704) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 8633913996089433210934) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 1117015861346893920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 1130514570298343492) (lf 2007267) (lf 2007267))) (node (node (lf 12147925125) (lf 1117019160754192486) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 8412670162993851039802) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1103473177566429196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991297) (lf 6493920523659648335884) (lf 991297) (lf 991297))) (node (node (lf 1279039888305586188) (lf 1026906485403975708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 1080987063388209216) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 137998776270870) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522857) (lf 7010483405318030360596) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 999889284209819684) (lf 4630585349)) (node (lf 810742502000967812) (lf 98962086821940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 8855473099850629562452) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407411765419) (lf 134701315194918) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 109955995140103) (lf 999910174259609674) (lf 1695903)) (node (lf 1351106279510458404) (lf 7822320307239519846454) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 9150666053121420951658) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007253) (lf 16845176912) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 8855211860285916020764) (lf 12282224791) (lf 12282224791)) (node (lf 103916265447589) (lf 9150639005135377612858) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 137998105378828) (lf 135804653068439) (lf 135804653068439)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 6863008545114027376684) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 131949851967552) (lf 12685107381) (lf 12685107381)) (node (lf 15772459235) (lf 1103483074110750746) (lf 15772459235) (lf 15772459235)) (node (lf 3522869) (lf 6789095455934860443670) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3375481) (lf 909818390100131878) (lf 73735)) (node (lf 126456052375714) (lf 8265096207105371308084) (lf 126456052375714) (lf 126456052375714)) (node (lf 15503843529) (lf 1026938371241181270) (lf 15503843529) (lf 15503843529)) (node (lf 69826438291535) (lf 138000118644778) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 128649974513675) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123788) (lf 1035927976699183158) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 1103473177297993736) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 6125057697579801018376) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416360585) (lf 8633913981795782049820) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957927) (lf 1026932871938015296) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481672) (lf 1103483073708097556) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 6272640659568023879692) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 1026915279751872556) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672799) (lf 8412724213885960978504) (lf 69823216672799) (lf 69823216672799)) (node (lf 125909316706469) (lf 1130494776672829472) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 720660608680460314) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1400971) (lf 94562295316491) (lf 828759095439196208) (lf 1400971)) (node (lf 7046733833) (lf 9150620987438333214772) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 1080992560946430042) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 138001057972280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 4362477613) (lf 1080963974583681078) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 828737103596027912) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 8633995046589074866204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953558581) (lf 1026938369496236096) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825498701911) (lf 1103469879702585366) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 8781478918390379118604) (lf 3277083) (lf 3277083))) (node (node (lf 15100813469) (lf 963864884297777196) (lf 15100813469) (lf 15100813469)) (node (lf 4362592289) (lf 1008918473160212556) (lf 4362592289) (lf 4362592289)) (node (lf 16577781927) (lf 1130525562998865952) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 6789149504627947126816) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 6789194542823244169252) (lf 1597573)) (node (lf 3557138469) (lf 819754094268170292) (lf 3557138469) (lf 3557138469)) (node (lf 97926090784102505085681668) (lf 9150548947436481200212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584161865) (lf 1130525563267301412) (lf 7584161865) (lf 7584161865))) (node (node (lf 385041) (lf 1008906378532012043) (lf 1071957873766629432) (lf 385041)) (node (lf 129205167022243) (lf 900819985864589366) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1035953267077333092) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 134703328591940) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 131950724497520) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 963872583295090746) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1130500272888872972) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 9150638988642703196188) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 1053967664244621376) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287299617) (lf 134700241584150) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 738671709728833556) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 7010555472807673069606) (lf 4630683653)) (node (lf 1026919682631049348) (lf 1053941275965259828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 1080980467258097748) (lf 125907840311429) (lf 125907840311429)) (node (lf 1126030764498567338) (lf 137999850209318) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 2214731789) (lf 116553870213131) (lf 122052770775128) (lf 2214731789)) (node (lf 97318390292645) (lf 7822338321638029361206) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1103458883646619656) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 138003608223832) (lf 8121147495) (lf 8121147495))) (node (node (lf 118208171532435) (lf 8412526031313100505116) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 1116994970625966138) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 1130485979774369812) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 693631315408535564) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 837764092986343468) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 8855355999663247949896) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 1103489671180615706) (lf 15504007363) (lf 15504007363)) (node (lf 3473719) (lf 8781370837496880168982) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899086345) (lf 3506553) (lf 7010555475006696325162) (lf 4899086345)) (node (lf 7046750245) (lf 9150548929844295155764) (lf 7046750245) (lf 7046750245)) (node (lf 15503909071) (lf 9150666042126304673878) (lf 15503909071) (lf 15503909071)) (node (lf 132507192090855) (lf 1130514568956166192) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1204243) (lf 136348770959424) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 8486511180285328752694) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 1130500272620437512) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 8781388844198808289288) (lf 2039929) (lf 2039929))) (node (node (lf 101165808402580) (lf 1026906483658850332) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802102669479) (lf 112158642372672) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558295504352788506) (lf 1103492969312894996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 6789167508031340363788) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 1116987273641459756) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 8855464086054305038408) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 134155788124324) (lf 1103483074513403936) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342661) (lf 6493992588950267789338) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 8781532981377116962864) (lf 42334217805837)) (node (lf 7046897673) (lf 1053941277307781172) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 131949851967578) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175186096) (lf 134702523285560) (lf 16175186096) (lf 16175186096))) (node (node (lf 46731190509573) (lf 1117010364661170262) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030833297) (lf 102260621705274) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1103512759717183496) (lf 6107586579) (lf 6107586579)) (node (lf 1810621) (lf 882780299661443080) (lf 1810621) (lf 1810621))) (node (node (lf 711654513434574986) (lf 8412670146501176623132) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 66524816023607) (lf 1117010363385823296) (lf 66524816023607) (lf 66524816023607)) (node (lf 105785658228184424664121374) (lf 1103473178237517846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 909804097522712588) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1116987273641672748) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8486511192379956658252) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 1130534359092019232) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 8781478929385495396384) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e0ac81571bfe06246b8515f8382049a4d0c19b23091c8639080b310f91c8669d917d1bfe02fc03586f90dee469472c915f10fa077c0ed81d71d92368c6e781b10316039402c915922ce1bcc8ba80ab05ca39041278345024e1d943b387210e4a1e0c3b981eb02e605c42ba828f1341457e43e8d3b013a45f46ff802722e6373c0c591a51cb21be416c82071c820b9402d802b017e459c03586f3016e077c0ed84a91d92368c756915901ca15648af51a790ca1dca8d2cd3b013a46848be8dff017e459c03582ab0dea1bcc15f82a91c4a009c015803b22e6373c0c580810e861c843b883e7016e077c0ed84a91d92368c75691a381ca15640b951a18df2467e37a86f305ae0b6c8ccc0772331467637a89e2a3370b6c8ccc2090551465e8c98ead232b133475d51938de6301a8afc17301561f963b9828990ca1d42005c1730ee61ddc392872d0ea21f94055800b092502768be809d22d639646ff916710fa02bc0ef81db03ae3b246d18dcf22b245748af828885171ddc42387e48513039402c806f0dea1bcc8ba80ab05120a2c59c817116461dc42ba91918e42463e3c181eaa2eb039402c9174a31b01bc16e83f90196462e0f480ab2313458c3c15187829206ba8c2c6f5230701d40c0515da2ba062c0398d3aa3030f9c8bfc0af060145f637a917b83a20f9a8bcc2631c8145de07280ab22eb1d3c3a887530e421c9439487830ee61da40f581730ae604a28b9c1d722ad45c63b588470f1d45be3b288630e7145361c5914ca2c31e144d6c8650eb9027604e887d8dea0f9a04ec9ad013921ee1c58238813b21f443d809d22d6396437980af03be076c0eb81d11d92368c6e780e522c244e28b6c869109945ae37a86f322d301dc15250fb80f243ea8b2c72f0f2126b637981df03ae3b246e789a98ab244e241fc867107d1b9e3c880ab0e5e1d5a11fc6f522c902860fb858e813b459c6ff809d1b9e07046d1816d0dce448c0a386f90d521a54050833f047308e400e823e82db1bd4081c35b07c9028637c86f50d521a547128343044a26b40b689a8813b459c6ff81b70142027437391230dea01d40c081850332061c0cd801b004e037c6b88d3b007202043a387290ebe08ec71282250205459e0db86f5037206ec6e78da300ea45960788184a2c7218c3a751619b9e37fc8ae915900da1bd4379855913fa271c14781730ee61c943a880ab22bf033475d515d830e06240c58d711a76456e025808ea2b31bcc2699139980e3ab2508c9ed1c4927de37a89f1815e0faa4f6c207049d1b9e37a86e707c927a6103825093cf15c42d349e58dea019c4f1c0af07cd271638b89e0925b012403346e78d3a1a5476186e7125a1bac76589e908f23aea4e0c01f005608da495c92b143124b637986a50d3a1a542ec86eb086610a450889ff10fe27b4253848d1d5924ae3868a148dcf3b0c37381db06b63a0c09d892b125a27042a0838913a527061c489d0925b1bdc353869522b124ae76186f70dea1a9c34a813322ae373c49689e513ce27042a0816b13c644e4495492d8dee1bd435386950a8e15344fb89c513e205ac29081151259456621a851ea2af1bd44fcc07503091b9e3738ec30dea1a9c352869d1b463b2c2fc89f90a7645560ef83e693f327e42958ec903be454e26f859293f3182c4fc46e79d860d6474186e71d95454626f853aa29f137c2d1514d8dea0f928a5c6f50de619bc8a4c0b707cd1f0635b84310ad2147a39ac7350f8144de89b87c2a28f084410986b08e671ccc42f514582760dba3d7c8670f5d450e35c91428a5b1b2c296514386260cfa8a0d101005944fe17d8a08a27b0eec089913c8f7321a43dc513d8d660c541c8833ea2771adc280856b22730454290513790d21eb289ac6b7062a046c19f513389ee1452428c30d04920d42408c8510d211fee42d87fa8ef72044434877a8e6f1cdc408855aa263206441287c8a25f1fdc896c869102144ae06d8300a2531acc375512783f616aa892c55d0d22205442d8850900714b43fb88691005448e4eb871114151df63be87b190b61ec2890c0270052171a38fc217054513fe27b84ff083e005c3eb88630e3d447e35a85d8a23b1b241e68350a23714fc88cc4f50a25445e00d8029088944561058209221d444e887911180ee082415142c584120b1415050dd8a6a14bc07d4c0d88124372603c07909b210242544c05980a301c2fd860f181d301e60985fd181930166048c070c0630121d9c6f507720eca887c6f50765443626f81dd0a6a162a885c4630dae1182884c8470ed5441e1db8315067944160e9858ea20702d401651018416083435850ff89b2118287ec0790de633e487dc4db095143e637586d10da611a287bc67d21eb138c05c50f381de142a878c565098943be34f86ab0a7543b60e9858a8ddf1b4437750eb899a13b240ec863103943a62b284c88de31acc37850e78de61bd459c50e581b2019a871c0db0611438643187eca1bf042c114802ca1bb01e426c84a0a1b71bdc2d5458d99da156467c45898b1a02dc2c450d9846a08b401650d78ada43561e08700a1a715b4380482990ce20a2868c5650e01433e246855e985303e40bf4c1d983a30a42a08c4c983b15142a58c1ca19b140c282802ca197083c12b50c98ae613e42ad50c787120e04552854515514316124837d0501) (ReplayFast.packedGroup 6 0x2bc059915aa29b1bdc3798a01011e025400f804f09521302500ca01229a34140c48d0ca29b063c0c58d429403351c6d3818d1a2126ce1ba86f90dee45f49128157229a48b443e81d7035e48bc1e186f504b228044ff89c9246226ca500c6f504b21c2c4e58a01136a48c60b59226a45f24ec3858938a45b1bd41c783e4a4570ce411b52299bd606ec6c95227861e44da912c26304ca33f2911d1f31aea06e46bc5221836e376c0dc81bb1b6608fc6c2521f824e03940708d42a43b016c3aa878f0156195c125521b819637ba144c0ab05121e6a907c8630f3127164e28a18a3e3483c8f88d1ca4331bcc6038e4aa42f21543c65215824e3612909c0c701823302908c25904c63352907c2b3055e381a906c2591ba5480e3c391d390aa1cf28d2c6f502060a2c8e991fb1b0246940dd917d1bad474e37a86f300d201b40378daf1c4e075c8e951fb8196480c6eb51a5851636048fd8059013a481c17186f52349482e0c381e8a413301c718520789a238d2902c059015647040975203818e48060ac8cd8a3f7037c07291faa3ff033c0555137865644dc1cd51fd90d21f0a8fdd1731b5d47e606580c719a147de5d8870b176547d60ac8cdca3e706ec0e08da6a3e30ab468a4aef8de62bcc577864d15cd47be4328744a3db173c8b6c69122da209a8f5c70318f547a6026808ea30f461c8ef51e790ca1e6a8f2c4df0e51478e0dc818b0156020c8f0c74f10c61d0a8efc0730086023a8c3c6f90dee05348c351dd8df21bdc021804503651cc605587310eb1476e3a980aaa3af1bd4354869d06de0f928e9d1572397009c15451b78dea45d28dac9a11bb91ca629a85928e4b1bcc26a8c071cbd08fe03a823e85170a2c8d0916b013a1bd43928d1d22f61ca2390c0590e4124be06f80e522e636ca394ce43018201ac17186f51bb60f941f38367036e077c0eb8d851caa474c6d94725813a0a2c49791a10df21bdc37a806f05d246dc8be83e507ce0d141b381b703be075c0d891d7055e472c26b91b501820abc3928d791aea0fe439451cb9bee372c8e58729831624a2392c05905d201bc05587530e521da402c86f3024e0044072872523b3301c6e051d79a2234246998d0d0196016426b91d68e5f033c268872e85fb0bf405547ab8f56134467851b7813a0a2c37a8d1f22f646da8ebc0e50e4147563b48126a377016409351b785d201bc37a8ddd07ca0f9c05f8367036e077c0eb8d871cca474c6da492fa34245ac37c86f70dea1bcc1ac917d07d6093c05980b7036e077c0eb802b03fe081c0d884a9236e46ec6ee8db51a3e38247218e651cbe062c2ac82b1125d46ee02c91c32376475439282ad055e34528eac2e31bd634a46e08ea90196474e0c584d722ed46ee37c86f7036234747038db31bb6392c72a82b30316156449751b783b602cc8b591b71b090a2e145820713fa0a2c04e86f5233a21f40db81df03b6075c0e883e5068a46ea8e8d1c101551c8639080aaa39f21543b451cd8de62edc5d786511751472e6fb83f91cf946d61718d8b1bc236e402c80e50196049c8da91c18ed221543a951bb80e646c4103804d04a246ec8e047218e421d528ddd1cb2376338c13d8cfca3971a9434a806708a61204016815f0bb24726085823ca383470c6ee8db51c86361c73282e900b2039426b81270ed21ca43a991c1015546ee13c827d1d011eae17191bb19e21cbe055867705fb1d5c17e872f0f55471e6dc8279199947163138d92a38701b40378db2a377033c0638cf085171bd414583e6a36701cc0d1915a9a97218c3b2428b85161be403991b105a6027437b80af036e077c0ed81d703a246cc03782e91a96093c12883592376010c033808f035e0424229802c9a9738246be8dab1ba6387c06584d722ee01cc0c38189011e012c6a551c1819a39828bbc05922ed46fe0559163a2c61ce28dccc071bd546d66c58e7d00b2135c05551b383a2075c0ed81df036e1bd47218db31b0a39546ed82e300da039402c84d70196469605587530e521da48d283e493fb0d64127428b8df201cc8d882d3013a1bdc379801d004e00ac8b9887d015e02dc0db81df03a2024c04784a9035e12ac0c3828b03b646d2145c02722e607fc37c91b105a601bc17491b900b246cc4fe8db51cca397c07284d70ab2189c24b828b02e546f6423877693fb09bc13682ad0e4a39cc0ab8cec8e4b0ba403786f309aa189c4fe82930f361c943a880ab0196369c2ac8df6a36738246d58dd31c3e385407280cb236546ee8dd8cdf04e6396a8ddc26f04da338a8dcc6f923620b4c37a91b707d60d641b38d8b1b0e09b46be51b7804e45cc01586f3016e077c0ed84a91b0e35f46ba8d931b3a0ab4313855913f946d66c28ddb1c8636cc72a8e4b01960b8c03680e52367135c2ac800aa3631bd4379820f055146be0eb83e6813b02748b391ab1d06389413a8ecaa35b089462451ab8dea0d641f25167813a3894720825f1d951cb63c787218e5a1dac093409d8e42027416382cd1cb239a403782dd10fa06dc0ef81db03ae07447648da31b9e37fc8ac8059019602ac8d591671c8145d61a283e4a2cf032c13182611a023a0c8b39174a35721f40db8721013a0b1c72c806f059a39a416e81df1d9245640ed8da300b207446ff80cb01561d4c394876903ae373c07282072353093c8d2c345024d)) (q (ReplayFast.packedGroup 6 0x46ba4edc1cd22ae009c11f80750d521a748be927306e526ce4ed870b1365060603a86f90dee1bd418080af01aa060453fd15701d606d24d9c1e5047e1f0c354869d136649d44ed92310f85284e17b82f9175d276e0f280750f861be434a86a90de61bd48e381cd030206644ed8a7f067e0e3491f49db83ca471c0e69157004e268437986f51672276c11f80750f861aa434e832723e2284c9139275a2fa0db2913c6f90d521a741ba922707860dcc8d882d701b649ce05c8251061249ae331867ca3e307348ab801b004e26841559247046e47c48958e0893b7079403a86f90d2a1aa437986f50436276c8e381cd0302455c4d08199004e0d0c9398a7f043e284a4edc70b0436079403a86f90d2a1aa437986f5136607340c0915713420664013834324d6087c9398a130e22276a939c6f90de61bd415482d8a4d71bcc91cca7f0e2228fa4d9d1c70f86079402e89b324630e3c37987111761471e3e181e500ba26cc1c786f3247d26ce11f86a90d3a056c4d9836c8f8b219c3e24d4380ae03140dd81e9024e1e868e787868403211c3cf41e5840236d40f28d430f4205540a991c68f4308046da81e51a861f0c3798da70f4248c46668157029236e46ba83f924d62dea918c7c303ca350c10087a11b4e36d4379827904c636e46d7814b06b235d46de926b07e62dea3d0cdb5246204ec6da86a90d3a055c91c836d051617d48a5420183ca350c3e186a90d3a08040ab81490f420db2625c6f723e508061008ccc8f331fd43e9874c8403372410087988f43372437b869d0de61bd4353917d1b4e0f9c0ed81df1aea372c29d85a518951e663cc8dcc8e971e84410874aa4e336ac936c0d5059a0c02935cdc90dee14a42958dcb23e716ac2c4479980ae07946a187c3068a09fc13b826b1b7236ac6d7833900a2081c1ae8359046e35d46de815505560b3415f91f31b4e34346d991c3018a00c417380610e72218c3b28799024e004414941e58f860d1407e926b03ca053c0ac8d75199a372402c803322fa36f40e3921f0eca218c39c820100c249560648dc4840311ec6e241e5a4d61f0c6d381e5037a488c1ad8dbc83cb07946da86f90dee03f40d7926b0f860e3c9368a0123d236ac06a8073068a08046de925506ba35d48d8830100b2487c6d991c305561dac1738203108e49c292ad26b1b5e495412e8151199908060f28db50df21bdc07e81af24d61f0c1c7926d140247a46d580d5068a0d641ad8daf1aea0c0402d8201243e0aac161876b1b66470c42382e524e31e7c149526d8de625064b18717133d079637c86f701fa06bc6d387c324d60e2c1ba86f30dea07944a0896312ae0fcc9138dbd04b20d646d741e59b4e032c37c86f701fa06bc3e1926b07160d1434a86f30d4e2804039852124da0fcc17d81e703ca36f41ac835b1b5e35d40ae805b243e010c068876500ce0244431846b095637143f684f0a4db49c451f526b9b7249ac1c1838724d949c60808b6aa3d301cc8f4526f8df21bdc0d786f31236267c50091e981aa0b348f4526d8d2a1a7437986ed176149ae07e86a90df21a5419f86f324d629f43858a7ea4d71a5434e86ec8e631cc43fa52699b5e098c6da52678f661e564258794a2c7458c03052638036010c0da8182989714ac2cc8c4a8f871f0c57992568e671ccc3ff525384de36aa920c1f70b5544de12c8e0ea1cf1be437b80af039a49ac18047c38de61bd43e190e70e222c1a3e1c6f30f862abc3e186f30dea0c44929926704360f949318375248244dc51f5241a4c61bcc1c89240a4c736f437988d90df21a5435486f51cda498c934833ea4d70b340da51a5a34a38a2933c7c30df21a54354926706861bcc37a83e511b236f4934c10b0226060a933c7c30d2a1a9437986f507ca28fc70782250bb62e7a931c6950d3a1bcc1ba838106f21bb453e481390ce204a929c7c30de62eca3e1c6950d4a1bcc37a83e524c639b4929831107361f0c43487ad0e2e499c1c8871114fe0cac10d82250bb63292933c6f30e2232ea932c71d1921494e3799252a4c71a5434e86f306ea0e241be86ed15e149863ab80aaa4bf36f411f8d8e8ff3219c3fc525d861e0cb292dc30f073549461548e4895e71bcc37a8af324a2439a92bc6f30dea495a92cc6771669495e5798b06a4ab36bc6de86a90d3a1bcc37a8d7506e60d3c54b8af38de62bcc1e283d117652bce3798af307922aba929c71115e549461e68a96a49f1c4c65c524d861e0caa925d1931d0d492674384d51d29491e03a86f30dea0a92922c1d707d5490e0e689a0a4831c2c5d8523f976648f638b8cba847f075411f51d780ea1bd48eb523b80ea1bd401880331a46356c8ebc0eb033a060a8d9c0d323651d763ae88650e753a066d986271b81044617891d705160444130827b1c7d044617891d70516044471682651d01475e37a91d707cd48e66d782611b7116362c68ccca46f1bcc27192358d0a19aa8ebc1110de602dc0ed866f0bea475a919ce7d04f63b1a917c4e30b1d48962699208a2e709bc701514d81a2477a4d9c0eb22e504464d9917d0df21bdc916887d03ae45340d7811102ae4894917826f19f948be71f8359049e081c710522584e209f466c8cd5040e48aa8a6d22f016e02bc059914d02ae456c91292310316334413e8dfaa463333413e8dcca44b330413e8d36a2b7) (q (ReplayFast.packedGroup 6 0x38549368e5e878f09040c380c5024a06dc02b86f31b5e01b407292310ed61da442388550eaa1dd40b88173241201b40db86a90d3a156471e81df06e638bc57983c7091e02aa120c1b7016e02cc354869d0de61bd411f81d703b2073412092a52556122c1b992431c5e38f46eb92cf25a2389c92382a90556009c01581830952061c718807123aa0fcc95b8e29256a4a344238d190e9202028ead2cf248607a46a18789250a211c6a7874923ae020468c448b816e1bcc93f92db23aa4b2c24551d580de01c490c448ba4fe4aac95281cd03ae06dc02b923b1c92376c062848b01561d4c950885500064752245d27f016e1bcc177848b1cb14a8695281cd24fe376c06281d71c924aac0db80af0166015c37a874f0ea6218c42a87430f061da409392a101be0fcc0c18e43030e0c0497182ab010148ee97092ab254a075c0db8057257a000c91d812705ce474295ed2e125564a940eb81b70166015c37a92bd0306009c06f81270ed6211c3aa80ab05ce0ba412885f51d294af60e6805d25be4af40eb92df25ca061c96d92ab254a059c4d981cd036e015c055874f0ea61d54971886310aa211c96e87830ed21f3c157828d025a377472e81eb0aee0f7a972c2e705ba397296fc18703ae06dc05b80570de64b7c97092e301560b9c174848b1d294b8e95592a5039a06dc02b874f0ea6218c42a87830ed2049c07092e325421c740f552e39a22475c6a352e1839a4ab296fc187039a4b741558180a5bb02f495592a503ae06dc05b8057010249cc3a3874508d6215443287690ea204b4055852905ce0ba474a85f508cd4b6e93f92ab254a07340ec81d7036e02bc05980570dea3a446fb8e55018a01bc17392db01561d3c3a9886310aa1d0c3c187692542049c1f980df0006038473281831ada0c040c391d70556020469952db83b21bcc96cd2d525af301c75452d5816e1bcc26a848b1d914aae95581d9068a090471e89ed1c3e09dc76352d38c4e3aa2955c241039a075c0db80b70166015c37986f52556490c7178dd7244a4b3c9688e27248e0aa41558027005608240c184a91c06061c718807125a621943a280811a324a341378e28a5a71d443c280ab079607a2968c241259e48940eb8e2f248606dc02b806f05ce02ac3a788630e7238fc030847d1c694b3e01880331a32475c6a752cd80ae00dc23b8060a44b1bcc91252cb89ae122c8ac52c985de3962963ce490692391a95fce87069239ca955c34525564afc4f692c58de6301c70a52c3a4fe27b470352bfa5564afa960cc071d0d4afe1a280b701661bcc127802b095209dc75552aba4fe0d140b389b32556189c4f692bb9c0e09dc72b52ab868a4aaa508c34514214aae1278255040e17d471282771d954a961208167136608fc6c0927f1b0a464c6c986271b464a8e05b90e78de6122e2fa866e84871674277424182ce26cc0e681d903ae08fc0db80b70166015c354869d0de61bd4120837304864aac6bc8d8f1b3a031417592a325764a9487380ab1a121d3c3a887530062218c43288550e861c8c3c6825d1afa49ec6c282050916092c0c185e1030e19bc0408da3051a1c2454e52bb847e4aac1318d86a557073402e92ab25764af606291f91bb94aee9558243047e075c354869d04820dcc0b389b3039a07640db80b700ae098c12e8e5d1cca37747049299108e1dac3c492b5256e4a8295cc4d722b14aae0eb826b1d264aac0e6825d04d64ab4121823f03ae1aa434e824106e6059c4d981d9036e02dc02b92b32532211c95b81cd03b237ec95a8ec6a56f1bd456e83c9151d4ad63c4876b036e02cc02b86f5024e04b406f85730306061c0f552ab839a097413592ad25564ace71092b1a4f6395a957c8470f9d374e6ed927b1ba54ab606280c91bdd4aae1218167136607340ec81b7016e015c94c88470ed61e246fd92a1836e02cc02b86f5024e07a406f92a08487075c121834f255309ac7495189815646240f6424383ae08fc12192a784c64a6a121c23f21ce342401881d91b3a4a8c0eb8d8f05d607346bc80c5036e015c95280ab0ea22194391874f10c61d0c0b389b3015e02cc37a82430916060c0c3808105560c02245c23f039a35e405b80b30de600a406f80eb0952005c69f8d930916063c04150e7847e475c12e8d7d21ce47a2952c06f00d636149468d08a5471bcc2698c071b254a860c38182a53f134c055529d89a6492a94dce5d069e361a873c23f21ce35f294cc2e5040a01bc37987550f1e02ac12585e10ca619bc8ac8ec8a52f03940e0806f072e0d3c0b89231252b473c3ba519995e62c1a704c6f30dea38248cc8e42a527081494983d9072e3732949c6f30f9a1f4442a88210f1a1d5c12580ab0bc2135c3379158a51f4a3c6e7527b841249ea948c4a91c294a3e1cb8e588fb721543ed528d80e61bcc37a82c305494a2e8f080aaa513082411b52878ea202aa3f2c39701561f940b850e1815613bc870874ea487031405e8dd724863462942c0e301c236bc11f8d80a43f1bd490f812700ea037c0c15283836e461491152819c860e5c72e527f80ee46c293ec42921b149ee37986f500ee0afc1535279840e27f293bc70b195149d60288207046d255637a899712be0f244aa527380ae02f40408061247f474c3a3523181ca049a913c397052147c638a8bda93b7036c4ed51c78dea) (ReplayFast.packedGroup 6 0x122c71e8e911b96490c72a839725be135496b52dfa486395410282411b9601b40db80570de602ac3a888650f360a5c31392d6a48702cc37986f505523456104825d1c3d122e1e381cf03b6345492192df25c24b8c6eb8e2f1c6238a4384848aa5c7098c704c25d1c11122e1f9848aa5bf090493452439a2a090496f92689a2b09043798d15136636bc9218c071d01490e1208dd3a4f609746d54d15878e073c96f8d151bae09746e94d1589ae4a4c0db805700da02ac96f92e10eaa211c40f874f10c61d0c1e381cf03b6090405986f30dea4b8c97387091a2a156472582a5251a0aac9218d28a5cf01b405986f30dea3924152928d0556490c6914d15878e073c0db857f0b3a393c12086f90dee4a3493d81b1131a062c12e8d14a5c71be437b8e2f1c62389c3848559251a06c468c818b13194b8605b80b30de61bd424284a900560aa490c52df89ae4a4c0db805700da02ac3aa88470f9e0f1c0e781db0de6301c0db86f316324b748f58e86a5bb1c241cb83f707b52c6637986f51632379296dc62716454a4e1e381cf25592c666f583970c4e156459143c7878e2c628f5c55923ab189c8f54d4f878e077458ccd8104d63682433c0b30de61bd40ff8205055236121e3c6a90d3a04941e38b1923aa219c1e183731a9d495637984d52371487615582a49a9f0d3c1758241036e02dc02b826304ba09ac6a792a51b6a36ac93d9255112a4a4c6d94d4f84ba098c1a782eb036e02dc02b86f30dea01b46a78ddd255a374c1028397153a0f643e687cf10aa211c3c6921d04964a146ff4d4f869e074c9658d4f236e2ad40b58575128e07c45544d4f8dea353c54752d18c4e392295ec1d303be37928ead1d510cf2c641e3826b1d2645f46fd484f90ce213c34851d596320f1c09282410d521a741e1837323aa4a9495e92cb84d63b1a95ec06d069e0bac0db80af00ae074c918876b108e1e7c131825d1bba374c1808205072e4ade1558290a54f21543b49230a54b372c0e98da6a3ab2bcc1a792b7048202dc37986f5254a475438483c90af2373c546866f08b23734544847d1b89475612086f70de6301c6e0848d1592475426252a587860494120857103c24adc6a783c902d607bc4a64d4f8dea2a742ba81f315212c661e3812504821aa434e86f31b5e375c8be81d306e638bc71e8d4f1632482637a92b7078a0f345944d4f878e375c0e98e3d024a45f471786a90d3a0dcc1208daf016e02cc37986f51a9e389c154802b095238c42ac91b78dea2a9c5c783d115fd353e1e38dd703a638f48be8e2f048236bc37986f5072e2bfc58cc5592411122e2ac8b8e878f1bd458c9175078e2c6424581df1c7a09046d780c5036e015c918876510c61e0c0f6859d1c69122e8db848a9633353c58c848a9a9f2c640f18125048207841e381b700ae36bc71780e524624a946a187691a32061c0c488551a9e1f348ad92a71c4e0b9c701c39707b12c660f18125048207841e380c5036e015c58c8daf1c5e01b407292a51a324af40c381891a9e456c15592a71c4e0b9c1cb92cb23d2380c01a82031c720a443ce879b10aa219439e87690f0a0184094854303d94b2e714827d1c7d4a9e94682c7254d4af69528d19048236bc06281b70166015c37986f524760e5c71382a9251a0824953d1731c514a961208daf00da0f1c06281b70166015c37986f5031607a491d8789072e211c7138749054a0aac0188080a477039403692a502e12c6691d834f024a4a9a1e3c1250dea0f1c1a283e516320d3c91d92a7a5564af401880351a46383c8f492a6a57b09046de80e503c604940f080c5036e015c37b80610e72218c3b28129256b14a48f9525181661bcc37a81ff040a4942955ce8b08f63a3a91dc2410dea0d141f2834f1b7a039406281b700ae061c95581eb0f0e215439e8769247604a42948e8b08d602dc2388e852567100423052ab8dea0d141f2834f1d1e167c745523b8df21bdc0f182410362061c37a834507ca0d3c6de812503c215c4062805700c200d4131923b25354a963ba877310aa21943b4878502524a5e0f585290b2a162258cc6f5078e0d141f280c503c609040db80570df21bdc6d78e2f00da03941e283cd252e061c0d78171022a1dd43b98b191c72215443287690f0a04a429e81eaa52f078c37b86f512b2079c2d58b2c878f03140928241036e015c1e3848b1b5e01b491887650ed6218c42387430eaa49c405592972543380c13b8e3ea52f09046d7806d018a02bc1798e2923d20c0468c82ab248700c492152718d521a7437992251c7a077c1b98e2f256e2bcc247920889170904245865384d63732245c1b704c6031402b806d24621dac42387550f1e194c12e848a8ca7194c93852858bc219ba938c25d04d64aca921c18b01011c9672c927b1c49194e02b81b724621dac423879f0f1e1d5403680c5016e02bc379820505ca02ac12585e1060219bc155829305224a64329839703be3a52245c1b7016e1bcc704820505ca02ac12587250bc219bc73443c783c6090437c86f703620f1c8ea806d0df21bdc0f182410362015c0db91d524620974131876910aa1dd40728187091605cc0b8855924763824732828703be4a0291dd28d24da387c70381df252e383a8eac24104c609748ea448b83c6122a8ead2711b69122e37c86f7048206c4131825d2326)))) (q (q (ReplayFast.packedGroup 6 0x4a8c39e83dd87ba37fa39ec3c724fe47ac054816902d6061c1ec8241238606dc05b80570312062c8cb84d52326364c6b08d2923d2456c70a82ab006a080c148879d10aa1c9c39e8769002e018496b83fd08d614a423051eba432135472c42959632077c1e3927f25460a54579d1b925cd0a5658c81df254605ac0c38241078e49fc8e181b7015e02cc02b86f301561d3c3a8875310c6219442a87390f061dcc3cd87e30ed245dc6038af31bfe4af46f5864b0c4e125414a84ab00fe0aac04a8d1095e705a40b5818703ba077c1ec8241078e49fc8e181b700ae06240c591eb25ae48c429483450b1216540f692b715e6189c1fb8e8695e709041e3927f2386015c14b8af3000a4aac03052b787ee3a528f5cd3f1a1247a495b517784820f1c93f91c3036e015c055875310aa1da43a788630f060f6472492191cb247ac8f492ba963309041e3927f238606dc02b86f525d64b6458c81e12546027417480ab0ea621543b4917722ea36728bbd2c3078e49fc975824116320784951809d05d24b648e181b70de615646038deb22ee364a961c241078e49fc8e192d9036e015c9758b1903c24a8c04e82e901561d44432879b0de6061c0b592ef02d6061c12083c724fe470c1ec92d9036e015c9758b1903c24a8c04e82e901561d44432879b0de615646038deb0312062c6b08d2923d2456c15592c496330f1c96c927f25d609048e181b700ae076c976839705ce02ac58c875110ca1dcc3cd92c2a5b302dc37990e725724b6258cc187078e49fc97581db25da0b9c1cb8241238606dc02b86f301561d443aa8865108e1e6c3e792a316323b24977cdf7180e06240c58ea91ada34cc313915b05560a5258cd2ed05ce0e5c379855922721c241ed92ef180e2c62977c6f70dea079c2d28b2ca2731bcc89c52a3a5460f1a976c6f31d22301c2ac8e86a5d748642ac8e54a5d3189c74352e79c920ba474a5297a5264a5c96b5175a2ea48c2971cd8b1a1247a41398d7ca5c31c241ef52c584820f1c93f91c305220a541018e250c4e4b12961d2c302e1354e6ed81891aa54b0e008829105564b0a95bcd851a1235f48ad8203256d4b5e02b8128a59302dc05780b30de612940488d290ab234ca961d17f07b14a9e1e3927f04824a464d992559d02373a929c6270931492e12083c724fe36cc0db8057249547ae1e3927f1bb609046d981b700ae1be437b8d1d0362062c8f58e55249707746c2923124760f140f451eb8e1215644c651b985ce4b228acc52921c303940944d4f8b3a438263dd2bd1d2207446fb4a11a3a61fc21ecc3c7016e0f645088e5d21ce0a2a508c3c724fe0f6472182411b6a0e5c05b86f30dea301c72f90e71cd21f3631387051671192e1738397002600540bb8491052d0f6605b86f3246a192c12083c724fe1bcc14583d9257a36f474a8e491d2247ac92543d98f9a0f1c93f828b0916192c12086f30dea28441ee83d91b4e376c1cb8b0d160e189c6a743dd89aa31ea1ecc1d30c960f1c145927f09161f345088241238606dc02b80ab0eaa211c3e783dd0e124a9472a839707b20d144f6826f1c3d0f7612083c724fe470c145848b036e015c0558755108e1f3c3e683dd068a0f6c8ac826f2585456612083c7072e27b49294a1184820f1c93f91c3036e015c6ff928f03a63b248ac80ab0eaa211c3e783d904de28423e6c241078e192c14583f50f99353e37987091a86074c8dc4d438de64b5a63dc6f324aa135c0e992d68f9b49fc37992bd1b7a3a547248e912496189c2ac864f8e2231ea325cd4305f61a141e380b70de619ac14586f91a860be493f848b04821bd4327864b1b9e396491282d3040e0f1c93f8241251e373c0db805704f2093c741834506ba0f646d192a70f99192e1e380b701661bcc137864b049e4b0c92b802b040e189c948464b84820f1c93f91c3036e015c32580ab0eaa211c3e7874f10c61e0c379834507ba0f6432481e5171205ac0f4464f84820f1c93f91c3036e015c6de8e950c9602ac3a9826f04f2353a325c6f30c96193c5d94d43878e02dc37986850cd60a2c93f82410dea4b8417b8bb717162c245d7828d1cb236cc724870902de05ac1e88e5503ba350c6c252e1878e49fc05b86f30d0a19ac145848b048206dc02b92e123861bcc37a82fd176e2c245d78655251e3a52970c3f31d2a4b8426a924aa5c30fe41f982411b7a0f1c93f91c3036e015c055826f0ea6353e7078d4f10aa27b46c78769068a48c2949ce9103ba363a921c74f015548961f98397137d353e7078e6d06ba27b2245d2e505c239221e3c3c7039e4a4c6eb80c5048236bc0369243036e015c6a78e3d244a02ac3a788630fda02dc379848b0cd619c471f8e350b3a11f427752df980e13347545293a526353c9655293a526098c12e826b048237341e381cf1bf60f1c0e78d4f1cce1bcc37b86f51c42169c75b8c0724f616747558e570ab24a861cb8b20a5270f1c0ed92a8a4870f1c0ed924305d64aa2921c3c703b638bc17382e11c4e38a493d92a089170f1c0ed848b135326a417682ef1c5d26a672082eb1d29122e94983c7039e076c6a780b30de61bd42458e411bfe3a5476489a91cb20aa4104825d1c4926a61208dcf00da06dc02b915901561d44432879b0ee602bc3798397040a0a44155915d135205d2245d293078e076c6a782410de6) (q (ReplayFast.packedGroup 6 0x15c8f284df1b0245668ac8592a5c701dc0b786f90dee1bcc37a82a50552082416d84df0b1e02e406985aaa5bb01dc0b4816f25b31bdc26f858f0172036c2d552d385de01b40e1816f1c4e479426f92d31b091c8e0b487231d5a465472c8077236239041e189a9038601b40b791e509be368c969c59301ca0d3c29492048e4b396403b91b11c820974392472389c6439c0b784e309121c8a8f5c2e105d638a2391c6f32469122627185930a52163c0e1806d0dee47942d580db017201dc7258e271c9e361417584cd048303941a7920482d31bcc603824102d20324759416984823aa40b4873d1d2105a68f582411d9205a493f87cd1ca905a68f582411d92135403681c300ae0bbc055875110ca1e6c71e81691caa189c1cb8205052d05a61208e3d23d63b2426a806d0386015c17780ab02d2098c732416980ee1d4443287230e9e218c3a1824100da015c37986f5251a0a941548d33055607fc01883db010212240b48016a59748c46cb52c581620c22961c0c501923a2c95dd17d1bdd4ade20180d509913a5604e8e9484831bcc603824087b700c404242418ab23a9406491eb1d5a4ae40e2806d00ae090468a8e4b05d202ac3aa88470f9e0f6a951cea50dee1bd42d38deb0b3a2cb21edc16f0dea4a8c17481c50dea0e5c38492dd116a0f6c6f580b901b60fd472f4d158de61bd468a42418ab247ac0b786f50162090472592b707ce4bb295bc5591d5a3a941cb87090cfa1bd459e86770612397a120c0b50ab21bcc37a8240a3d713848f590e7259638f21ecc6f30dea46c41ec52ad818e02f468f52ab8fda13aa953ce5f04c638c2457c59d115d4a8e1f38e86a44b0abc91251eb8de6301c2ac84e121ce38c41358eaaa32f000c0304d1580ee09068d882a90412090239ec16f10f90f661548d151c790f1e2f084e10cdd0906718825d1c2905be120816f019237141e380b70de61bd41ec81d103a6464c39e90e7232e47ac7488ea91d920e5c96d51eba32e1cf48c983d903a21bcc37a91eb16462ca4951870925d14a8e05b83c702de032491dd0e71d7547ae1ec81d102de03248cb83971d15465e1e3816f0192457693f8e4e8e7b05bc06491931d4a0f642ac816f0192074c75943d9a55a05be1e380b70de605bc60390e7254d05be12083c724fe470c0db80b700ae05bc1ec81cf03a2074c8ad92d901561d443aa8865108e1dcc3cd87e3103e439c3798c0722ba1cf458c80e502ee0e5c8bbce9122eb4754743473d9b461cf474a515d9c92395472c87090afe24be38e8b8e8e7b03941cb817687b305bc12083c724fe470c0db80b700ae1bcc37a83d903be07748ad92a3125e301c39e915d0ee621943a880ab249649241cb8b29164648ec32a8dfea2bb05cc0ba80e5072e363a39ec0b7078e077c8ad824124fe470c0db805723d61cf4055492fa5460f640ef816f0de61bd40c3892f22ba301c924839716522c8c32a9196a2bb061c49792a3016e0f1c1ec81df22b607740b7824124fe470c0db80af00ae1bcc055874f0ea2218c43287390ee61e6c3f1915d180e2c640728177072e3a1c95592531c0f001c0304b199b1e364c3259252925f4a8c05b83c707b2077c8ad927f23d645da1ecc16f04820f1c93f91c3036e02dc02b86f525462c648ad81db013a0ba46c2892f07b205cc3ba88550ed245d21ecc3c724fe2c6495180b722b602741748ddb07b246ac72381871c0d2c6695183c725b205bc120927f238606dc02b86f301561d4443287730fc62c648d581db013a4adc0b9801301ca361460392c2a56f09041e3927f238606dc02b80ab0ea221943f1816f07b21bcc95b8c072576004c07292c3a4a6364a95dc6f3180e0f6495b8241078e49fc8e181b700ae02ac3a988550ed21d4443287e30e9e218c39c816f258635e46f59253025214a495d52c38de6301c0c38241078e49fc8e181b700ae02ac3a988550ed21d4443287e30e9e218c39c816f07b2062c97192d70a524aec9298e731a5247a41398e14a57702dc02b83fd000e11842358060a56f061c1e3927f1bb6391c703c18b1a3a47a41398e0696331d54423881f0ea221943f1879b0ee6470c0db86f3163205d40b98013252e0e5c74a8c0724a63a1a94bc755108e207c7248ddb1caa3964384857f0b3a393a58cc1b7015e02cc37981871632457494b8de5180e06240c58e871ab6348c313804b092e12ac04852978de61bd41cb8b291646301c38492d2a2bb37fc74a915d072e0aac0bb801105212c667248ddb1caa3964384857f03ce2e3a3acc759015505be12083c724fe470c0db80b700ae1bcc0b781d103a64bb48ad92eb25b202ac3aa8757108e20843e788492546301c14a83970f9a3aa438483db07be0d1438d82550bc2196a3e6c3970de61bd43e643dd9b3a15646c942959d92156489c416f878e06dc05b86f31632077c0ee829522b605bc8e28c0721ce49241cb924b24760f72925cda309aa364a91dc0572475471693f90e723d5456e8ad82e705d2439c74a515ba4fe392487391b882df0a5458c81dd04820f1c93f91c3036e02dc02b86f301561d4443287730f36301c873873d02de05c400880e5052e47146d1416f96320a5439e875310aa1da43a788630f06077c2b881b702de0e5c94b8de48e7b1d4c42a87690e9e218c3c181df078e49fc724924b1bb50a5658c81dd052a) (ReplayFast.packedGroup 6 0x4b62485c52900ae14d48708d8490fb1bcc37a8e551d92301c1cb92db1d5115fe03680571c0e0f648ad80ab24fe05a4379887d0afe392474a8c0722e921f670390e707b115fe70383d924fe05a40b3816f0dea15fc06d80b9115a242c384928e8aff1d54423881f0ae20f6493f81690dea21f43848b290afe0e5c2ce8dda91db12bc47643d38ae20f4c6a74e0782de1bd41f38e069d431e840f64b1b8dea2ca459085771635381e70384df1a6d381e1ec927f09c205a43798e071c923a5460384df22ed381e1ec927f09c22bcc036805701561d54423881f02d21bcc37a8e070b363a841cb8b231652192433e8b249d43137c72a4d378386071474843d38dee078c2ce85a70de61bd45908c6b18ca0a3c1e98e4887b305bc37a83e707b12416379807725a224121ecc3d91d6e38d2325c3970e0e2ca21ecc3d90c9634dc26584d1099a4c1489c4d378c960f64036816f00ae137c2c993050a5226a49854b198fda13ba587c8650fc5192e1ec816902de192c26884cd161e44e2325c1c307b205a4036816f00ae1bdc379864b0b26163c2948b0f135202ac3a8875310ca21543b9879b0fc61da497792e7180e47941208b190b564b4c06d8d1580ee02e25fbc07909492c3e37986f5180e4b642448725872e22b2325c4df07b3160c1ec92a91c5d160e37984cf25bd0f661ec864b13521bcc603806d0386015c055875110ca1f8c0b486f5161e11ec2c18725072e2ca468a8ec28e4b1d54423881f0ea221943f181c302d201b495087248b0711ac03681c300ae02ac3aa8847103e1d44432877302d20ff4009846102ee14a41cb85830e492c3e3a888650ee61d3c4318739038605a4036805717ee2c3c1cb919702ed345692992c2961f1bcc6038755108e207c3a888650fc6070c0b4806d02de1c9475f87090afe165c7298d1523aa124c2738c7e8c97070c0b4806d02de015c37986f50cd619bc603867123aa192c69b8e3d1c7e389c23e82e7072e02ac5948b0f0e9e11644318b1b0fda15dc2774d37838605a4036816f00ae1bd417580ab0ea221943f18e2108fa3aac72b8493095e0e5c69b88ad01aa02e2710c05701561d3c43187ed09d609ac12e8eab1c4212bc9368d368c97070c0368057000e192c71f847d1c4e3a8417380aaa3ab1bcc37a8077054a458e17f80b89d43015c8b1464b838601b402b82eb01561d44135825d10ca3aac71087730f36192c95843d982d201b402b86f3016a132c1ec8e91038a301c2708e8713523a54055874f0ea2218c43287430fc63a8400392fb23aa392297dc6f30dea4a341528d23055612bc0424ea1a4a6124c72484af251a348a1ecc4cb02d201b402b86f30dea070c27089a901561d443aa8865108e1f8c40f8c0707b2381c75092a1072e494c59492c38e123aa2950c6f71d7e1c242bf84e509262fec90c928d09893afe7548e5509264a342578d329d43015c0b484e1099601b40e189a90156381c3a888650ee61d54423881f1d420f6423d846b0ea621543c683fd002600540bb8ebf0a5211942f0824b068a0f148db4ebf8386132c2c1c5831d7d381e3a888650f361dcc0e1806d22721c943258e069d43070c2658e3d0b3639021ecc6f3180e1d54423881f0ea221943f181c3099605a45fb8e0707b2166e384859b0afd0f6626580b502d201b41ec4e078ea221943f187730386132c05880b502d201b489c872509260e5c25584ad095e05d47508d3b030e013c04843d987b23aa49298e548b071c242c14bf78e9e218c39c8e0690fb1bdc2d381690dea3b246ff87250b3a4a82391c4af17ed05a639192c30e7a1c8c74592fb02d205bc2c786f710fa45f42d5487d8e464bec43e90e71d2a13448ad930c90fb05bc39193071d2a134443e89a9261b05a40b792fb0b2614a4391806d00ae4c2e8f28d8f01ca0704984c0ab238204a2983c1690e464bec982873d0e4638bc1318e5ca60b05bc2c785930dee1bcc60392d90cde16ac039845922fa348c2628e931d0e12bc23e88e4a607059c37a81b9244637941b383eaa60345f474552ff8de64bf603c84a8a5f7137c0b4472382d205bc39180c7017a03247308d2d00e64b6297cc34f25ef189c54b52f59a5a4a3472752f39cb24a3469d52f18de6134491a91388e47464c391523b88e213a28acc0790de612a420184a50172035487447238e460e5c0b4816f22b2132c91d91e525e2439c75684d11d494bc66c983c302de1aa434e86f51c620dcc1a7889304c64b6472f523b82d21c8c8ac84cb072e1354266848f24760f0c0b786a90d3a1bcc37a91e506e64662974c3f3160d456639182e7038605a4036816f00ae02ac3a988550ed24ba43e691e509be45646c952e98e460b9c03681c300ae02ac3a988550ed205a40b784df0b2614a497790e725ce4ba412091e51b254bbe0b784df0b2614a402b90e125dd4ba60b4872305ce01b40e1805701561d4c42a87690ea221943cd839725ce081414b848d25d1399e131826b1ccd4bbe8f28da28483070c0368240a5d3015c055874f10c61fb49748eb784d63ada974c16f09be163c2ca86f321d613a4338847b0cd63b0a971c0b10601381e02b8e06a5bb138c75d4723a3261c8c96e84d109aa3a9296ec72305de070c0b4806d02de015c055875310aa1da496e927f23ca137c8ac8d84a5bb1c8c0b492d325ba4b8c0b452e782de))) (q (ReplayFast.packedGroup 6 0x15fe13e8eca8143129404e816f0afe08fc8c28c71038e06f45798d7909be0282638c4a5254e2c944d484a50afe374c6388dfb89aa4652638d247055601c437a807502de061406f9185030e12a411f805701561d3c3a9886310aa1d0c3b48c7104c64b3c0408d19058e45ca638c0571b0e31c47144dd39ba637ea72bc1c715e647946ba4e0987e607a26b8ce091b452ca672f8e430c4e39a2592c4a5232d194e2528e668aff027493444a982de031406391b52559122e972848b1c85129604e89b30de6194c2528e950952189c96044a9964a1296329816f0dee1bcc2bf8d7124fe2ca432d8079094a12a495b80b89ae31bcc60386530afe05bc5948d709bf739041358eca9ba71bd403a816f030a037c11f809d1366015c03884d50c4e389c6c2834f024e1dac42387550156031405e8ddb134234726b8c09d1b5e374c32d4b298df21bdc37a8dfa8cb70274948457f813a26cc379865b165249fc761857f1c9d2ca604e865b1ae22bcc05a865302de1bcc37a89a91b8a08fc0c2802701be0aa46038eb7165135c605a809d136605bc37986f525ba136c6e28ea5030a189c01382a91c9d196e05a8653013a05bc37986f509be2bcc8ae927f23723a040c2802701d6094460385e124fe46e404e8af30192132c4d9805708ae395c03780ab0e9e1d5c43188210e7221246b886271a863aac38486730cb535c606480571ae23b2c019847d00c1395e33e8e591caa395c384867308fa2fba8aec09d09be2bcc32989a9019202d40b786f30dea3a0411f8185004e037c1548c071653132c04e89b300ae2ca403780ab0ea621543b4915d0c4e38c46388d92a2bb015c6d18c711c812ca626580b500ae2ca47138d8500e20d3c05591c124293a0606484cb016a02744d980570de61bd46e78c071d02370493d928d054a01c46d58d0d055602ac01a84af23c2021289cc1c71b46364c704c6271b0931c61a781268ca702740b786f90dee1bd470484e121ce31c404e86a90d3a166c1b9823f0ca543ae37b807500e601e468684c511da3702710c2eb1c4d31c604e816f0df21bdc37a8c711c1338246de4c71813a05bc37c86f70dea13846388dc51bf701d48c2818501d6381a638c4e121ce027463880750ca7194c6d74c718de63adc2708c070cd619c463882e700de02740b7805725b202e4579858301b602ac3a788630fda37ec7188eab08fa38826fdc6711d6e02744d9848d21d613ac23e8ec70b3a37ea75bc09d02de031405e80c91bde34b44d08dc498e302740b786f90dee1bd4638927f1b66382603a9185030a03ac2708e078172035406d81b4964b02740b786f30dea36f47248075164931c6638809d02de1bcc270866b180e19c48ea92191c9e36cc7138e5700e2133403a82eb08fa4b645798e2098e302f406492f4965302740b786f30dea37047258b25a3960612579c1c70396367411f8dca82d3392c93d8e14813b05a404e80c9018a4aea0b4c169013a031c05e80c915e61bcc37a8e611d163aec97a8397164615fe313857e95e7027406480bd017605bc69680731217138405c487d87e62bfa2cdd209236d15fe6038ea4813b0274485857f238a0a2c43e457f8b363a2c57991c50b3602740b483970dea2ca43798b230d0215fc75d4af38b364574485859b04c638d2485c59b013a39822cdc09d0b36132c26692f08e530e5c1a78a8e8b3702748e2859b05161ca443ec27904c646947164729813a47142cd828b2271166e04e91c50d0205a4036816f00ae1bd4638859b0e5249fc5798eb7038602ac3a988550ed2381c33b8e09164a21f41cb890b0b25381e8e2872924fe2bcc036805702d202743408c711d6e070c055875110ca1e6c3b981671c0d1ca62cd816f0e5231c495091c5135201b402b80ab0ea621543b48c71013a1a040b491791c12098c9738e3ca2f347148bc8c708b3731c404e91c50d0205a48d8927f15e63adc0e1859a9d6f1bcc74a8e490cee301c75b459b80da015c0558755108e207c3a888650f361dcc93f809d238a1a040b4816709be21f42cd8e079cb24a3c70351b198e24a840b491c5013a1a0426f82631c8238f4704c6770e1231fa638c09d238a1a040b48c71013a01dc8d88e29050e3822394c1c303821ca2950c2631c5d471604e91978d0a45628bbc5e522b7213c41a515989c21bcc33551399cce38a275fc67707b13ade743862718ed381e0b4806d0dea05dc592801105f20a42638c6f30dea4a047348b23165215fe3248b2487b31bcc63f8c770ca231c204ec16f07b249fc04e84cb0afe471487392b91d6e3a5426a8e069d6f4ae40b4816f0dea3adc43e4e079d663a948ac858e8aff132c26884cd21ce44e204ec3d902de15fc04e81c326024c0a04ec57f07b249fc036816f00ae1bd470383eb068a0d9c8ad90e7013a3afc727515b80da015c7278ec31d7f0ba4055875310aa1da402b92ca9c0f15fc1ec927f02d201b402b917521ce456c055875310aa1da47458ebf1c9e1bd4703517589be13847278ec31d1621f4870c6f5072e1c245944ec389c23aea703c39716521c2475d457f87b205bc703857f03860704981917d0e5334dc3948d8e920b1674481457f8e7a381c1ec816900da05bc02b86f322b602ac3a988550ed215fc8738ebf1d2a3a4460392d9120a3a1a75fd27f02d205bc37a887d0b26242c75bc397115a) (q (ReplayFast.packedGroup 6 0x524240859b140215644aa8ec71c3e172c74e43d980da027466c8cc119f233c466884a919aa016c17584d3095e0f62391c02f03ba1bdc0e785a70e4622bc1cb88ad1c7a07743b048af8dee169c37a8e4f1bb64bac72a859d15aa31ac1e88b20915b156409c8b1a913b1bd46998df71d66224e0c584af12a1224637b85a7013a1bd42c68cf919e233442ce8b208f3f1bcc37a8a97151e12345454723826e00ba325c6f70b4e393c6ed8d1d25d639542ce87228923055c0d74489872e4bda1ecc03b23c500be04e86f70de61bd40178077251a0aa400e864b07b236f46e08ccd1b5e373c68680d901724b6444e8dc51b9613146e684af0e12178c60843d98c961bd401786f300ee0aa400e809d0912339c74a80d901724b6444e92ed1d1619f4749867307b11226036864b0dea00bc37980770552007415282ab251a49ec14386a90d3a070c96c848901b2224405c8373113a19f42488eab1c623ab47528d430ce6178c3848cb2892319f437b84c50922224c3cf807d069e0f6471a86731c7d1e7e3cf8aef0ca2191c57b48939c820d3c449489d81b2115c03348939d764bcc14a84af1581122604e848919d9224601780770dea1bcc1548027003a1aa434e80d902a202e41b5814508aa019a244c09d1a02135466c805b09111e7e3798ad715ce1234562472b8dea25344a283c9128d192e01784e10de6475433544918dee131437a83dd1b2e34242578b1317f60f445604489813a33646788cd519820bac01d84af018607969458084805f00bc0f28e571b7907960e181c11a6e04be8f28d8e805f12948e1809d0dee1aa434e848906e60794481864b005e339c7438e2f1d2a363c313812f069639b40ac8491120a1c9697689b28923137c457412f81ca081402d86f315b24bb426f85930a5204bc3b588470f1e092c2f18e92805f1aa434e8373094a1bcc37a8397005e38c46c98ead00b60814072834f153a2a5c38486511d52092c26f85930f2214a4410876d025d00be354869d06e612941cb872501b200bc44e834f0f9a368a03ec55907ba0d3c71e402f872e1bcc37a889111262a3c54b848f0ab235c4313849101ca390476484df040a164c2948241025e1dac3b4884710aa1cac3cf8775002e0a440b8802f00fa0aac0c3808f1a7522ae4a283cd129d22863139198913b1f347204725813a1bcc37a8cd919924be4680464b83ca240c354869d09120dcc2528e491c96389c6c28e59069e135432584df0b2614a412084df0b1e027466e80d90dee393c2d580c31a3a010c3928729898212040334725808601cc06c81f70121192e72a92eb0e122b720f2c6a90d3a12241b9809d0dee1c940f28dbd1b8233346d78d751b8a03641a784e1017201cc32590ea8e4b1aa434e848906e61bdc379872509c219bc39492d90b2601cc22c84c5113a3a1c7458e931a463a3c257847911c9227637a8397112622d41e688a88e531aa434e83730dee1ca406c80b900e6131444e8e8725da3a2c4768d22913b1bcc37a8397112622b445888ab07ba12341a78e30913336041a38d8a8e531aa434e8373013a1bd466c8cc919ce163439447258d521a741b9809d0dee1bcc66e8e491c96389c6c280d9069e138405c807311422274325c4c5091a2262244c4890c96240c392814d0912192c48191e511de3a1c9768e950c4e26ce7488de50dee1bcc2d38e8b0b3a3192477d1e512060e5c4d987cd11de350a4d9d1e5052a1cf676486f70e7924162d5858e8e7b169c39e8eba920749540f248af915e3a1c7548ead072e23be38492a2915f1bdc2d388af1d221f3476448af8de615648ba873d1bca3a542ce862718c91cf637a839721c22c842ce8dfe8e4b027437986f519ce33b468083970c4e2c8c8f2858c8c97122404e873d01b6192c05c91e5029a333404e86f50b1a1c94673464b8e7a0274325814d1999192e271873d013a22bc325814d19f122be04e814d19d9192e39e8489029a156404e86f50c96339a39ec09d0dee1cf40f28dc1199a37146d380d909c202e48f2807321d6169c6e584c5091a1674477473d891213848f2873d1c7a1d86763809d19f209a40a88e7c8e7b1bdc8f285a7013a1bd439e858d25da156406c83971d4a37ac45780b88e7b1bdc8f285a7013a1cf41cb8ce71d16379406c859d120602e239ec09d0dea22b459080b901b233d42cb8cf08ca73a940668dea8aff3a2c0668de48953027466880cd19e1122604e8cdd029a392c2448e5909aa389c02d8db3094a470c6ed84a923ca396426a8e550ab24a5a254c0ab019a393a244c09d19ba0534727809d19ba03646d98e4b1c921bdc6ed80cd09c2122405c85a71caa156448244a5894a0b9c1728e2e894b3884724416f9c620d1c73940a1908e1d8204ec73d0de60284960809d0142497c6de86f500ea05bc0c280df004e129425489b300e2194c717927f1c92122c3138e950afe196c0e492371d21196e02b8af3015515fe26590e681431bcc603809d13662c94050927f0cb608fc89c8b25014249fc32d86f500ea05bc0c280df004e1294254823f2372015c2bf8d931c9601bc57980ab09964bc47524af380ae1d4c42a8769235115fe59280a124fe196c37a807502de061406f8027094a12a411f809d13662ca48dc805700e215fc6fd80aa8aff02744d9927f00ae1d4c42a87690afe189c90a8345049d) (ReplayFast.packedGroup 6 0x1a041f986530e7a473433b8eb28ca73aec3298ec88b07027437b8cdf0e7a160c732489d80ee1be437986f523360a9239ec6a90d3a1cf20bac6f702ea160e26f890483c3027437986f51a0233746688627072e4ba20bac02f00fa07842c1829123d605d41208e3c9127390c3e68e6880fb00bc37c86f30dea01f403b82a50552082416d889d01a6224c485489d80fa1bd4379807705520824017889d1c62397c12c8e14913b00bc379807d113a02dc91a489d8df21bcc03b86f5054a0aa410482db013a227427180b901a222b466f489d913a22b4068890a915b02749088cd8913b1bdc37a8ddd1cca15642d38e610b3a2e0c59083c918d501f603e8893816e1bcc335802f0d090786017872480fb00bc04e86a90d3a1bd40f08ced1cbe392c1cb807d02b20dac739816f11230fb4543487d819e133c055407d9c960e5c72f86f71bd60fcc03e87918dea2bfc58686f71d5215d42d28b008ee702748fa47618eaa02aa3abc6a90d3a399439ec5590e7a166c396c15106e5160e37c86f70dea0b5c0d88583072e1cb43ab85591bee489469947578dea2bfc4e383f3055e3442396c6f51bba347c732818b0ab2254a2c1ce431a3a376c72a818b07e615644ae4291813a1bd466e8cdf19a216341cb887c83c300bc34a86a90d3a1bd40f082911c4e38a41cb858302b20dac3768e2d07da2a1c1c08b0a8b070a447138397005e38a437b86f51bae0fcc57f855900fa38f2148c02f03c2160c91b82908e5313348ff429180b647ac0e187290e5a0e5c10287571d66133406b806d1cca033c055875110ca1dcc3cd82910556477c8d981871ada038c0b8472d8eae3952394c6f90dee1bd416b84c50e520e5c3b0872d1cc23acc1578559138d1d8669987578ab2056439ec6a90d3a0dac2cd472d8dea12bc4e18b13055e156473247298d521a7437a8d1d1caa393c2ac84af16262fec1e8815906d62b022c1c02f03c247ac37b858300fa05d6068805b038601b43928397040a1cb43a888650ee61e6c14882ab23be1ca40c3817502e203941ee472d8e5639846f78eb301964a7a395c4cd0156033c0668ddc8e5303448c347258dee169c7218ddb1caa393c1f986538ab216745c145838df200bc37b84c5036201f437c82d70dee1bd42d38583072e22742ac895316262c8457f89c700fe079c68845838dee169c7218d1d1bb6395472784af07e616745aa41e1a3d6070c036809d19b233c466e8cdf00b6033c2668397040a02ac3a888650ee61e6c14882ab055e0ab46608cd500e601340f091b301a6331404780e3030e05c20f0c3970dee224403ec4e3120900be354869d0de61bd4353802f016606dc03e8dbd1b8236bc038805b05d607844818dcf24f64a3415284d51b563434155803b07a6079405f92a51b4e15c438481cf06e635d46e4853b069e14ac56943d3895e37120f0cdaf1b9a078493d825f1b5507866e08dc5099a02dc379866f0bc237340388daf013a33340db81e10186033468687291b4d07866d9820505d6016c04e8ccd015609a43a98db910aa1e340a8824b069e35d203ec07d1c5e0784724927b1c1e097c74941e1805e01f47178e8707a63a5431386530d521a741b981e1257a074c92489a924a2016c04e8ce700da06dc05b80af01661bdc352857f01561d44432879b05260aac2c18043012613042fc84010902118a2c1ce8b1d0e1be437b86f31a4613140d884af031625da0f0cd8f013a339c37981e125da2b641a585828ca7073c0ee872487a701f401780b70de619bc7498e2f013a339c37b83d303a6097c70780470ec243921e9c07d07a600bc7498e2f0ca60782394c1ef0e47010c05780b30dee1ca2329c09d19ce09a42c1c1591cd90f4e03e8e871d16133401780b70de619ac3388e931c5e01b409281cf03ba4a4c6f2857f25da0f4c93d825f1c1d0f4e717805b013a339c0db80af07a611ac237892d1d0905a60b48eaa87b319f475d8d3b1d9612bc60242958c4e0a5203ec02f00fa02bc33e830884831564870873c80fb01b401781b7016e1bcc337866b0bc219c403e8e311d56016c17582411b2603941a78169040a1cb4125416984be05a2120cea5036e073c0ee8deb0ca63aa42c180ab0e9e218c3f6824308f23a9a03ec02f016e1bcc33780af0166027437c86f70d521a7437a83d906e601f493d928d0552131400e859b0482074c0d887230e561e4466c472b869e368412f8d7c8e47166c3cf816b0e5509062ac8e1f1c7a097c763407d8d521a741ec8373005e01b40db80af0166027437b84a500fa074c3918241072e1d5c6c08cd91c6a375c02c80e50086133406680ab0ea221943b98171030e1ca639480908eaf074c05b86f30cde02bc04e86f70eae0d3c66480430f23019c3b0c45923e51d5e102805b016e1bcc33785e1036e1bdc37a879f152e2a3c12584c1091e1e4402788210eae02ac254848121c909060e986f71c9e376c7138d85099a033495a82408e471be437b86f5098a06c439183970f3e1d841a78e351bae224c68c47618dea35e46cb88931a111c8e7278ddb1c4e34746c284af03160d3c4a4407d8d521a741ec8373005e02dc04e86f70d4e166c2c692eb00fa0e5c3cf84c10902100429d846087b300bc37980af01661be437b86950d521a9434e86f5039e0774391927b251a0aa42ed81b1003a0f640a8806706d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1be437b86950d3a1bd435381570a420c24180859b24da19c489482ab098a06d41c98183046200a406f844b07b238c46c98ea51ac23a9c6948e97069e14442598abe87b30fd4247848d07b10fd602c805b1b010f661f886f90dee06d494183d907db02ac3a7875310c621543f6876909d6049c1a78e3487b31be437b81b52506365c6848d791a7e033401c81e4878f08fc7258e271bb648846c28e4f00e2016c1a784cd019a02ac3a988550ed21e34093805b0de6037c0089157049602dc942416f82ce1f0c11f8075013a1bcc37a8cd919da3344664805b05d601c40de834f025e340426a862719ba491c93d928d05520aac66a8cc1004e02fc01d81e522ae12340ec8add0e1233e2097c07100b6027437986f519e212a426680ab0ea621543c6812f049607fc10282a919b904be37983c6805f00bc93f812f00fa240a097c3d9005e04bc04e8ce702de383c0ac8e6d04ea3a4a1ecc3d9072e0fd4097802f24fe1aa434e86f507f205640a6836d09121cbc1f687570b06364a1f6c6f51d06368c1f68349150d1226354869d0dea0db42cd923707ba122472f85839ce64afc44844898ab248cc73243f987ea00bc93f807d013a337c6768d010d02194a1ecc12f013a00bc93f8cdd07ea390c37c86950d521a743b98e4707da05346c2836d02a64b1c376833f15660e1c50d416f82b205ba14ac1cf017105be354869d13da05341b6412f825e3a1c017927f1c9212240b78e950c4e379472e809d19ce1be437b86f30dea1a047458677175e2cd463b83f902d639b4248899c848331ac3888b82825f1224017927f0de61bd40978e5f1bd6392c1f98397161a2c1c3c892370b063ab20f0c207047504be01784890df2078493f812f052a0e5c14882410dee1a5435486a50d3a1bcc37a872500ce137c24085ab0dd613042ec85890b1e443422c80b304a20954103836d05a6055c04981af14020f6431389568e4b1bdc05780b112090a563408e431cb2376c72783f30cee1c145db42418e4a09041cb8e651bee0fcc14a42918dee1bcc37a8045008647740248a01098e254c4ab848d12a1078693f809d19be0a4491b81e089130fd4097809d07f6339a1fac3f5013a33b409783fa87eb00bc09783f507f719f41fbc0d906110fd693f809d1a021f3466e43f1854a37bc0618d10854b033405f8d2c85130a2414b412f805e01f627090e6805f01f40178db51b5e09946e6407d805e0274036807d19ce3a1c7178e5d00b60b7c15283f703a63a2c097872907e21d4c1fa8e6c825f070409743f79cba38bc1f88e6d1d2234dc04e8ce705be016c0368e8b10fa1d4c1fac8550ed205346c780e50696049a1f8c09d02b2339a152c07d005e3a1c0368de5037205bc9248e5d1bca38bc74a86f30dea1a0415280770552082489b42a58196016c16f80ab0ea221943cd86f31c9208143138a13052505be91b816e82eb011c033416f9bca397474885590dee3a2c2d3859d07f62e0a03ec06d005e02740e191eb00fa05d41528ced1c62397c7568ea500b6134406780ab0ea621543b4814d02b2364c0b79230854b01f401781750d021aa434e82a507e20fdc1b583f50f3e19dc2448e348f3f1bd439ecb09176e0f445584489a4ae19dc3248e77068e2ad21fbc175013a480403681c3005e01f40ba8681054a12241f8873d02b20274354869d0dea33c433b814f06e633241a78a9907922bda1f8c6a90d3a38a41fb836b1cb60d1c1f888ae8ceb1e7c1e48ac8891300bc03e8175054a1aa434e88930cea0dac3ab84891c4d1d5e37986f5072e2282244c4891c8d19d63408675054b39a472082a504c23a0a39ec15900ee027437986f519b2016c3d582ab054e0824908467582b2194e04e86f30dea337467883970c4e4962244c3ed068e22ba1fbc09d02b2337a152c09d02b234020bac07d005e47ac0e1806d0d521a7437986f502ea02cc1528e311cbe3ab46f5805b07e6032c4768ea903ba0dcc6c99257069e2a1c55a83970caa1924725921d05f90a960ba80b3005e01f437986f50ca6077424482a5113a0b1c1fb8dd7241a37721fbc2ab0d521a741b9859b23d6070c03683f707e6032c92b848f0e7a1d5c6c080590cea0bf23abd25700b60bf43248259156a0d3c6be473d8e7a39021fbc6a90d3a0dcc7148e6925360fdc45744898d521a741b991eb0de61bd439787571bae376c6ff8d79069e12223abc59b038601b41f980cb24ae123c6b8805901561d5442387cf0eae189c4728e268eaf070c7208e59069e380a397c6f30dea2ca494091988ca700bc04e86530eae337a14ac6f30dea2bfc14a8b0682eb00bc03e91eb038601b40ba8e311cbe3ab46f583f3115a1cbc44e48ed9bd63ab40e1806d0dea4ae438480ab171e2c343a7816b10c61e0c0f448ad9cbe37ac1f98ead0de61bd47258397160e2c342c1c6490d022c220bac02f00fa05d42c18653113a22b46eb80770de61bd415282c7241923961a788af8e0a2ad2456d1eb038601b41f980cb115a390490384df0b1e22bc3c488470eaa02ac02c91e51b0122b61f981c300da22b4397c05b00ee1bcc37a82a505560b1c39782591c3122be2ca81ec915b01dc37986f5054a0b1c39ec2591c49194e017807d0e7a1a9434e85f90ca51cf604e8d0119a2163467c83f30e122e3a329c6f70d02169c3298dff1bee37bc2ac8ebe8ca7) (ReplayFast.packedGroup 6 0x166c247816f07da0fbc8ab81d907f20d240938de087df08fc1f74489805e060411f848909531bdc26243ef81d6057a0c0c015005e02740c0815919da339c03881cd230a06640c389a1047e027466f8cc92426330466282e100b2071c01c83ef01021d1443287510e5233c21f7c09d05560abc9238cdc830300540178167013a060493f848b0952497c6738e871bca397402c81bb02ae01c40658d5b01c23a3c1f781d91d2219d42c143ef805e059c92f8de5002a397474381bb00b249fc24583ef230912a600a802f047e027437b869d0d4e12a46768e5f1bd6364c0ab80cb07e63a9c2bf81d91d52169429d852b0b322dd22bfcea7047e364c6b080e100b237ac9149185030e07a43c388550ed204a4294852b18963aa2254c015030249fc245802f0952055c1fc8059038e17640ec8675024e351c6f98df701c214ac34a41278d3a08fc353853b0dee16940e3857f01960fcc093467589a64b52093c05900e201d437a81270306061c8c5457f8dea398c732852b0b322dd458e83c918a1049e02c802701be093c1a2857f024d176601780150df249fc24584a907f2071c02c80750dee1bd48c28185036a037c06886530bb219d434ac57f025119d66f985290a56312c6fb4653899602e22ecc02f230a061c00a927f09160fe40e3805900e2176406583f3231517660178059002a49fc24581671aaa01f459487c3068a05a42bfc76b108e1d542bf43f980e2005493f848b005e08fc6bc8d8707e617641fc807d2495176693f86f311aa01f46b844a980e208fc04e8cdf23f233246688059038e0fcc2548cc501c217640ec8cf909a602ac3a7875310c621543c1876903da049c09483450ae6166a2ecc09d047e332402c8071230a061c0f487870f12215442387690eaa04a405585290996134c2c98cf88953027466e8cdf0df2475c0758cc105ae455c15781d913c21c1c67c4181802a00bc11f8167013a0fd40c0925f19ce3a1c7178de51cba06ec0ab807101960b7c6ad80e11d1e12a48c281d91d224a742c1c52b261112a67478de51c5e0b7c0dd83f507df061c74580cb00e21ca42cf91910e9d0606017823f07ea005404e818119da38c472f92291bd6364c0ab834f01960fcc6b081690eca3a9c431878303da167c7524181805e08fc354869d06e600542cd91eb02ce1f0c1fa8071091e0fe40e38181015e02ec2c180aa830300bc00a823f0d521a741b9859b02ce1f0c247818102ae0fbc246806708d608fc1fa91eb00e20fe40e3857f0e9e1d4c43188550fda1da42c181d90bb2061c25480e11aaa35946b48d6d0b2e13a40658d468bb3071c11f83f500ea1bd40c1921f01be0d3c0948e390a5638f22c1c23f07ea01d437a9185030a061c06f84a88aff01c439580ab24363982254c1c70e9e1d4c43188550f061da4093834f1c52375c8fd8e0887f308fc6bc8d87037a032c1f980ab0e9e218c3c181ed03d2366c2cc81871b3a07648c241818b36059c3e1848f00e247ac11f83f500ea027437a8cd919be47e46648cd1069e071c1f980ab0e9e1d4c43188550f061da40b48cc501d6482c0c1416981c2049a00ac169005e01d437a8015039a061401389db049d00560b4927f005e08fc37c86a90d3a0054743818102ce497c04e8ce707de03640ab8d5b01c23a3c033846b1bca06ec93f8e491d1615fc266859f07f21f0c252c62700fa3a521fcc059068a049c18487650ce2218c58c418186da06044f68582802b005406c83090cfa01f40b441e58052112a00ac169005e0274676807d1a02027493f8cdd0c4e1354173823f1992016466881bd00e233c425480ab0ea221943cd87e303020aac14980150406125466a84af24da33020b4c02f00ea1bd40b481cd030a009c0f2834b8de61bd415441e5805e05a411f86a90d3a0dcc04e84a503ca339c71781591cda09a474941e58dea01d40e6818501be036c4d081670f8608fc1a583d907f20fd437b84c503ca392c7568d931d4a34a403781c7024e134406191d087f301d448543ed87f2166a1ecc3ed11310d2e0ac859b013a1bdc66c8ced19920d3c24684c507b105a601781691d0e02746738de51c5e059c92f823f0d521a741b980750df21bdc34a86f30dea1a9c2ec928d0552009c8ab818303b206d474881571cda3a3c37685a50a760d2c863859915c1176604e8ce707de0364033846b00e237940b3925f037608fc1fa84a51d1615fc26680ab0e9e218c3c187ed099a06ec747859f09de0f1e38d81ec82df0f1c2cd4169805e08fc354869d06e605a40b743ef808a01d437c86f70dea498a0f2c59b1ae212340f283d882df0fec0b741e5869e389c3138e4082d300bc11f86a90d3a0dcc0b781670f8601d437c86f70de61bd40f28287251a0aa42628027030606d40ab859b02d20f1e24683ef07da0f620b4c1691c610796017823f0d521a741b9816f01b21be40f283c70602160e16c8489a3ae057a1fcc48d07b10fb61a4834f1c590f6633a8aa0878f05bc37c86950d521a740ab83430dd60e4a0f2c02f047e1aa434e837302de036425283c700de059c3e186f7008e439423583d906120c049368671055613140f28e311ce609a475541e587e2166c1fa848f091a0fbc0e380ab07da1d3c001886303ca1fb42758d2c87df36046bc8d8b07de0d1c55043d982de011c872846b01b2059c3e1823f00ea)) (q (ReplayFast.packedGroup 6 0xf9c1f483bb105920ee2d785d2906f0e5c0e1817090670fa4416c31b221d20ae1e082d8904b077c87a48238b7a1762410c5010f81207e33080b8903303a40a2481180aa1112407c1eb010647bc3c2480d8b6e1762405c75f0e8d1ffe18783988feb12cc04147eb8ad214823f4c59f03d51f9e094917104951f8e05783e88fc300ac22347df8d661c023d0c5990a5607ac3d081288fb31dac8c747d58ed64aaa3e9c51102091f4688a823689ff0aac27f47cf880211a23e6c5690e011f2e270840108c51f0e32087ac841b08dc10685d88f7b1004224474b81021d2c14941a5834a069c3804407880e101435847b7a2de18fa3d5c7b90f5913fe0c3808e86e3473c31f436986d21a8c1b844fd89fa13fa3d4c11721bd1e9603792268f3f032491d4243899e090a3cdc07124a51e5e03592728f231acc87c4169837605a23c6c1bb25ad0f6e03583da8f130144915406180ae01820b8c06d02e102160358084852701bc149417380da05ca0bbc06d02ed02060358080892b01c424a424b80b6092a094c059025104ae02c812a825b0164096449380e2124a24bc071092d020e0358082852f01bc14b449980e212620b6c6b302d91e0642d88108eff216c3de477790b620aa00bc855002d1dce42a883a8ee32154405475f90aa1d7a3b5c86324851da643187e08ecb1f543e547578faa1eda3aac7d50f511d4e3ea87968ea31f543c0474f904a20623a2c8250ffd1cbe41287ea8e5720943bf47299096210a393c84b106d1c9642587e88e47212c416464190d2190238fc86910791c1e43488328ddf1f4c41146ed8fa6203a375c7d30fe91b9e3e987de8d2b20844244691908e207a33ac8471019193e42387888c9721943ec464390a61a42320c84d0d21005e39380168c7f039402c915e83d306e40f4463d876e44d231dc0770e3d177e35986ee858b01dc16244a180f2128204bc073012d024e03980928bb71ad42ed43418d720d021a1c6b90685128e03c84a2894f01e425345dd8de618f2154c07705510a8603b82a0854701dc15142a780ee0a9a1d7c6f5075d148635b85208bb31bcc320409180e60242047c073011d025603980948b371ad42ef458d8d6a1772293c6b70a4d148e35b85228a3f1adc28f45258d6e14922c1c6f30c7d15fe379864289531bcc31d433f8d720cfa19ec6b90679129635986ec876b1bd41da43b18dea0ec21d6c6f50759124603a8c2882ff01d40bf417d80ea05f20c1c0750305002e242800a869701dc1a5448f8da244a2245c6b9220d122620490fe87f3011c87243f5813a34021f8c09d19e90fbe04e8cf087db027467643dd813a338a1ecc09d19bd0f4e04e8cdc854b02746604291813a3332147c09d19f908fe26f846084030b4438041e980da038c0c48170835b170c01641ab857606163d9818190961e920b7c1ad0dfe06aa0b6c6d30dd5049e0368126825f074c2c9412782ee0a5c1008776810f20843e8400b802a471c00a86f500160f92017c7d30fcd002e37a80150d3a1aa4005836f03b60f9a005c345002a45f403886f90dee1bcc37a816d07ce488c0ef802f0016021c93d928d22d606c41558127245a055c5008940810f0d1400586f5002a0f9c05780b302da45f437c86f70d521a943538087025e010c936806702ae08640d780fb005a024421284c0825f1bd400a83e7015e0c048be86f90dee1bcc0d882d9245a055c9378a010e2e258a043c3450016005437a83e703be0274379858d02dd002e01780150dea0f9c0ef80b322fa05b491183f500e20f0c37c86f7001649ec946916b069606c4155801d024e12a40ab921f14021d943b4886310aa1d0c3ba80871b4e468c63d4087855601c40978d0d07a6021a097c07101ca05cc964848d010f02fc0434127813a3334668858d19aa3304072803b031602fc04081730e8602ae43187708017005437a83e703be02dc05780b322fa05b491186f70de6049c00580ab05ca189c1478daf1c7a459c14885590cde019c2d38459163502ae00a86f507ce077c8be86f71b660604262864a80171bd400a83e722fa05b491180b3024e00bc0ef8071078604bc0c083f10156369c63d8def1a22055c07284d30ab212bc500800a83031bd400a83e722fa1be437b84910e4502ae05b922307ea1be437b81b1054a055c90f8a010eca1dac43188470f061d5494c81e924e202aa097c6f90dee36cc6ed8e550ab2055c2d28e53035e354c2cc898a824f027466c8cdd05ca189c0978d00805f005437a83e703be02dc8be816d24460fd43798d811aea35e44338d9d07ba134c093802f02df193c5c44127802a05b437a83e703be35d41ee917d1af21be437b928d036234240c5895d0e222632017c0710de636146b882e50cde365c2f080cd0dce092a00ac015030200bc72f8e7304f63aaa017c02f02ce1aa434e823f03020db43e1812702de49fc2528e4882df049c7178181024e39b400a82611cb9049e017823f0302049c0e686a90d3a0db40b786f500ea06141a4c027049d05be01781670d521a7411f818106da1f0c09381cd13421bdc1ec84c507d9049e01780150302059c354869d047e0db43e18489069205bc093927f09150d260b380750dea497c6f28e6d1cba01640dd82611c5e49fc1f78e4922ae060c0ec81870cea4632093c02f002a060424481670d521a7411f836d0f86) (q (ReplayFast.packedGroup 6 0x1dc4114da7a076411c31390509b4716c42e78b1b963620c26d0c07300ee08c416c4d9d8826148a6cdc2210ba9365e2b2891e9b2715b4262467f8cbe19fa6c7c5cf1b171c8c3d94d85861a0cb26bcc5631581244e30586171225247e03c807309892446110890d8b62173a477c0b300f20fac00a48d58e2a1c2c48848cd891a18a245ac6130b9d22962d8828d0c551076246855a87c712343174355865a08363ab880080d30d54034820d004202cc0a283e3114a10740b68872914b360444bc8df0e22248a20ec14f02961072436c8ef05b11fee1108c7080d301a41aac8b506aa22941e488968eff1c4c385891e80d301a46c9457b9b0a3f9a034c20d1afa02cc1f1857b041a22d4034886c883b01cc03a835391aa363a034c6c30622049403c807300ea05ac79c8fed07361f1c3bf87fb06a60dfc20e88cd0ac6159403488c1117603f427b84b10a2d233603980751e7202cc05681fd119a3f4c0c78f8d0236366c460457b8af621b246acd8b1f2e06347a1486d8e2e231a435c7c50f7515ee0598021028a2434560820d116a01cc03a83e300d221b444b816b114a0f247c68f39031e3f4c0a783891fcd01a66bc806906ab0f141e888e280d304946be816b0d860c4403c807300d201dc03a88d507363e347f28f390f8e1f2401c818f0efe1d3c38b8fd306aa2304435814d05ca13dc2a68ed50aba238c05e806109a615ec8df4d799afa05ac6cb814f1af1363e6c78fd29af301cc03a83811af1365e03980751b2e3e3a6cdc07300ea13dc2a585151b2f3f5c0c78f3c921b02cc1f58147029608344868d938e2e225a486c90d1afb1c5c438490d9afa220a1edc03100c248fc1ed420d841a23de38b88838e16238a20ec41d112e0e14441441d86fe0dec443420d804202cc47b88b5028a10741e083bf07c6083247bc07300ea053c0a5816e841b01e4039801900ee360445188df10fe22341e2837720d23dac14682b112360834815441d804202cc0a288b5083a053c0fb8d8111be1c74486441d804202cc0a2913b030e01cc03a816f036203f4089814b029215b46c088f1120e228c47b888d06f213dc03c807300ee49743da87450a2e105420d841d122a203448d848d1ede3bd4835828d0f2d22d645a88a89b1f3e340c78f389b1706240c58f1a9b0f06347a348b58e2222d26c0c6d3094935f6039837f1b0235f46c2cf6b03163ff26c0c0751fce35f61e283cd116935e67d58fe9031a3dca6bac20f04a135c6966916f237535b602780929ad3085410b86b09acb03946734d6180e2134c3b54d5b84fa34b48274d5581aa0b0c0494d5383ae0ea40be4d4781b6074405c4d4381b634fe0e980b89a7713842334d37857e34ce10482a09a5b34b47778267208134b613d826104f23b9a694c71717592f9630a860f17c934763898d1c8c07180c30485fd17bd348e68f8d230e1a1c445da4d23997a1c6c5dc4d1f8e261c2c68ec717176d3466228802c9a2316c42e94d0d9a2a02e403a910e9a1312bc2568f1c909b21347c284d51ef9340601884af010533f62ac8492909b13344264cf98bea095a3e9c03f0fa533d62ee8c068ebb11d4288875d00c133c61d383e499db03840728f0c8ebb1d740824ce780b24c22671c1c102e24a540944cdf80aa00b266ec5bf19b31b643584cd584a200740334cd183aa03c40a24b2589b22c92666c1bb23a204b2664c313077e0cfa1c6c6d5071a1292662c0d5012533062b6808d036931ee1c8833e98ef158c2d54c718b5e173a632c707104d312e41485ce985316bc8f64c058ace16925fdc5630e012e262b1851e97071b542524b3581d605f2594c6ab223d2c962048462889b1ddc42044438886007c2264b23809e12f4590c40308892c76894869f0bb52c6e3ab832a96331ab42c64b1387221292583c69f22512bfe40b8725096d2bce18a910e95df1fe441485cd0d16144a573c41b096d15862bc856095b308c41a14ad78db60db256ac435159314042914ac581b6168c0e990f6958314042904abf86260d02547c71f0f452a2e21d858c950f1b6c09d836c94270a741d94a018b6e12a24edc6db027614ea4e3c435223d270e2dd802c936716ec2dc802c93530ee438049a1823e0d0a4cec1010329263614e85dc931716dc2ed4977853a0eb24b1c30f07392576036806b03ce064a48cc5b10c5d234e46987111231255e27b855e92ab0ea4922495380e213543b5495180e6034c05c494f803608da4a4d15b0bcd2516027809087bf0e5c1ef494197ee4bf420190e8920b0ce4028823c8b1724140e0858a920b24147dc81c91fdd24160e381c303963eea2c5c1c503863f320fcc4df039a14bc24881f90b15240e01c8059017e02040b48d4b0e8502060c7808091df1ae435a823c91db16f425448e58ace06d246acfed1f5e06347bc48af8aca05fc00d8090915b010c04848a183aa03c40be489d81ee0c540be4899838e0d3c8dd423f880214d411f474b85ca08143a54893818600f42598084835b17140d64891805203b407784690be717b42f986b090fb171c35848698ad61c02433c40d08161ac23f2c06f05ce1f92144c06f05ce0e5c14448658aca13020d4c2cf03524532431c8150ab5216e27b855a90ab0c4c19e485389be11a2426c4d11f01212e267876a9093076c05c4847a47e020a421cd4b231d20f62db911e905b) (ReplayFast.packedGroup 6 0x62c79444e5844a31c225ac4e50969477620d9118a3b31024253483382fe20ca864cb8f21922e024c2c5411309475e18d83e1075947561d691d183ae05fa8e6c71d0e1e23824d4c6f51351472e2bc855a8eef1ddc68851c7816e0fa28e2c02925f9470e8e187110e162e328e1cb8f0e2e32021ced131073947068db91a4a1ab46e438890d4a3732dc438b8c409fd343847f44c93a3721c6c38b871d192546e68dc87150e262e5a8dccbb50e322e628dbc5650b4546d68fb8711247946968d291b18e2a1c5c3858b9aa34b469438891a98e3a325a8d2cbb90e1e2e62647cbb10e3a323a8cdd19b23471c5c7dc519b950a1c445215199804e0aa28cbc01f04794656283802ca323059c4ab518f83de02e28c6c5650fbd462e28b91878e8a20ba8c2c4110806447a8bcc2170412176a8bac4331b8141d60ea80f102fd41ce2ba90c29ff741cc7fd859d20e945ce3248651191529d6324865114e92f0e2a2854f178545c6016832322df142435851678e1625a23eac0cf0fa9457e3498700a2bb1374340515b8d66348a40cc81902c5455e8ab87110e3a321a8abcba50e1e2e4284bc7110e2e2cfa616cfbb212e1c445354b6596ca2dc43868b6c96cb1c4438d8c3e90832104388871d185921065b2870f16e118c62d986510c6118be3c088410c5d439e8ab871b0e3a439a8abd1570e1e1c345cb5157976e1c645cd515397021c3c5ba5139a12e29ac3888a38a26b106488d4b95972a1c449324b95a26a2e5289bc3771b0944d63878bb2a24b10fc883c2330b1943fe87f870d0e1632da87fd24f197543e687c90fd8e1a1c6c52250f995061c445204b2d839a02e2580cb2d0e222c02875c7171729439e64a8711172d43962a4854b12e12abe1bd8aae8efb1df41984e619cc21462870c71d21bf2dc486ac70b16dd431e3858ba4a12f1c743878a44a0d7083c15450698e321c3c38e8bb69fdf03ac0914bcf8a92152c29e8bce9fdb0e4c0af4fe998561c2c6164fd39fa6165c2cf8df49fcf075c05c4fe58a9614f452f4fd7839a07f27e9cdf10b3a3af27e6c5490a9629327ddca431f731c2c52245fb8bf62c6a6adc05d1ab51e860df87a08fcb070c3f2428983860a22083c03f020d3ade0648eb69d531374754493f818a24fa736c0bf1cd93ebe06281ea87bf0b9c1ef489189c2224275dc0db03f902160398eba807700ec0424e3184ce38c26f7c1c51bdd373635b8dcc980b07dc6024be58bfa2f923fac0c30fe9338e0728ce2915f159c4574081807202022b0c4f90ac11e9617387a484870334121479b89aa1e6a3cbc0310f2d3ce61088f38892713342494fab83b205fa74ec0d51d393a0601c8e809c9f15b47274f978bf631c27c6c1df07d105a602c8168813b027487e4f8580da1bcc03891d883071bd40c180290de6460c05b92fd03ae00527b9c3151ee536861de8da09b8b044c6e24ddd808637727c0c1d9092118ee31a863a91df1bd4477496380da01bc4b14f7d8e1a1c6c47048b5844a22d27bcc6a122513dce1db83ac8ff718043fd4f478c0208841418c711e8720a43c941078a22041a79ec027003608f2731c027076a398c1d64f3986ae094a77ac20704a53bbe18a83b7075d206640c81649dab138c765c1df0b1d37861028de09d9301440914ec7a12e428c313906c9d07106c6884d879d06361c7eb4a4b8ac6148230dc0db0b51184636d86d908c9181630886050c3632724b7ca4b178e04044b74ec38c3e18745f0460f8bf618443078be68c072f843018bdc9d7f14bc8a94ebb81a243d275bc47b0b3e13ba456c0d111593ace104823a966b076459a4ead8d62101c755c5c10059124e1ff84ad09253aa631b92fc9c53083c151493f8382210c31f4421808211bc2e5842092670ef47144925927e24941128932927f087c110893e9d4f159c86a4ea5853a0b4a74ec2c31d2f013c0474e958ad21492749c19b01213a460cd817e9d1f13dc2894e6d807239b2745c1b502fd3a1e11b858c9d0b142c3584e83831e062479e47338e661ba2740c18f017e020a73ec6db06e539de082875f0ee939b60c7880e901700e405f880a9cd3447c733c6ab0a49021615980849ccb15f4377876e8e631cc42764e63877605fa730c8010eae0cc2399c7330a25397e1138e5d8662362c2ea4e5b82aa16aa72cc1bb03d90fb600583ec9caf16d42ed4e399c723b9a72ac7af0661394e2b48ac09017063c4054ccd869e0bac6664e4f811a13226b2c1c11ac9392e112924c9c93089c2ea480b8106202c0824e478956112a721c5af0b9914b627a852c9c831b541c784a496372c6c6384e3f861a08942d78c710d9a45b271ec64b083d38e612c8eee99830f046604e35857e0c02718c26304ba407a714c23116320cf2436c6fd10d9389e36d88669c4b1aac35782189c430c6c70fc3b9075d386600f80250056385686685229c1f13842314e03816219ba6ffc4bd1bf7100c2504df7a28e093a6f9c3bb21a537be2ac81769bd7072c17792e09bcb10443584de185ca092a6eec0d100cd376e26e86330822128a6ebc729102d374e24286289b9f0c440b591248ef71dec0c94dcd8a02372e36d86b09b9316c42e64dc5871633226e0c5b5223d36f6397882e9643176c88f8055164136d618c810f068536ce1e0808d05ad36be21484390059079600d81e49b57013c04b482380f2)))) (q (q (ReplayFast.packedGroup 6 0x16aa979c6a10a3d4bc633b873090c7218c86752ef95661c4457c52ed88021192975c5b10c514ba676d900d04c6407a973c5ff196143fe36f90fea5cb216437452a1861a4a82970c7170e2627725b9c4f709ea2dca96fc41b1f392d2e5f7871116954b764ef871114314b6e5f892d98e222d3296ac56724811b2636386c915a14b0e058859297172e2c95dc7110e3631fa5c5cb8f0e1a2e2a7cbd16d1f2d4a5e27b84f9183d48762b585209baf375c8674eab8dae1ac42dfc5bf1d55472e21884c0a30f104c94b513d8dd61e2a864cb8d06ee2b6a85bc3831719047608e91a48a0f141c66e4c518f3213a25cad2c3104d2dd641487f9121a4b5428a4b558d921b3c628420d841a145a431d0b71a211f0e8c38e82823b04748ab816d227a472c8648b9516aa09042468e4104821f0c431871109f22dd2431c5b1227209043e1871116ea2aa42bc88628f871f0c5cd50c98d660eec37a88690e3a1c3c8e58841227a2e3c5af8a45172a278420d848d0b62089c2e9816d2192209a39bc737104d472e1dd86f50ada1f7a431d2d910c529ae24691ca8f8731ac50385b115c631445358227061a13e436787c3243945ce8b992bb19294b6618686cf0f014b5e11289b4a5ab03f410d8342988715d42bb8c428c5716c431552d3844e3924968c2bb25631d5441852a1844e368a7a1cf4305093d1e1248f46a53309242f3528d89ba379497e527d9bae18a293dc02b0a1548ee28b91871b9148962ff8c70a3f3089c91350b7a25a209a802c86708d13f3620d8e8f0fa3461c2ea411d823a46923d8c53b09be163a08ec11d251a4a645ca8841048213dc7208b55091a44f489c87b1227a0eec7e687d08f63059c8678815102e1ec4394848f24f648945714b5596aa1c44601411da532210408e928d234a1c743878b9521ce24bc5af923b091a05b48a985890a7a15cc85b4c69a23e015411b44b58dea4a8208ed299023a44f47f4411d8e2a4a3489e91f918d2047425a4c8f8a0e436208ec3bb062a4ac408e9005191e447c93e85daa59f136c5fb527d82f249f2965c5070d6146462429190a593121420984c0a58f44b42ae52c3a25a4ae208ec11d046a0d0a925c30d043e492a960cdaf223d4afe714835907594af61f483aea4bf46941c78b8323494896186925f24951f4691287d10bb54aee3238c8c93ab0be417d89d4a54b136c251511b882a446a647d2a5244a0c841918dae8a2716d42c644b589ee1c3c38a8c8f17e2152420a84b52576144a3e8c0550fa14aee39287fc9cfb04ec73e52b989ee433a95bc01d0056111295ac13b0a854a967e691130bb5336635a85b519b140162dd85b920094a8e1c083891435288651c837f144149c6570854915753f3635685bb24e1291e5238a4d14d2152452c4a47a5463f342a78a46a54729242a68a5695972b2c2a68ab8a5270e1c5ecc37925492f3e94992a2978701d4853454397b22f3c5e18542a00f42ec803859d217d30ae95583ac97b330ac95a8bd898573064615854717894ad62a0854d17994ac603a802324e12f665ec853f189d150e60f854317914ab635e86c30d7e2bb2854c3891489429e1d783b100ee4aaa852c07500ee0ec2802c3bb255600b40bc9270a0034004853859f200940062cc85972001400e80190a50b3a42a2955c321064600b2954c07500e606ca953c1f5036a03440ae430581620c12952c38315654a8e570837717314a861d6863b0d614a7e1c9815aa53b1ad4380529b8d6a1bd419085bb0d614a662b583bb0d6a1bd438044b5982e2fc424684b4a44b447c912859aa52f13cc28f52958a02147a949c37b070a2aa2948c5f9251f1384230528d8d6a37ca945d101046d472e27c91ca9d5b1bd401683211d594a1620184a6a507012c04752819b1631c293fc383176149ee388920b172549ce21d851e98d331a43878c808b831b642e086b0a3af0c6c8eb80eb221d49c6151910ea19344b4864526f8ac6168a934c6ad075949962098524a4c7100c0298446a4bf087c503525996be01fc4f052578dae1ac292acd8f0661494e7a18280a4a31bfc2b3817f221d48d620d9234988b13d4622524f8e2a1c5c2a08b74925f24bc635524b86f20caa6f9c6f51be549265f8870f17b1301660291eaa48b32ac3888ba2a48701542244aef88362bba91fc21b00f60a1c16c523d831a12da91dc4111d0e4bf28ebc31b221e475c0bf483382fe20cc1d8523786ea1bc228cd167134d0d561aa8518a46b04048f28d10a4671c5c5af5231803a093a915c30d0f8644da914c30d0d9a19022f2c5b30ca217924e1c59b0bb610fc4e15227861a0caa910d221244548963569112a4470c04342522181b61a1290fc6d906dd487618683770655486e25b8dbd0ba5486617892158c8a1a02909c04d012d484636f90d49bcb103c6f2520d8dbe46d24f7c9ef0e22273a208c02b003e1042743c0b11d0d482e2d986510c51482651d871114e1481e03f84b6a4030bc434051ff844e01fc15d51fb8eae0cba8fccc010e1e305a8fbccab0e1e3212743c30122b9104620884031d0d47d60268090a3e7447c11e47ab86a21eac6c251ed820247ae8ef91678e2e459a8f2c82f10621d5c3a291e5065d2abe1c28aaea3cb1a3c28b51e38c8a19f28f0c6c11701323e64790eb8e2a43aa8efc9a70e22259a7cecb5d0e22305a7c9cf931f3a) (q (ReplayFast.packedGroup 6 0x3e2e7c5818b1f293e467cd8f2703163e42a07d411281d3f660c7818d1fb1504630586170c3a326a945c0472515503ea078ca70c0e3272a07c6010c2632c2a06c619194d502e01a8060a8130954128835f228d501e01284469afb35f443954058e161c4c4d2540381ca04a2a00cd6905414ffe26d8dfaa7fb0b848c453fb83060a429fcc03100c14f2e9e581eca7ef03d40a253f580364fd21cdc31107354fd601484469d4306ec75091baa7e7078c63b53f18dce1d328f9c04723e51fa606687e8a74305440a293a11e79400e8009002a7df083c1274c83990630bc2a58c9ca7db136420484689543100c95244fb89ae197200bd1cf002e13ec9a84a1da7da2a841c28a1ca7db0dfc1bd8a30a7d704046c253e988ba4c948a253e7899a13aa9f2d32d005a042c19f53e3876e0d0a9b7c38b06264dbc9ed53e18236148a664c11f19914f7e26d84a0a7bb1abc351853aa6d71ae49b5515da2ba198425453db87164d2a898d1310ab920de2ac8fe082fb07340be44ff906e13fc3d25005895a108279ccf3908d24014015835f04a54f660e4852b26a1085e8b482a1042e12a29ebc599037e3eba9eac0f11f551d76019875ca7a7144420f53d18b6e17722fdc2250bf54f3e2de898ca79b18dc25153cba40601829e4c5fd18e14f1e187864098cb31942f453c5861619029e1c311078a0d429e0c829107e31c4315821b050e0b4a4bbc3b912ed4efe14e8f729ccf399c2c653bd931a0a7493453bba3a601829dcc4351b814ede2fa8250a76b08f411d93b3877a0c4c9d8c38b067d0f7e0e183dea39715942d54ea58ad2472a042c1df010903061dc8ea48077030401d4081817e02029afc3b726bd4ebe60380149cc70c847314ccd80b633329d6c1bb26a14eae238803700c135960368d64a753011c8a053a78ffa1c8c6cd53a5905217529d1c3bd0e014e860a4814506320cfa9cfc66f0cf907c62d185ab03e243da263c07300f2131a9cec141269214ea9cdc14106dd4e5e9929334a71b4e3455a837b14894e569ca9397146d4e66099836ea72f0dec5535395870a0dfc50f4bc38d421a8c07d482d877601d403b80b3105a2f0a9c9caf917720ddc542539181a2024a9c7c5b9085e447a510cbcf14414e361bf8385144d4e2e8be8014a7132eb42d98bb2a70f0dac9c2c13707cd2b3627b851682b745ec0ad454f8a9e2b329c1c5bb0456176a8bcd17905514e0632f82a8a68f4d1c5dc537f8b76176a9bec02d02f2429a965c6db25953bbe77781d125794dee1c48387145d4de638590a8a6ef0e0c5285375870e28c29b9d0b714c54dc611b936f840e45129b6c387146d4dae1898cdc856f0a3415b5303a60615042a68b42a6d340b47ba82b120d90a96028823682230f6408882a4a6cf1bd41dd9306a6b31d5c43086e88447088c926516f885e140c29250658cbe177282ec6d722dd404e03a8077221d3d7e82e901305663d7a80dc07926b13d9e0ef83ae9ec73d8c8328f67056240927b1d01b055a0acc7b1501b9ea20abc80d49b7879a0f244db5365815a0c029b1c3c5144d4be697c848894ff1c0453f81b0a65f1044251516b8b6e395c32f8d370bb941c61468398a05716dc8b54f6ba0e23dac159902aa2d7176c99783d380aa447a088d16b02220abc1e947f5807a1fd2153c209054d4d86356820b18d14d7e18a833ea6bb075c4fc494f804e253a9adc40f0a154d66201802ca6af129c2dc84030b194d560949353801a1daa9a8c0e102514cae06a932aa17f189c1494dcba5fe0052565c40f09412ade2db90be8a9f2b2c2a78ab6991f1ad46e586b5266a323a9a7c1dd02b94b0e05792c2a69b0e0c53b534b84a245129a4c4df08c54cde99b8a18a68f2cfc1e28af8a68b16dc2ec82092661372e1898dca988b383c3414c23a52e31146114abba5aa469255bcab71572152c55d53218db24c943585315a62a4c82544c3c915114d0e0198060a5d3182c5f44e319c624ba29a0ca5f24ff0e0c5bf4a7da4fe29f299fc389070e28d299ec387071228ca99dc21f05014ce61b780f50d614cde65d828d167d4cd636d916ea667176c356833ca6630a842ec532f8b6e176494485daa65b0c5c18c802ca64b0c74992532b9c061a02994c1dd02c54c9e1c9931f82660572869c5870b4d38c698f8e30a17f434c2ee50aba18242ac38490bea64b0c7c0165323a0fa3bec1319052a297452c00a532196160f445594b999b6a0d0c18b802c94732e6451c531f84de096477150a9a1520e1c1c18bb8a63b3be483b8263209d4c6e36d8509063e1ac298cc56723494c5e98b8b6ea28b1b6c8a25271811a364a775c6af06d52a361e483cd15192b369388acc9c6340f47188eeaa62f0e0c52c5315879a0f2454d531383ba0da2696cd2d04fe09ec1348ee0a62303b407786b0a61f1bcc38046c98d7a1b228c7c1f5231d4c2e985903d04d63baa854d0a91509434e2db86b50bb2137488f840309420f0437990d2967b2bdc1e28b3c97330e0c1c38b98947329a41c48a3885130814144530d87062ed2985c26504fa3b8a984ca1b07a228a2512d2a314492f661e086f3260d28965ec8a2506fa290a983c5670e014a8e1c392a2a60b2d3c2a38b80893743c44a0849b21f54c0e5a0854716c14c0698087110e1a2772980ca170e36278297dc1f70b494be636b85f8a5ef1bac27552f58ace) (ReplayFast.packedGroup 6 0x9c413b825f1dc1293e1328ed6945f293c3888a2e9f1f03644964f379642110a47dc4bb27fd1e4647b8790919b16cc46648f58a02495a43cc11f11e921c6438887891eb0efc2b592a891e70e2c55f48d980f201dc2ec48c7918e15042a588fa918f23cc2a288f49177493c454c0b50cdd145627a85410a2921c643888d9118e22ec454828d116301e4039807700ea01fc7b08f37091a05ac4584d879b0e3e3aa23c43516522e22263c5690876131aa22c435252920ae03980771055510e00c8023047949f6246927d0ab551061738720a87f01cc010801900ea048c0aa81b08f2302d40128791112d50f6039807705ad50ee135827d04ee402aa1cc31b202550de03b807506360eca7a0c18d1e8150d605983e8a8673c442e58f1ca85b062c0f552fb80ee01d41dc83b095e701dc03a83b715e54ac68f486849fcf0ee41618fe7221d4a9e2db8029053a2634406927f89ba1282927c07700f22032883c441220d47de14e83b9018247b616c918f81aa0242872c48b26be0144a164a478a8a291a870c71316f9434e20d8dc89fcb0b0c8a64df9857a4ac42e94dbd88ee11f48698e989893081c9db4c1b8e162e0252ec38724fd07d635986b90d360dd45128a87189207d45eb83750d661ae451281fd0276035c0b041f58df61bf435986b90d324aa40fa8a2513b6137c60d4a558d661adc35c8a5d14a9299e5338ac483e3291c0a781f11cfd299e53386b30d6e4352613c2251865299e5338a4703ee1acc8f64a678d721acc8cd4a5d9fca29724d7ca67044226ba523c0fd148e059435986b9184e0e4a501c225043e280a613c0fd148e057409d8c270d6636f42a5871d16fd36f607e8a4702ba04ec61386fb0b5637e225cc4b91b7a17526fcc6b3249e313a617c68d0655309e07e8a4702ba1acc0b28bc7184e1adc8704c278d661adc35c8c2f18312f160628060948f07c46fc8a470df61acc35c85ab1d6a167c51c4a4783e21bec61385111bf239fc74f81511b3e16ac75a93ad0376473c3c387e9030e120435986b70d72291c08090e5132215345e24c2783e237e45e38c2714ae167c0f88eb4984f07c46fc8c271c1605446bd80e1275a1d9c3b789ad0dda463c6ee8d130072063c082518f88d61544641c59f1c2d309e0f88c2708d639fc0a88d9f275a1dbc3768c82984f1ae435a8047047a082411c86fd1bba0fe416b4a578d6a1adc35c8c27044a295a8b6c5af224f45b42e650d380aa30e2703c47508f63a62686d1ef1d012f165e2810112d9320e2a887150aa5265625e844a931f1ad4359898f1329317e0e3935098ab03249d54c53895607925e4c1f321a525c635986b70d722f24526810112e13126624869b0dfa1a644ed85851a1a0f9a624c6fb03e6077c2d24c398d6a1adc3de4c1ba31e02e40ec81ae97af1a4c34c81d3039e14ea5e3c6fb0b552b1635991a494ef1a4c34c81390a76074c0ae498f8d6a1adc4bf854b131d297e3888c629227138433e48ff8df6245a475d4210cf907c647589130d6a1acc35c88fd14be23fc62a81010c26261c62f8c6303e21c3c62741f18df6449c0f848fd8df61ad42a5861d0c2e312462988fd122f1a1456285aa92271acc35b8c1b183d23ae4898bc70c02185c30c861311d603f435986b918721a1422c891714ee04044cc8bd708aa1bec37e8e0698731ad43598459281d2f5e3498699027207bc5eb853a91d703f435986b9149a23ac5f38bed020225c461c867d0cc6463a61cc6fb0dfa1acc35c81b51bba05940ae8c2f82760e4a489cbc70df61ad435986b9122615342a48a6f190a0404920899492272f1c35a86b30d72244c5378101132a1acc35a86fb248247da5ebc6fb0dfa4a9c0d781d921ed244e5e380fd0df61ad437e86b70d72152c3058c2f0a6a244c5eb896f03ee06d46ee815c9227182c35a86b30d6e1164641940f1226449c2c390f6985f1bec35a86b30d6e30bc22c85a3190530be37d86b50d6e1ae45eb92fb12dd2f1e35a86b30d6e30bc619860b0c422f1a617c6b30d6e180430b8619187211645e44bc78d6a1adc5e38459185d306e35a86b70c2e306a893c6fb224d50c636c8372a85f16f42ee542d853a0a7c11d52998d9a4a627c0d267267512d61d58f81096950ae35b83c110d150a61128379061a368a3f0c01d0fc1509e0258096a84b0c5c19e54238462395a939c56924e54e5e9cb802ca843138c6a14f6789c6136c4764ba783b23d9a582c24906220d424ecc9d9174e0a34582541f8d6a069271cd41f1c723b72a0fd41f04c60974813541fa01e09bc820541d80ae031c16e8760a83700ac011801d077630aa482c2071209506637f82d6a723010c9c854179b96100c00a54158a02276a39bc4f70b62106c2e6848d0e6d504e6bc85632823014c28f4803a23213d4401439987a20c441cc441d89f21072832c5bd20c94f0e2b58524a0ef197c47641af8dfa1bec0d74f35831e062479a501f8d720cfc37c86b09dd71a847754fd5975a2c141e88aac93df0ac425889ee9f371b3412493c29f333e6c7ea8f9920ee09648274fd59faa09c412f903c9fab407c132900c9f373e6c13d827504d2402a7cdcf9904b609b48204f99a04e403c130902c9f2b15a42934f459e8a36940c78d0a9e8b06340c48d0e9e773cec0c681891e893cee79d818f1fa93e2e7c58f129f1f3c8c7c7818b1f31))) (q (ReplayFast.packedGroup 6 0x35248e993429b7f12b46df86271c0f1fbc58784949b3f0b3470b4d1b859a032470b417382e6031405e8dd124da343a0b9cce902e51edea288e1082e71edc35a86b7055605cc70b8e9924da0afc02a8d2b10da265672383da82e71edc09886b70d720aac0b989951a36379c6928797030e063c7648d5c9a370afc43686fb0d6a1adc1558055089612ac2628d1b07b6343a68dc6b50d72015411e820703fe1adc15f886d089612ac09882ab0ce2367c76483db1a36345c68182e50066018439c8741241e1bac14982430c4a43ec6984d9f8556061c3cb8d359a2e09ac69a4d398996076462949958d6e1ae46e88e111a261e5c0c3818f1a921f96029812282e71edc35a86b7059a38440278173080626520b9c7b7059a384402782c31c0a01bc6e8805702621bec35b86b90ce2384c2668d9f00c2000c0198d49024606740c38da90fca06e470685ab1a721de43ac817305d215647118ed51c3934e62668d389b3f13343a08d398dd63adc70d47b7855619c420980371b3e1edc1668e1708e201848e987410fe234e46df8e129a730b3403087390156385c1618e0502621adc35c86710dd6090c70e8c0d0956393c04584f109d6048c7d5859509a235246d48e2303d23b541cb8e0c8f6f0aac6cf803708261bec33884c90f6e34ac6898471057e21b403087410dd6090c6988d3909c636fc2508d269b7f12b49f34d398d2e34e42ee84d1254a13ac2568d268f6f04c41558ce9006e36fc3db8e169b7f00dc35b86b900c21e5c39d8187031e47bc76488931ac5367e01b8dd11bda49b42388d0f0f6f1edc4494bc18e122f02629c6b50dfa1ae417f91631a2a2966039944305b11ede9dd874682631ad435986b90ce23cf40988a5901d203ac8a8839302aa0d143db8e1b1af636a46e8863f0ede4424375873f1c2e031435a86b708f6167ca268c5309e11ede52c915102aa04c471c86b70d6a367c0f2801b0052112437d8a590d721acc8a881550b5611ac2558393068a03a409880df0ce21edca058a570e721d046a586eb025635dc6ca859f09e1367e09886b90d6645441c9834514b2055407580e91c721edc6cf8dbf1b2218fc884873f1c0e502a71cc0c9018a37b26cfc6b90d6645441c9834514b20554074813101be1bec3db847528161ce46a585ab14ae04ac13b8d9e8f6f1ae4359915107260d1452c80eb01d204c46e38e391b321edca05515194b203a435c80270d261a6c3599151144a3b041b7515194b203a409882ff0d721ad479e8e0b006a45440109163235a4c9e02e8162a35b132c338810903fa39e42ca8c271ce9454605b8a5901d21ae435a8f3d1c1604c402e8021004e45446a38162a2a31a4c34d836d049e3f4e12e8e2a9d834edc33e4a5994b204c402e86b90d6a3cf406f8e1b006a29dc1a2813302c2366464291bb22121cfc71c806101923aba71cc1310052006c35a86b708d6112474d84711d5d32160e3825d1d1a0d6471b4a778d661ae41c98a251cf12966098805d00421a4c34c8a5914ee04d48a8916294b304c417f80210df60aac52c85ab0b46137c6a14c27819211ec2778a1100c1296602e86b30d6e150c2358a590d721ad479e869b0d661a6461380fb0266053c5128c4f9c162f5c6ab4c279fae061c0cd87971a06344c5ebca5714cd296635c86b51e7a1acc5eb8a571c2e37442cf8a39264e382a52bc6b30d6e1ae46138a570a7a151452c4a57984e1acc35c945514ad309e35a86b3184e295c2a082251909309e35a86b30d6e14f42a28c2697af1ad45338a551a92358c6a2859f235904c617f945b0d721ad479e80210d6619f45eb8663017204c47608c191c720e4c512945d1c1530662fa867c91fb1acc35b8c1911fa313a762c6b30d723abc73c8fd314713b06a2c85f51c731a4c34d869928620dbc0eb815701f52f5e17f945b0cfa008401386930d3609445eb945902660dcc1b78d9f104a055c7628d6f1d8214ac5334bd7804e094417f867d0d721ad479e80df00520084349869b0dfa1a64a278e171c02138423480b911fe386c09c8bd70a76077c6bd8dd1174e39f470680cd0b3e0d3c7508e3915c5513e17f945b004e094433e802900421a4c34d86b30d721a642708469017204e429d81df289e39f40ab8a2528bb097c715545b8d721ad479e8cd3004e33ec33e825f276e335aa2bc6b30d720e4c5128ce0a8ab1504534544f80421a6c34c90f703ba076407d47998f3213aa6f4c4af031e37a2921c6b50dfa1adc16c886d248536f66ba89e905b133a6a2d9457289e33a423586fb0d6a1bf435b867d19de3a646de844328a25152a2dcce91d69516635986b90726289473f486d8056007c436545799d211ac17f806700923a64a27cce91d6a11cc7574ce999d211bc2368ec099d311aca278ddd28a23a7c23e8ce8a8a3013c61c544f8cfa11ac37d86b50dfa1adca288443289e515626282d928a718dc60354519d3e11e474d544f8df61ad435b844300aa13142018448a89b0324a0593ab1c213b6e76d902d209e097477c4edba89a09ac12f8edaa89b403413b8ee29dcf3b9c807827f1dad3b9e13982751dcd512e1d981d707594c760f985a89a5b34b4985931ca89307648c1543b86a624c2954c25f04d63b7a71cc3c9079a2a42527ce39255250ec5278e39255250ec76c4a89879a2a2258fcb1f15a60f145c052a99c72) (q (ReplayFast.packedGroup 6 0x34f40c78a6712fa15044c848fd8b3e03340f186fb0b561a6417f82ab0cfa13843c88c53104a075c4ed88fc927f34bc6cc89031acd23fe6958d631206365247ec1e311fa03844818f450f4234c247ecd6f1ad60f6e29588fc8397078c05586fb0d261a6c35986b905fe0aac1b78a2528ae34846c489031aae01140338e790b56120473a84c91cde167c2598ac282e7078c349869b0d661ae4166817306de2894a2c825f1c1505ce34d8697059a0b0c10c86930d661ae41c983730cfa0bfc05582cd02e604c42708c5303ae06bc12f8cfa835f01cc37d80431bba055c240802d035e102426088ac82e701cc6698d7b02ae386c6a4867d14ce14ac4128e1c81570f6c06281cb0d721acc1c988ff06b60d641a28173015604c4674940b0e72352c12e86b70d7235fc0b4863f1a9a36b40ce897087b7072c35c86b3072623fc1ac83db015609746ea48ff87b61ae435981cb07260d140b982c30156017409886b712de23fc0ae8971030e06744ca8db11b0639446ec893f0b3e39324cac17300ba1ae435981cb07b602ac1c9896f11fe057435b813112e206741a282ab04062954062899494ab378c6bb84a71b4926560b9805d0d721acc0e583db01560e4c4b788ff02ba1adc0988971033a061c1a289951b1a36ec746893f0b3e3a224cac0ab040605cc02e86b90d66072c1ed815d0d6e04c44b8819d07260d1415589951b32371c253c4a70c7d2656055820302e6017435c83db02ba1adc0988971033a00d415589951ae61e943ce91d319d201824cac1bd02e6017435c86b303960f6c0ae86b7026225c40ce818707260d1405586fb132a3ebc3c391cf025a16ac52b4995837a02ac10186b90d66072c1c98345055616542cf8a57025a1d9c8f387a51b8523fe0a5835d11fd25be1ed86b90d66072c1c980ab00ba1bec07e815d06ba25bc2d58bd692df097471b43db82e601cc37d82ff07b607cc8a780b890db01bca2043db83961ae4359814f02aa0e4c1a28173058602ac17f82ab07b6359c6a88d3d14ae080c43681870336350467183971ab20d6447fc25d1a9921b675d8fd7036e07446a0812d1ab2129e3b391e70f490f6e0e586b90d66053c1c9834502e60b0c05582ff05562f5c7288d990406038464291bb0ece479c1ed8ebb1fae07446e387a51d190f6e1618e510d360aac0cd83b31b8e1e948bd8e8c8347068c4b841cb839602ac13b8e7e839709cc055417d8d66295c52e8a5482e702ac01a813119d205cc06480610e72352c0be81cb07b6340c37d8d2f14ce295c2d581f70d721acc1c98345029e05c4683863f1a150f6e35c86b307260d1437d814b02aa34bc68385ab10da343a0e5c2731a4105f60b980c919d202ac01a80610e7647bc37e821b05b2017409882ab07b61e5c44984ab095e072c139817c839733a41558797030e05cc06480ab006a018439d91ef11260f6c39c8d4b0dfa086c16c805702621bec35986b70d720e4c1a281cb094e048c0a5815500a616ac6f38e9b1b2221b652b87b7837604b2253cce9055605cc06483db095e12ac055803500c21cec8f788930dfa086c16c8d5d1abe100c25386370cf9072e0c384ab00d6063c0c687b71bd23d146f38fab1aa6100c6fa8de3094e133c0e586370ed60bbc6fe47b780ee05c46e38a6711fe295a0bec1870d6a1adc7378e710806129c225829d00a6355c0c6816502fa36da0b9cce90dfa02ac10d82d902621adc35c82ff055605cc43689950246007c0298d2b017a0f6c3cb93f90e721edc6a98ded0316370a3dbc4ab017a01ac02b8e891bda1edc0de818b094e370c31b8fab1d723ac417784d70ed521b60aa814712de21b44cac1870f2e34aa436c6b70d72048c029886c92df1a4c34d86b30d720db451293ef1fa521b637d81d11a2a07f469585a3017a0f6c26d87b682e7358c6748131055605ca1e7cd4706d905ce6958797030e063c0c68ded1b8605c60e6817e815733a41e780c9015605c415f886d0d6a1ae4a2181730ce225bc4ca8d271a4a4eac3a086eb09d6132c2678d431a61349e4b780ab02e21ad435c8055047a081c69a49958d6a1adc25589951a37015422549958956017469284ad1a4e265426e84830946419470749958d2e17748ec496f879e02ac0b882bf10da1ae402e81310d6e0aac4ca8d1b09661e5c0c38ec91aba3a7c241896e9a3703241ed499581921ad435b805513290f3e0558171057e21b435a86b705560f3c921805508d6112c2558d2b1a2702f41ed43cf99d202ac69582ab017a0f6c0558d2b095602ac0b882bf10da0f3c25387b79d4612c474c43cf857e41944f48e3304d63ad20b8ce170156344c01886fd05b201dc0b986710cfa386ca108e1d099e165c61340ab859a367c055846b08e21eda055cd9f1a360b341618e0500de05cc17f8dbf030e066c0d18da91a9200cc071807300ae19f4270942100c2254414a8d471c3a1ce40db8d7b1c1a133c6a580ab0ed605c41e791ba9b7f367c68d82cd05863814037807302e6015c09886b70d7219c44b88d49006638e400e808b009e38446df84e128424edc4a88e1d1c0201840db84cf05ca46fa6dfce050d2e177471191d909a2384c1ff8dbe9c730bfc0488d9f1a360b340398173026219c471c867d099e508470e49718096048a4b7c6b50d6e1ae44b8861712dd38e635b86b90956023427581230fe2) (ReplayFast.packedGroup 6 0x34da4cac9951e4e3b345ebc207137309dc7884995840e3c9c4dc830113292cce2fa8ac389c211a254ac0d91d820c22549c3bd22850a5606d8294952313341ff84948fcf138433443fb8ce63c9a13ac159029a1f9c1fd8f270f22035c78c82751e22011c4f489ed02ea17dc1b6845326491f9e7898f2702b209a478c43fb9e4e056478c83fb04f63c5a1fdc0d703a21e4405c84e107f51f560e38059069e003c8ed9205242e0044125400f801a003c3f346778cee1f522f7cd051a06009c07b85ef0d624cd436b82568bdf009c2f7825094ef133c6a74a5783be164a52ac7f10fda473c9aa4a4781b202e2521c1bd05c21daa515cf1313b709ac79349cb880e337a4dfc3bb11c926e6107820705aa036401183f700fa244c05c49b789a23ca203ec20f040e0b541fb807d0cf9265678882711e2d263e06c8f1704e23c9a4b7c0b100cd24fe3768554920b033c33d84ee920748c403348ff87fe3c74436c481125902ae2688f2080fb17d4270807d08d24fb4055407d80fa077c0e8816d0b524692055c40d015520ae7f9859f20451d2e280853a8d333f5459983c515d91a4e5728ba5078a2cba2a7c54f15560f44581454f879a0f2454944ff9faa0f341e48a94894f129c4dc89bf07a22782253c9b7137a0f144e5419fa62a4d1a098c19f0e0101f609885f527da0954270816d00fa07c48e08aca879f0ee4a25414382860ac41568f2e82873cac1578fc280fb02cc09884090bea4fb412a8143276e00740ff807d0a5e5024342808122fd0ece5b789670202290a194c5390d6107fe9928ad683eb04e40b041f1828606be36d853a82fb13e493e417396c62d4420e8b6082d305a47d984b11e4105a625984ad1e3d04c62fa84e1276e084c055c5d90cdd0206055808102d2333c0988155029e330c6798cc714ce14ac0d78cf6826302ac0b494570102333c349869b19c204c41b781cf18a6137c6778cf30df61acc35c85a319ee165c51c4131810202ac0b48ccf28ae04c417f81ff19e63384a2b86fb0d2e1a6c37e86b70d7236f46ba89e900e6068c66d8cd302c2330c0fa817d0652073c14a83670b4607dc67283ad09c6136c0bf8cff0bba33ac6658627072e28aa0b4c17314ee1ae43598173144a0e4c0408ddf029a36240b48d5714ce14ac73d81af83a6129a0b9c16901021a4c34d817302b205446a28df11aee23fc533852b06e637d40ef84a682e705a4349869b0cfa138462980b3026e0f3c0af416981021bec349869b0d661ae434c82ff02ae01140a9814900ce16ac6ef8df1144a0dbc1b681731ba205f429d845503be314a040c0ab02621acc35b86b905fe19c40b4834507262894a2b8081008a052403381231b1211ac0c38a77037639d4066859f0fd21e2c37584ef09e213342558c0d1ce1020635c86b302d20d1451283931aae0aac0d78d2101021d24327818f0156515c0f186fb0d6a1bf473a83b31b1229dc2d581f1189e1fa429481b727410ece04087490c9e063c0dd87e914ed06be35c86b302d20d1451283931aae078c37d82cd1c1616ac5eb8a7682e7011c0e5416983c61bec2d58169035e05cc1d9814909fe1acc35c854f00c6072c6278a2502761d2a2a7c6b30d6e4ad42a744ff83c61bec2d58a771d8a04dc253c4df18a50ece0f186fb0b5605a40d7817302621a4c34d86b30d6e1ae417f815f008a048c0e5882b094e0b0c0ce83b309fe0db45128a771cea39146db8e6b0b3e0e5c54844ff8d32306412a84ff0cf91d2e35986b9147205f464144ff904a276c0da44a783961bec349869b0dfa36f416c81b1041e4fbc33e836d07524e020d7c1e30e96058a0b4c17303c602ac09886b50dfa1acc35c839306ba0d640b48cc702ba33944828cd3035e36f40ffc24d1d8106be35b86b905560b0c4b88cdb033a080c2538cca82d3055c0b986b90d660e4c1ae81691a7a06ec1ac8d591ace078c09886930d320bfc6b188fd0a5214ec09684df0ece473c62991e7234e1e1c0ec87e91a82062c0728d030586010c0d78d5103fe13fa0b4c1570d721acc0b9839306b20d74155867111fe366449f8e8d037603840b482c3059a37743b3876f1ca2386c23591e70dd6080c3d28dc71d5e0334121886d1a723af247fca670a5223f633e81b589c206d20e5c6b50d72081c11e41b5a76e17d4015846882e7078c05586930d361acc35c82ab02e6335c71b81b50726055c0a883731a9a35fc53389030a56345c71d80850cf906d60558cd71c6e1a4c34d86b30d7238ac512836f02922f1c6a681cb147105ce0b981b50e9702aca2b813718a6132c09d81e30d661adc35c82ab0ce233cc5e3854308d633bc066859f147213bc67087ef029647bc661808117ae32fc1668cd2836b05cc0f186b30d7205240a88bc7036a359c6ab8a390b3e358a0dac1e302e605245e3815101561acc35c81b514721acc35c83db8e1e42a20e5c6b30d6e1ae45338a470a7a4c5a0dace7903c61bec37e82f105562f5c705926d057e06d46908e45017e063c04080390e96263c3a392171bc218047a1890c82e705cc0f180ab0df61a4c34d86fd0d661adc35c82ff0556072c1c9837311fa331c65f8903198650fc67985ab19de167c67986990cfa33ec41289db07b633da47ec69b0d261ae4359817303960e4c1b98157055624fc0f186fb0dfa06d435986b70b5623fc2cf88fd1a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c7928f21099a3c7c29a85f327d902a6054829787c23c82054cf29052e04d40788f0d00da001c0e180a51e26016c17692610d2a45941a38f250152178c79340a98e120f0c0528f1301e603c4003802709f618941728f151bc20d1405443478052214a176c0f301e2135c26a8f251e3e43749f642979e520294789805b01e217841b886d70db202a405586250bc23ca478681c300da001c93086950cba1c247928f6700fa164a054c0f11e1a070c1e180a51e26016c07980070052009c1728f15040a0e5c05482ed068e1e9414b8f190556189c0a88f1f1d9a098c78b92e325f90dc679480f11e1a070c1e180a51e26016c07a80f3000e00a400d80271a0a340c35885bd0b6a0b9478a83b5040a0e5c17687a5052e0aac3138f1f04763c4487d82211e4a1c2459742ed80da001c8f3928709aa301c78f42e58552387c15140a983860f0c02d806d050e0e5c6f083b5152e1e3c90b92af23b619541ef40a582660d2204fc5f10bee1ac2003c2e5000e341468182ed1e3e029479482ef013e3c6a052c029004e33e42fa8633063e0dc204fc007004e093c79082ed1e3e136417282e91e2a18e400380a9014a027c06f80291a0a340c1a2831f06ce4cd47858461237611ac606876f07f612ac97b42ed85ca001c013848505da0c7c29b8f1b06ce15f447682508afb00a42fa8ac30a1217bc07d4537863e0b9400380291a0a340c17782e71e523c542fa863506e34cd456142ed8692001a172c007004e093c00382e51e520ba478a906b05de3c6c1d48f0d0052008400d92ab072a037c03e834506ce3c2c07d8ebf180e3c9478f8def06e21dd2172c007004e4eda16fce1f1c520ed2003c021004e01f478982ed05be0b947948f171e2a321400382a322c619aa003cf1305ca3c541758f1b197e0ea4014802100364aac64282ed1e52009c6828d030c6a001c7928a570a1245c429b80fa800f3c4c1728f1505da3ca431b8f1f0c4a0bac78d8cbf07523c341ca82df1e2e01f40108c85148e3b346a38f0f1e4202a405280df005216742ac8def0eea1de48e9802f0dde12642be80070a524a3c2358bc4997f3c4c03e82eb07ce3c6a642cf1305da13847944c4f89ba18cc97e4a959d9a11ec2cb8f2707c22a54a058f1104d627a47894a9589b2133c1f087410dd613bc3388673152931267668bd784fa3c9a5dfc14f04f23c6253bc4d11e3e05a432d862707fe381a4dcc1bf14ed00360e3805907c22efc5eb873923a6352c09691bb0a5200344dc81b51e512f5e1f080a3814601825dfc1c700b20f840008003006a46ec78891cf13d217d479489b989a20bbc8ed489987e64ff209cc46b0b3e0f84793867b02711f561328f128cb70f8478f8169099a13a224ac4e1084301f43c88a4684bf0ba485f41b79e4e06dc2048f1f08023c741fe8f21098605a42668f2108de0f8413a8f0f1e46167c27487f10fb6108478883f91e2e19ec3428bbe836f137c13a8f0f2692118429485351e463c2c0db8f130bea3ca4793879104be3c84268849484bf01f4171825e892b06ec02c83e10b3e19cc23c8a5509dd097e5238f16836f3c9c12f82651e220fe478b407d98923b3403e846b1e4202bc791892d08da3c72051c47b1e4501f6791807d1e263c8405184cf1e4a077c78d81dd1e160d3c0e98f0f03b233b42668f1f07c2167c44c8ea10ede1f5437586710273314c27840a39e4206dc24a8f0f01463c6c0ed81d703be3c2c6768f250b3a3c8c29581290ede1bac37682430e261552051cf2107c204e405184951e1e01f4789805b036e0bac3b0864f0cb63c2c0ee8f250b3a29dc33881ed0fab02bc1f983091e2d196e03e8f1300b63c841f080a3036e0bac8ed9217069e092c008872081473c841f0807d1e2601b40518f0d03aa075c0ec8f0b1e363c9432d87d4892b3c841f0807d1e2606dc0e781cd03a226e478543e1819203341f041398bc23c8403e8f13016e312476682751e1e04e42408f271e3a3c8c2f1859f1e522f5c790807d1e26016c0db8495189e1dac3f68c8389d2314e2558c0c989f102403e8f1305ca3aa478a44959e4201f4789805b036e3c7c0b483ff09d21fc43f787ed0fb62c3c3b59005092a0b9416f8f110c4a3c5478b8bbb84120afc151413984ea3c3c790807d1e2602dc2318467164a10042948f1f098601c468481391e16333478d81d703be3c3479285591775312603e8a2a97af01bc0388f151e3e18dc33749b99e363c3467682eb069e26e254ac66d1e5126562de86370bf10f8678782751d99021e2678f2080fb0f8403e808687c3093c057899480fb01f4057824d1e4e2a5478b827b04e23c64788804702ea4ed41c585b5090247ca03ec0af13d209447888f2704e23c5c03e8300810f3c9c76680af1a0a340c5eb827704fe09f47928f111e323c5c4f689e906ba0d641ab834506be3c2c78d83e11e1e07348958f0d19da0c2415f863f20ca3c543b3876d072e469c0438def1bd63c7c9468f2897af07740e98f0b07c23c3a4dcc06d0e410f8676683e11e5209dc6248f108cb714ac79143e19d9a031432d8f0d03b23c9426b83e1036e02cc02b8d051a0609dc13f8f111e32081c4f689e9068a0d7c1ab85f10d6203e44e58f1d259a35c49a987388cb73b345eb83e11d9a02ac072806d036e196a1f0cecd05d20bbc1718f151e363c5c4dc89ed07c2) (ReplayFast.packedGroup 6 0x1ae49968dcb0d6119ae5468aa48cb7288433546058bb20b6426e8dfe84d33b6c1348ee680b7016c302865b0c2a182464d465b8c0a196c653466b979e29a232ecedb1dce099c12d8edc8cb7172430292e68cab08941f083308c73009c00d823a8c6b301c4ca90648c670a741dc82d88c4f4864140460f9fea40cc2cc90308c07180c82d903904ba3c22301d2a91dd209dc80845ef981a41da2c0c65f279d15f662587928a6f0ef4996834289f7106c2e64499887a3a5224ac65f0cf91086189838b022e0d021fdc31307162a1a1f0cd8b0ba10dc609d8365049a0f7c22e837087bf0c4c1c58a8710aa122c1f383b58dfe2f221b8c38b06e20e5e028804702c10dc6016810b27690d96189838b22890d7e1ab824d24f2505c99a89ca86bb422c83683971fd50d661128da2869f1b7c8e143498916278a1a3c3bd15b10cce0fd85a8865301e426d8d3e85db0bb415782b1204212cc81142ed85da0acc83084b320c50bb680b84b3203102a60548f691ea60ab47b242e58ae6318214bcc67188631fa144c50124e509d621784410a3a2e620c2c2b5030a0caa125c6b92745091e2188f94848b10d45948522845f0efc4d042058ebe04120fcc69f0d460a7409c9191221d070e1468398836f15048ee416983be164209cc29d0bb1049e11781210685040e1dd86f50d6e21a2078cfb703163cc2054c0a920ce0ac481340a985660abc80e4087819a212a03ecc070985016e3018be50c1e2fb201ac6670cda13742ec4005800a3c5c02d8c48800b0014043805b01b60572017c31527c5003e10389ca801b16742c04005801a04ec006805b1d9a001478980350dae00ba002c0870206036c787800d0a6a3c940df8f21099e3c8c2cf805b1d9a11ec30d80050176015c00780a908b22ae4474807c81532b7c469807d848a1daa007c0870206036c7878f21001a3c8c29a8f25000a02ec02d8ecd00ae178454a8f1f048e003a017c00d1a0a340c2988df6800b3c8c006808700b63b3403e8f13006a1b5c39c8f21017602b40028d051a0611ec01793ab1e223c744f6820706ca272a03ec05b01510036790800500fa0514043805b1d9a03c478b80db02ca003451541039e2e03c602d8ecd010e0bc45df80dc810f021c79340a5a7de27b416c40878f22016c766800500fa341468180a504d609dc13f80871e263c4478c80b913da081c1af927906ae272c78e84771e3a3c6c79484df09b2115c79284c302d22f02055d14704a1021e02d8ecd04d609dc0558f1280b73c9c0438f29092a3c5c02d80f11e4e021c79484951e2e27a43ea40f19e4e021c79484951e2e17d43ea40a589c21e4403e80b8810f3c9c04385e10bc63c4c05280ab93d23c42052c98f1e4e021c2f08f210bc63c4c6ba8f150f2209d4787807d19aa11ac2408f1d1e46167c53b84d90171021e79380a5016213647908f1f010e3c5c055845707f224b478e84c31a12144ca19846f177902ae0528f271e4219cc13a8f0f09be3c942ce91e30b52322a043c0a505e202c4793826504e23c4c788808708ae05d2052cf270f2200146828d0308423c5c132827104f63c4c7888f19008e081c0168401081610348f98333013e1ac412986db1e71028e26e8a46810f3c5c128820700b709c4788403584aa27a47888f21001a09cc78c400d868a0d741ac8f0b001a3c6a017c035178a3c3c13780db1e2d003e0df8d60800b00bc7858005001e3c4c1a78f1b068a01f41f4400f800a0d141a4400780ca02e2002c00509be3c940178f0b0996072479083e101be001c26c8f1f00e21c82002cf210052016c23185e108c2001c1f0800f1e4a3c8c0db8ecd17ae03c423d8f170eda442404391650e7e3c4c03080050495003e1f0802900b6118c2f084610a1214a40178f0b000e037c6828d030392133c902806d001e3c3478980f7013d016e02d8ecd014a3c4c0438bd71e2d021e013808701450296054805b80b61dbc375846b04ea12047878f211e3a3c8c2cf865b02723c5c0518495136d016e0178f0b0156029c0dd80a31e1e3c5c13a8ecd014a016a078c02f1e16037c294812a815700bc78580df2375028e0178f0b000e037c010807d0172291c05d80db1e423b3478781bb23761c8488480010e7e028a052c02100fa02e40178f0b004e341468181c9037607047928f0f1e1a07e407b809f04a1021e05593b71e51016e1318f12805f008401780a51e26070c793402f814a3c4c14b82891e2a081426580b1010e3c6c02d80f11e1a01b400380df09be13642708f251e3e3ca40e285590c4e1d64093802f072a1e6c47f8ecd04ce040c78c428981e23c3414481c505c90a2626c80f11e1a01b400384cb014a3c4c02d8761237a138406f80271e3e0a2415483951bde0b92144cf1f099601b4003805b0eb200bc3128a0105121564172c4df1e490a2626580290036126424b83ff09563c7422384810153276c76640878152138405480f501e6341468185f3010d070e03e826504d63c5c5238ecc810f00a405481c301520a5c0788f0d014a3c4c01480f301ea0bb404391bd0786037c0138d051a063c941448f1f1bde0e5c78a82e50c6a1ac429c8ac285133c3497e805b0c4a18dc1448f1485db341468181c31e4a134c78f8ac3189e0ca20e1c5351585021e054829701e23c340e180a51e26016c03680f501e6001c6828d030ec2)) (q (ReplayFast.packedGroup 6 0x35e4663815e92df12040f089030092072c4b78d9188020d7c2fb85f5187211842808d21021a36448a387910059364614594169a430d7c7298e57088d0d7e72b844883c301242408067080212043088049187202b4058932508c611841b6824d0be246741b041cb808e081c0e581e100ce093c05680b113d21b642f88d2108024c94016846102660d7c1b0919d03fd348636c80ad008e35cc690831302920cec6c88be5233a219a690d11f27692476690815e8eff36c4386877f123936c63bf89229b5b02cc57983e69b53285c17b8bb69b4b0ee41d64da396fe2ee42bc8b8c942b0bdc17d8a1495a71b045694d9f80de01ac0388f609b330f445844361a5964e5a0f0c481040e011c1b0814902a227a46b981e10626093a6cac9b3223d0d8610382510902081c6b983611b22093a1b0c207090235cc023927913da0d840f0833b08a61e449f24d918db236226c6cce10a453626189838b06d9360e5c0870d16f935fe27c8b629af716a46494d77830e3eaa6b9c047047a16d48f9440f881e4daa0f0cdc103c135c61c1896695034c345404d6fa6ee2d726b5c71118c1359e2c985a883c3081c0f0823d077a0cfa077c0ef0216336411e4d6381b60c1a6b0c5ab03a6168a6adc51b21e5356676487e50b19190e11291fb0c85355e09c84dd131903760fd80dc9aa7171414d85dc9a9f353c7df81b91f79353e0e081bb1fb5353626e93cc92eb01dc87a49598a56323a307c9250c1e22ae455897512b117462d782250ba115ce2ba857317a11f3635b87cc9a8b4d248774d41a1563e1c8038a07132601fc6014d3f84424b5a627c9a70e1a268a33bc4d10ced29ce5398c4a9893313c6244d3d8aca1a1426280d51a7133f667e93831b5d34e62628e9709812cbe27c816b165d34d672b8d3185961a1248bc6ff122d34be26e8dfa8ba318042e84a8ba4e61aac5454b498706392a168c16d05a12c8e0b58b48876b2d244358bca85a30ed48d242c985920b442c68b230bb1349e2808d269a574d6492e4d278a3e505420093489a4b14045608ce10802147a588ca891621348606b81749a333f647a481891e7d345e00c94069a2b1c4438b8af89a1f16bc2f44cfd99fa447a685c029003e048a684c28720c9341e30b8621168934160a385aa9a07458c3424cff974a1c345d04cfd936608cc2cd4cfba7064b021cdc16b09ee0e6a674cce90f0d0e6e898839a927f24fc3b748839106237a1dac3b50dfe168c2d5858503f633de3c880b899e72ad43858ab2915725d44554ce9a39e323a4bac97519d225a2677d1170fc933ae385931499d30f444a34ce58a022e2265ec16d234928b69b18a2c97d74c5465e4b49878a0e6a4bac3c9078a25324b9c6ad015525ae18783588a9325cc4ba854912d528765b4865116d50bae1ba8d8105d51a4e5a48a8917d50bae50e8a5116ba0ddc56342e785d60b9c81d454f8a9e1a4a569c6c30d7a2b4a671c6c90d9e2be2670c10d023200b2653c1b9194d23a601b88e891eb1adc47a4bcb86fa3e6a548c06f2839098e1318bca8ec312b454846978d2e1d823f3c5f50fcd240e06c8902824f0ef409340a380f2028a088d1a10221337e05e93f8905b00944164171833205c266dc5012825335e2b1852699ab0eec9be4cd3863e4ce25eac20f1cc52f2e1788d5a905b006441645c1863a17022bbcbcb17aa15dc5e94ccf9cca4d42666c90b0951332e11c823d04125062663c40102c2120406b910b03fb02dc0fe4cc381a62512531d3952192298a65fd13b02fd32ee0698e92996f01448a04ca7817e50b2647c1c1280506860ec80eb034205fa31bc63722211d8634f86ad0d4a1d82642c11b158131fe7bc87c098cf09242f44b058d9a2c125fdc25113d24dfa574c18105791f3e3e78482955f046421b852294fb109c28f4a7b8b5e4a6253ac6b717f5169e2b285a6947f104c6e04a238886112402790f0870b41bc7bb82af20f10dfe53e8387071228fa1bdc37b14822a041bf8a2286f70dec558838515e90dee1bb837b176929ce6278a750c9219345578a7294eb29ec53a865106f62ba253dcaaf14f5313e6278cb10ca232da627c6490c9a32b2625d38d2725312665a8cbd0c8e32ea5f2c38b27ca045c8a14bd796e204044b44a6d843e08845364bcf8866447a475c8eb0d090ace2b4851e82870acc0a18f2c9793253c7644bc18b6a495a10cc29f04312efe9408330815702ac1b74bbd867a129635184a4965f12346eb8628965305ac1cd4b1b8b5e13ea58cc5011582147c0298401088d27061898c8e872f04ec4e08397264a4dc2141c79305052b7e188884e95b3450c42a811703c12ae601e841f27e2020a54bc22710521ebc61785ce952b0e3c6c04a87835a176232ec16d072509a6134865c94ef06ec0f54a698d5a0c7c18e92c08c8716bc3658642945710cc2cd4a218bfa2c6a4edc1af02823462159c07b02863f041598fc8936f01ec1578f5e9343219c230498f804e00ac95b89c308910256069809491ff040473048ed878a0f445a748e988ea21a69eb92031789212e3f491610fa51d76071875c8fab134c67e42b1856200ec1578fdc85633f7c1588fe28f4b106c91d479b81de46523c7c5850b511de64d982310b191dd6075817e82e303ac0b8476d809602423b0c86708c91d66112861724a91c8611882758dfe09d458c83428d2b) (q (ReplayFast.packedGroup 6 0x13146e549418dbe018c55d91b11a0e37042008e570b6a204433e86851a7a197c33191e91281370e35a86f30b6e4c6a6dfd2e3273d33363c887cf016233326dec7911b7736bc6ca4db78cc237ea565c6db0d6a1e4437985b7107a4c6c67d86b1087240ac9448acb09ba17725ffc60b17fd359621a8d648017002c7394db1826e0da26cfc3ed0d0926164c2897c9b231b6c9ce4811a23e20442ed4d87a3ea0b5a6bdc6db0a0204826b2d38f0f22447c35585bb1b19357e3c8859b1abb176c22089b29aa31ab49b085da923b24740b043858f224e3c21d8385223e35262dd8ce09a8316e46a24d078e16188497441fd816207f2262c6f50dee4bfc1f38685098a0b348bf4ced8cfa33b469e4d038e2e431a67acdab2722120a26ac6f509a933b63228dd2999b4fb46664ce78f22340a596c02b003e08ea47ec61711f9018e03186170e1623f63058c9e8abf051c1b442178c2e18842af41b5842e160a090c6b70d621bdc290406382422cb422c806319da339a088c3ed0221018e0908063165a11643c88ce70cfa198c2c981dd08a606d4a1886af155e4c92031c121165a1164673806311fa33b60ef867d0cc6164a47ec38b06261b6447e836a80c7018c0908459036a19f4596406399ce018c0ef812108ae11642c940638242115c67384590dbe1e442c981dd03a650c418f8453264a018c8d292d509061f940ae4ce7965a1b7c8d28cc7a4d60cca65fc33323491cb6396836a993b1b7c9bc43338f220ccc98e80b899130dac424836e988b06d4a184c39891a2d4a617c70b0e2e185c5d241218e2e341a087c121021d3066200928e940f0b4c50382d697db50442904be78c361a125f0c79117b92f7e89585aa97bb46dc47591ca97ab336c2238ce48a4b32dc2924b2d8c2e2cb2087c10f00592f360ab8482978f4b0c1994b39863e4e62596c71324ed1ea61de831327660e2c3d4833c96230ee49de4afb94e64b6a577c70b23e12a262bb85750af22f32539c70b0e2e2d3a0d8c08d0ada06c2533d3ef25f1298e2b2824a8ccb199405c48ed94c62a7c53188ed15f5298e58883c515122af21cec311051a0e72503c04d047928161868a208abf182c5ee439d891a13e40b5839d0abd1dee3bd855e9407140475549fd82d6433a479c11b11e52466146891893df27bc4fe84af095a3db24fed08d09663dba4f7cf71212a12c484742d586120b523bbc7770f8d26de2b59240926313d449849af82fe1dd431c802e8ba3362c2e8437b84421fec17b88310ea60dea26ac6b909a9263e0f1819692df4b1c413421184223a0a49dc6b9077e4c3a498c5af0d963e5a481caef25c9044e0898cc0876b05ac1da48ab9c822a7a108c21110612136013927a8f1f0a7493481388e8706b4358470980e625c401690cd0dfb10ac15946938752460a234c5390db211a232dc08d0a260bfc2b68cc10366084c938849d180d15fe2bf83428c1f047c11786af2785182617882bd80fe0af22fbc6011c7d17d63008e428be31abc525458ba2521a84525457f8d5e14922a4c8290f5e30bc45a45138782023416d44e7837e07aa130c2611db1135e2a0911889ab0edc86844a7853e443a248c6b1075650021f5c3eb193a18645f343eb8c1a18045f04385887615a4734437b8c0243121aec0d7125a149a176c69f138d0bae35b93110a3632da158c5bb040e176a002cc1900090ab602280668517280c4d7421380ea2cb20f0c5630a15001600285df1a450016002801d03c2093a108c755056d07862fa838f0cfa348a0b7c3010d05050e0a186171d8618845ef4143828650345f641438c263b0a079c70b127500160a881590bee019c05680af0162118400280270a12093c4fe853b264a372c04f8bc70b1d001602d815700ce02c4230852901b202ec05780ad1bba05440ac81cb005a084410780f305aa17c42fa851319ea130c0a1809f0dfa1bec745800482870a2c00a400582de1ae40028f4514ce249470d40059aa2357c0028d5d13de3522079c20f05aa09342308ac90a5217c42fa85130a5e33d42ee85a901e612440a183e917a9050e26185a905aa0fac109839105d60ac4156814306ba3e4c1a98f3b03c2153c2e58f5485630b547b18d870c1e24c20a1c3850b16367c26182d5055a050c02c835d06a60bbc1bd82ed1aca1dac3a182b0870b134426b84d521690dee4268ced19cd0d7616a8549124a22ac1768f4e85d716a416a8d4101520ab625390012875084e3418d7a83c3063c0c68fda81e705bc08e89f880b7072c02484810802016c03380b102ae118c690846080b71004240804900b60784079824d00ce02b4099802c81e7072c02484810802016c0f0835f1872084c2308149016e051407993f704af148437b809e84271204481805b03c201240e5845f1b2107862408049187210040e592ed08c614e429880b5029204ec12b898f228e1bdc560405b8902012420081cb03c2240c4b790cb25da4d242318b250f96311405a80b704ae009c1088213131e32fc2bf8501227614ec1f486d305be331c0a9811b0f1e0ab421d805b05d6312c5318a7320e6196a175c35d2142422c8518ec70e122ce2156c7e1115a4e0c17582ad06f628143858a0686f73dac9b4838522e6312464486090d250ab68018ffb094e26dc7af82ad1e990bae6258a6305d629cc32d837b0aea139c85e4cc7a276) (ReplayFast.packedGroup 6 0x340c08d86c30ac6149c385841300161b7c6e488270e4644b442e86e9260a046c12385630a4213cc93785712386065c61c855a90e32bcc4384197a38610745af41658dbe28940b282a7131e28ec4af8b67032e04043da8745185d263e00586df23360c341ac41979476257c9f58b6682cb1b7c5128196828b292c0b281610a0a07cc0a2493d8772377a0cbd1b10d86002c36f819714e6263c6da85470dd221643d78b5701fa24f46ce8d0296af1b7c6f0498f8ac61b0c6af898f01fa292c29384f3082637a24c7cd5f0ac61adc3618b57131e33145bb8a3b0a8e26a46958b02998b16c42e691870c81263e36188310e461d5c42e898e96af1b0c3d68857131f361437485471469065e15391b10ac61b0c00586df1bc6065c525852709e6104c6f4893d861a466a0cbc56301fa24f44af89d71bb216ac66287b503c610c4395819700fe2d5a49ec0fd0ac6379c662882f106210c439587571b0a24f44d58a310b5601fc4c74de38ac61b0c6f18a4b0a4e13cc2098d5f1bd3340c2d891269abf158c35b89a91abd378e36f80fd1bc6340c6f3cdc9082633126f1c8310eae37866c2919a998b158c2d5815309050d1e35683468ef333145b447218e4236841188779068e45bc220932c81e736840794d9d8b6220a44278dc909e636726efc3210532443c1e787749bb3361451d4dd78752436443c4dd58ff213d442785b3168e446c5ac4dd18dd215048704dbf8a2a2d4a6dec70b0dbe466c68192a113c136d651a89d325422dda6bfc231086a1de26afc30d1861356e14c897a9a830894913468986561a243744d29a65a0cf24fdc2f713f5338e17c89d28a27438c2894cc785520b62662c5b318cd2d8e1248a3c939f08844e88903139d2d465a8848d16c532fe333909e98630c4451449c38e162d7a1dfc6b9077d1de61de8db50ef216343568126821f1abc087417b804205ea32dc5b51a810fae1e0865a842f085c1f546c18d82338a006c4cf001921e61d489c2823f21e408f469383ae1a4a3c7c3b90f1d12d62c3931c880b10146ad43a98b72331a1a5c6f906960b62073c3a90969005e07380168c0b18142ee4c2b8dea45c23acc3870eb1295602c8a548cef0b8c33b4b7580e63f9a0fcc3b903f1290e0658a42810f06fc043400d837e00324c2c31327b51c866d087208ef336843bc497ba14a30aa2a5c70b102115164c2854b0a8a25ea47fc5b109ea4f145ba460f80a6112a117c8790c1e23fc117433984360ce493285d4821f0c5c087849926592d866bf8b60985f2ddc28a8b6697eb046c6bc400b8016347a08fc11f0c1e4f0c11a8dd0859b0b346624ae9886a148c4e385b9021d29f630b8c3094c30edc5844a5382a616aa324c649193d27f60b280e902c527d621a859a8cc7148453e8ce0894744cc28a8c468017357c00584570cc50cce8b182bf079d002e005939e82f70ee4014801b214e05ec05c40f399fa0ef44fe400b9abe03cc617879119fa00a49c186b500c627d436f942322ea4a8c1c984a323621a1433e833322c6093c0e981dd001622440af49fd84620c64085834293eb357c22c939e8d330c8c284813f02f603ea27fc4ff0d3105ce0b98b6a937b3e2c79a8f411fa10c66356831706324b02079c0f3131336fc342498389ee27f247fc437084e4cb2079c0f3054f4b548d840f380c61e4461780f31a52357c6e0843908524cb472b822d1b7a115c36f82a7076e444c0bd8593197d0a9e6af8c2f22ea1e44385806301e6395c1168dc11b56115c1538685049e45fc52386df0e2e46d44088b0d13c20a34768826b1ead1b8e1c483811569182638b83558e162ad2079cd5f185e4ee48ba8dc11cae104c10d845900c61824371838101e61c2c4da40f381e61c2c4fa40f381e60c341aa46e38e1626f2304c6e307021c2c37086091286294c52d8a610d0a01fc88c82f115d21ff2304d24b0f661ed40c087450c12260c88c89888c1323fc5fa86090d091b8e031870b0dc61b84567894d11fe289a1aac6e106a9361e6c382d286ab04041aa4dd381a60b5a6e8c22d2199371e9c78d3c94071adc5014d9f99c22b026c8c7ad0f7244726afc62114e534a672b822d1b8201543c885b50d6a1b5c694845f1abe0f94a0b86b10a12272a6afc6f51cae370402a85b50d6a1b5c6af4bd18e222f426afc40722e134a63c8845d265933361e0929c998f10b488f4c8b81ea0db261bc24d06d530762da840125212b2e2848d908c170c4c08d93b080c7018c68f45258af2200a0f0c61d0c16322c2a58c36827b187460e40638cc6018c8d8852503c21e4467e867d14d2115c673813d08b2331c0ef8c44877f0efc98341e183c2198e385860b1a51078603191b10a4a07846e08e57085208b433148118e2e49648b346638f22245c5f241e180c646c4292867d0d0a1e44534830122564b8c8bf80d903c2380c2db898b179e2b2c66641e1a2ea370472b8495087210a44a78237265e0ac46cf8cd908b207842d54525a362018c3c886630ac64e3c2928811270634f68668d0799c2292a4a0c4e30b4520468d886850cc6158c5ef4525803611046af938f0d6a1e4488f86ab0d4a1a7c292466380c646c44a084c51a0e018c2da881100c610046e044c58d6a19f43428565098a198c26e939f13160b2c9874663a1e2452c16790d0898b19f435a8dc11cae198c69a842d21a2)))) (q (q (ReplayFast.packedGroup 6 0x184c61e42cd809a0b323e3c4f70f8d205636682490c0231943fd460f8c1e346c1a147c78836449a3c0c2f913bd1b3e3a790ce876b0ed45758a9b12962b1c56d860102d62e5486943b58b621b3c1da8979062220543c08bab0f8e26624bcc41b0b622cc4124860118ca17d240ac3110b662b7c3c087bb102a2f2c5c6898312cd0ed658a8979181e2d741da8bf8934703cc3678c23132228342d989a315a22a6c4a58af5158e2cbc56d49a38b662ca418889ff0f02181c4d14a0d99da32c24ffc2490b6625243c0864713471f1c4d149c984a63bd4a1246cf8d9e2b443658aea8d9f1b343678c589377042c1168dba933f0ac4129499181e62bc45d8899f166e31e41da8cac927326ec50689c912720ed44ff49879322260429e898697d7292c35585da93b318e44ec4b3b8e3632a2203c4070b192ca6585871b1675268e4d18b3b17d62bd45948c7c98e7137c3e74b23a5be43524cccb31133231cc5918aea9a570a6c5b64ab38836218a1cec9df12ce2acc5ae8b7f16162e341ce8bb099db1c6c5d54b2f8c8e2cba66ec5dd0b06170c250479b805a1e6c074853a998b47dc0258632880f101c7424cbf903e177264ad2c30b2620946d84c67883645b2626cce521a92a668878c390ee90f361e483cd1531312e5868311156913ee20d918b09f506865d381a12579310e83d85111f490eb61d683e918730eb40eb910e985f2c943e584a897df34ec33e4a8d80562a325f1c71117252c7e29c816290334ca440c4a8d8b864cc2335cb1f0cd60f445468afc97b72eac3888cb496e71c2c96c4b6da3da0b4a5b0cd0324892d5e079924496a747ac38889df00fe2d722f8c11b0be12d165f1871116892bbe43f828d11652a2638d871117dd299e55a870d156117c62f8833e931f127c2ec46498c8e192214bc67b052d24ae672840117a9217637b86f3002a505c42e447fa5c224aa239c401221511be4c7846f08fe11cc23c8efc94c32c947078a0091eb1bcc2de88f4931f11bc4c7847508da3c124c7cf0108f642ba23bc02908910d1e0e9922e84eb09d41a3446f931e11dc23784711e0d11de78184772175296632f907714ce419251fd285002a46844fb91f484bb40d4829825d1df5276675989a0939f00d42ee49a18bba160c03c81ac931f42c4856847d1dfd23fe577924890e311c48244861817e462242ec4c917ed09e643391031341099e13c827304ce402a2bbca890aee15cc5ed4857818a07b2409c4f922ed1cce3868c1685cb1ccc172847d08de3bca172cef908e2424214bc2e5189a32542bc829685cb310c1728296898701cc03c84c28f4b312465f477988321f4489a4733a1323bdc23b908e8e4326cc9928dcc8e27158c5c4926f1ac23afa316c829107e372496492ea8c53126c8db45bf99ba16fc9904505a36616aa079c0f30c110b5e03980ad06120b5a25bc68b0a2d03ce079920c85b301dc03982d881e703cc68f42b38a020aca079c0f317c246c20a2c6df048e4692079cd1f0e2e05148d884b701e64b545fa86c300161b7c38590d5238620445af84f7091a1b8c2828b4f0a9a105439945058d0a33d47bf92e317ed12de38b82a701e61b0c00586df0c52141438590d5189629148e1881123d62d7c18693eb09ee12343d987ad0e4a190425b8a3f271114160a291b101e60a9c36f8ce51b564a1438591c310222d7c625848d0a0918a636f870b189636f2079c71701e515fe03b8a5881e746c436f800b0afe18a4316823126ae1c2c0798e5726fe2eb412990d516be470c5398249091a153482b462d801646c42bf86290e161b0c36f8abb25464354522916717ae470c18693eb09ee1eb43da86410e8a4e2451f85168c531b7c38586290e161b7c86a8ba522ce2d7c8e190d3083613dc2468827105e1e94896872f247a4ae2314c1f70ace169486a8ba516be15c439b91c28aff46c40a28ce524de4ffc2b1855b8d6e0b4453a89a90a2b0f9400a450587263dba0a2c7170289044e0fb811289af0b1c261443b8dfe399a1a3d16f0afe11045cc424783ee472a0b2c1150772404c6ef8ce0828b347c38586e30e16091c8d88165028a10ec98182a70d86002c37483471702216441f87f90e161b0c00586df21aa13d488c8515082603f46e08a7309ae141426a90e910ca47a424286810c8a18a431685b313b1141642c87f9223621743938dd516b21a3463344d78b1a00bc2d68adf16190d1e1188e57170208c442e872710b21fe4361877909ae145420980fd068e163221dc0f30d0a0cf65e38300848f05140b291b1054e158c08d8721288e292c8b785270a0a10ec43890d91cae11920a2c6df144a05948d8800b0dbe05141c9868522fe4d94971912b148e20620a2c6df07260514385909d032f091c90841458dbe0e4c38586c3288e357c0a280fd23460cb43ab88610dd22e04a23854714e505162b1814506ba16aa0b2c16502e71c2c37141659a06065c0b286c3001616c4389817316da2df46e884f50a82216442b8adf14c223fa0b9c2a7236205940cb81730e161b0c0059211067a16c4414883f121a13ec6768b530a82273a0b9c70b0d86002c9088173067b216437482478a822e020b9c247077a16c40058829109e2434185821b068603f41de88130ff216c40058247109e0c2c19e8155239616a42b881730f4a36fa123cb7316c1065e0b291b10702) (q (ReplayFast.packedGroup 6 0x197c4f08221175a1a6c2d78249104e15f4140870705e2485453d469b975a1fec4f0465f8cbe15945ef868081831b7c69180c1058317f4079870b0e2e1f1a060c2c11a3d022e1dc829d018218cc4c7807301164aac4bd91c716e90b0636f91a5140a0cdc07986f30dbe159434d82c1255a303c3e682d10cfa19148e1870b0e2e2eb46258b810b5e204a607c33701e6281416086df238643548cd870b0e2e182427b85f717590b06379865f20ca1a0404082c121a11a6e1dc829d13521a6c1d64b0d853e25ea502c0f30dbe12543858a04902310c438943378b920cda2a5c29d07590cde36f833723490d0e20c8342866f2c3430b86df1a4603cc37986df10220c5c10d8337077a29d438b870b0c124354371841b0baa209c41884950e0e1d4c6078bac866f03cc3798811062e484c596870b0a961b8c63c8a75066e3dd263cc6df21aa346c20d8f7a981f0924313c62714f52a6618a829d1426303c1e7802902fd238e9af90e5062a2a62408c71725461c2c18b821b1f7208e407986df0c12348c471830d0b0228845d6421986420862397c81123ee1ab400f8c0e862f286418b8d028dbb1b74663417d8af205f218bc72f062e0e244e14317a3621c2c397831718fa23cc63c4c7d8e2e1c2c3978375062e018c36f8c7910aa0f7c86a8b81077a106c0db93a713c131e636f90a897af106c28b472f8e5e2c3638b89c2902347dc509897700364742397c72f062e1c5c385838b0c4210841de80970a9627841108f4c8e5f0c5c58680630dbe1c2c5eb86b723461c5c8d291670ac626a44f0881118f2397c72492d301fa20bc143872f1496481c35591c3090a176424691b498f31b7c209835497af0c5c031870b0dbe468c38b90d517ae106c1128e5c961b1c5c18b8c792346018c3858b0d12d62eca63cc7170e16291411288e38e161b7c5868d23061e28843e3c49517590d5638991a4862f05cc38b89c30e2e185c36f8317064e08941c9902c862f1b7c30b870b06aa1b0c07986f3148a238c69191a5092a2eb42d78c79062e312c1de8a75171e1f1c5b84c798d720c541db848b005e4c3c0aa81a10b51281638b860923362eb450289e098db089c03f8f52902b16bc40a4a7b8c0229ea10cc5c5043131661bc8d4098730ddc6a04acb80522b2a360c5290d81263e2e1898e8dfb140c37e42ed85da44a2619c6f3180e4e2c00a84df0747436c76540ef81da03ba073c3a301cd005e02c80168e13012c38442578d6e095a248d24709210b262db82c8937303344dc4b31966235ba1aec15306b92dd606a8b74940b089c5024c0f8272355c2504c09974e16424d8c22513612fe66c58e4897e7106c2ea4beb82ae149a5e5c2e325e12ec61128a04972b095452740dd80ca03725abd2c30c35286672b8a18815705040554b53870e28f2598c38926e92cbe1c48387110d1b7602586dc965314046c64b278ac6349a591c5b70bb236dc9e84af5909a16aa569c70b0e2e065a50cc6df1a46262c33e84e1273d28365eb8a4493e71c5c1c38a40934f1bfc2d549738d561a944b94721888210bc39049a38a021b6c09d87b0932304ec32d420d820208349f549898dfe0b6a481c6d7185523f6340884d83e607ec40f4743925a035c0af46dd85522db2310c38b10a9160e126921f270a3baa285d2e30d010e7667291a4868715347474319a49e03ca18bc31712061c5c38580f31a0647ac304854b1a4646945af89e1063208845fa8b710836366c413882f10621c1c3978755240e0aec24282870b0641dc3228a7b17590c6647e862108b229ca18bc50b062e0c641ce884d16a61c443a18b2317450c661a186ad0632395c976858c880f2fcc03f89f2862f142c1a186af134e305c50c807f062e32ac20386dd1882106c3a1c3e5033e3d3c6d5902e8dbb046c5dc8a4b23510c5e2858343062e1ab44d38c17143201fc57c83e5033e395c2c68253196a36ac1248f5a8a17240c1ce87430e162b4c47e86e31a06435438b81970db90e761a186af0236142a1a1c39d02160d0a49cc1c9199d240e4c580f2873b0e741a1942712060f940cf8e57127221345a98f4e9273269c60b8a19080e01fc7a749038e860e72426c4070e2228344ef4407880e32aa3a1c0f3092a348a36ec90316bd142e52591a4880f088450c43438686348c48b91a4876b1bcc3a1439d880e0e7436e86b9109a045c1da86f3035a142a426c11b0739101e1ce86dd0d72046c20389891345101e3798406873b46941a1884d15ea348c1ce8939076b03cc5ab90d518460ed44c849398dfe1b7435c89390b862f1c2d581f30b46207c9ef858292731be4358935b0bb10e764268af51a460d0c1f286ff14961aac6b085ab03f632fc0799245073a067c49c82210e224cdc80a4af58686245c57a4b1585ee417a426c3430df21b7435c8d2322d22c54593850b8d62142c4268de526612c9e8b485c505412c561a18a4b0d561bfc6b085ab225607ec8ae80b895eb0d0c37c86dd0d722fac20389a28c0b0a6c30244078b6e101a578cb15091a2c9a16ac07700e602b416a4aeb804600942e34adfa1e225448e54adb812a16aa568c1590b5528564568cbb02b91e0650a8bb5142a1e0254dcc0918da12346514a0d84422e8a4ffc10b022e00b24d7c3cf02fd266618a83b7221e30e44d7498396ba2ec42468b8c90fb440443e49799866) (ReplayFast.packedGroup 6 0xb040fd81f31c8242a429f87c30d96003c19d91b70ae214b440287270bca0dfc40f832914010f6e72087790e1a42a21c3c00f0582390419d82c50cde4e0c6e3433b86760e1a055d38307b6166c88f823301550f6e34b8dae85830b041ed8a388abf4e0c128855e90f34cfc9a0482599de1d0a3fed33d262d0e5e1cb93728abf447c2dc855e8f871ff49a68baa8ef327cc540458d923a1632055c6b50d561a942dc80aa8abf447c2cd869f0466157a399d383005a08cc43c40ab8db64c94055802c8d2f094424d466f846611042cd46398b7608ac2c645ff9ba6361a293c45119c1126e36d8b38887f322c35842c5993a0b121cbc38926d90b1621f837509360b141cb8e56893710fc35a8375058a1b6c09d839712e6176a162c2c51c82126c69185a909af1a148bf92e30b25126e72092211a45113e412931321ed10fe0078e41070d103e209880287cf1ccc609438794de0e0c5d14245938e09149c78d4886e34dec526838316990cf62db89ce86770e241c38a3a858b4694160c375170509b634b92ed223d04de88f85db00aa0d8208bc56d14fd0256216843f264900d63268ca4801f00d40078e41112d00d604a85c924be00d41ef837126dd00d604a8dc524be39040078375006a045c54983bd0f5203f408d88550436308c2c1840f026e06d686a91b50f863e7209bc56525620cf208bc0350db2497c04a83131c8217241ba8117165a18e40b7914315b22f9490f836b0412051c09b83e724a216aa0b7c9171a45045e04a8375006a0c4c35c885509162afc21086f90216135c2df840b005900d604a925f1c82003c1ba80350436045c54987a9023605bc2c1826d089e4e7a0b7c5c90582348a08bc035012a497c72086b9001e1724596816f0676045c0da82c4867b126c2d142c595861724293833d0d0106d62e48eb30c722cb437990d1150e49fc4ec416f8b920dd4720809524be0c4c19f816f001e245c293416f812a0dd401a925f02de4d7c189833f13d21bfc16281b50d3e2bd42ee426d8bfe43520dac313270e09b20b7c375006a27a42e48639060634b40238eb3035a273a01ad25f1c82025400785c906ea21541de80350a4e1bfc5ef8681128219ba01ac09506ea21541de848b1b8a497c01a896f0dfe0a8401589a102de06d43308778836b06d434092e3094105be37f849d0b463254961816e93430c0c7cc496f86ea02542108abf021606b49f685d88ef332542d14035812a10841ba8abf021606b442a86ff24be35d44d08af50069149ea078781060609fe333827e86cf0d9c0ad427f9892420a04ace41001e025413dc88d0706237a04ace412336497c96a827b24be025472090a9001e348c5f0867d1662180432290b717b6125422c837f14ba16c40be427b801e3904854925f0e22089413d90d50766149c502427b9c8209cc69140959c8242a45a98e41001e42a43888b73044a2b6c720800f21521c441128b73012a160c92f8d710b921adc2b189a916162f74598892b082e297485b85d50af205ac27c896e812b003c7208d7124be172411c82250ef2160c4d8809517c233d4598807f04f609fc7a58ecf22fe4b8c00340958ef208946b890a90e22025486a83b317c22816598841b140902562e4823918ee204404a8c6d166126c672090a913622d4e30c8b729363160c0078e410ef208946b890a90e222dcc4d88adba1aa0ecc20c8a05a3ca17524d8ce4121522dcc92f85c90472158c5ee8b3115b6105c03f84b91ea211ec2d5835d1d9d1de61c189de84e71de463b426d86262812133c3831735098611089b084b7096c13382611dad096e136825b04e63b8259cc31f27351276058849d1a712c3641492248f871f0c5eb477991d649ba2ffcbdb14be1de42ff8b7294bf297c5bf477997e2318c65a85ff8bfe1de252cc31b12ed23ce2e18d448d7b305c20d8c408b07390469144a39c4a147a11dcd6916d9003e00780190046128c2e4823b0b062cbc03c80731b8a43c418b458391aa003e36f85c9001e32741b291a507be0dc44f4400f8dbe003c8d2852797c2348a26bc5830b7d06de35e91e0801f018c36f800f193a371418b821b0e161c5c86a8b5f1702106c3e881b6801f128c2e483750d6e46c42b184d7062623cc31e811b0be218e452585270df21a840078d6107ce0daa26bd1b1094617244db8239062d0b065e382c0893f263c24f84d68e871d0c0b0482399b6158c9f4824d1a490a6614c941a8ffb0e245a946e5904215a4693455f967200b2251d1b10b92128c64e83df26de0fec6d68370894732741de862104360dd4549811b01fa018c2af86e51046128a372cd1f0abe32741de862104360dd4549811b01fa018c3d484a3081f1bcc20790768abf46c464e83bd0c4208a41ba8a930dca02cc05a8dad1ace09442af46e5a362327468f85c9178e0ef431083751526018c160821b023603f4251c6e50ffa1c2c25147fd8dbe1ff4391890d23690b061de862104522a4c08581171b8a0b040d6825114b20da409b8cbf01720afc8ae4a5987ce455498e4a0593d20dba251c4a307122dc24fcc0b70cdd085e10b85bd14b105160a280c091c70a9c0604813903e19f23e3d1c513f1197e2be8cb68c131a748af457d8056465a0b9cb0d19a903060b980c085830edc47140c18dbe348c36f80c101e61bcc19b82c10e161c5c30491a514c6))) (q (ReplayFast.packedGroup 6 0x12cc3fa8e810df10fbe05780d101ae3d647fb852f030e063c0c583ef1f4114be0688f59209214bc82284b32096035c7fb859f0e6602ec3fa87490e9a193c37584e9014e1fa2297c0d9207a00ec3999049016238ac716840109024d24230852f209e17cc33d868316950f669ff90468563134431d403ba092413401d82958b2e412a131c1471f89022639c8cde8077413414a803b208e10241318f5901a2035481e82e305ba414481d8d4d011218dc12d4263a09a0a5401d904704c63b8c06c903d05c60b7482894532075098e01d90472092133c39980bb04c61d043758c8284c71ccc66f403ba092133c39987c70fe21fbc8e98b0f23de00ec81e80d501b20f647ac403ba09238ac71682e105c60b7482190512076200c7ac84af007640341048693208a01541318ee301ae20141588ff68d27124c3fa8559030e1a4c7f04805816202b42008481005a118c88585ed2621200e06887fd9dc609f482747c78e66412405d84e9095e3d6406a880320790a56824904d099e0a547ac80d101aa034c81e87c71dc63fdc824873301761f6602b87f10fda474c043800100c11f1e399880320910a56824904d099e1ccc05d806b052a3f1402c81c90fb10a5605880ad0f8e3fdc06b82950ff9200e482904e8ffb3b8c131903c8f8f41340df806b2092133c39980bb0f8e1f663b587ed09d2144e25584af0a251f1e0f1873300ae3b8c03285a911cd1cce824904b08f311e482746f987e23e82289cc0d208d10b60c7884327590fc60c3818b07df1dd47f043eb9a2600ec15582af201a18dc81d43d999be3b8a158ce811f4107be1588cf8818f1fb43c180c70b3e07b417d8eb68367494c3fd41b184720c0c81341178d4a02342ed911f0866045c8f48ddd0d0a0f641f7828f0cf62d2c23c83f0822f1be408b8f8f233d045e3798c070223005408889ed24f2003c1ee408d8d6a0f0404681b3198206c40758df321ae045c9ae80b710b906ce2b683c10d6a4c3c046856d078207bc7278d93123e10b439981b307d608ac0bc87c7233213746d9867d21c50fae1f585128e67393c216856d123e042439947c389ee040491544b78e8a12da3cdc00f06611de606287d88e8713848b146978d0a16a4270931d19ce44aa07dc6ab0d5a03ea337ccf900562cca31dc67309d518ae3c391cf0bcb323c29485888ba31bd48c985148b4f1bd46ee8067016227c442e458d95122d2c3868b4e8b0709241bb924b05ee3e022afc42100cd151630382f904923e0492543d187a22c1229fcbd1168514ce3688b128a5b1f8c18441fb83f62e8417c89d68a4b4ffc2d1441188223a1c250450b87720a74419422b846608ac0164507801e289223bc545130d113e33e8ddb04d713746fd911e84cb4c8c132827d04d640fa132ceed04ca3b9221fca2d148910e606991f484b7096c718441580aa013c663440f85fe084a151c209081e0a8c35c8209261e0edc150440f8dee34cc342867d0c760c5435c840f1c6a2f9c29785330d61103e5ab8e34880b383c33e43db8e1e2eb215bc28d056e2a3c31543c994261ab409c411f886a047a1cbc5d116910e26113883a870f1804687437f8a6614bc8804371899a12b43cf436d815e0c221b3c93705f624a20ffc1ff19c62df21a0d3ef075906860d085a902e23bba19dc24912690b0600d847683ff0bec4fd40aba80a313a007c1ff01562bcc0078e411b5a0b049278da111ee0b169b2807711be248c459887f04f60f2458a42c191a20e2448a41ff815639040ff427b95de246a0ffcb2f04f503be05989a281570dd4055831301de1b6c0ff82c10d4e1a9480f8365049a11744ff42c183fe03bc05582c10b6a27042ed42c181de02ac18986b903fe141c1ba83fb06ca1ea41268ad913fe0edc160834083ff03bc055936f07be05be54a91a481df02ac1ba816f0b0603bc0ff8dc1058a1bd4935941723021a12162c16f0db203bc2da80ab06261ae472b8dc1045a0dd466c89cb080a334c21f935f0583072c1b340ef801e02ac1c680ee83f70bdc89f416f815607ec162816f046a26ec055837503f6390469181ff05810b2626a91a482df02ac720837502de2152162c0ab1c820dd4189833f02df05bc92f42c188ce34ec28541ff877a08c442a40ef81de49120fdc00f1c822d82077c389218d02ae0fd82c5001e390419d837501de02ac0ff40ef8db2370472b85b5270629a421c848119f604cc4fe836d02c245f407741ff9c8207fc59888792152348c1608e410f860b14007833b06ea1a149c1867d04a20bfc322844f072e16a4426837f0b6605f20ffce41001e0cec0fd82c506ea10cc2af41fb9c822aec16481fb058a003c1608e4106760dd40ff813b0b6a208c412911e83ff04ec2da86d90d6a0a248928e5704562474685879b185645540ff42c9801e0b04720833b03f616d41b882c510f20f6c72b8dc1215208ac11984c51b8e2cc43fe8f37223641dc3fb837f225a29ac1cb41fb801e0b04720833b06ea07ec09d8991164e2b2c6ac87430b1907ee72087c306e218341ed82c11c820dc443c83870ffa14fc3e186cb001e0cec16290a90a4a07ec1648b31082a279c40142c986e21b2c3fe85250a7e1ad42d385710a5a201439385e506fe4c3c164840f21d1149629f856516620e5c20a852483f70b04720853f0f861b2c0fd8b31082a200c2b885a283f7) (q (ReplayFast.packedGroup 6 0x412c2cf80cd08d61e2c37584e909e21344266867120a2411c827867b207a0db405142698376412482581870fd21e148f787f51eb206743158fe084b704940f19326842b061c0e341eda4da09a20e3c001095612cc3b68f5883330cd47644177861a364489b40e781ce411482581c71dc611d447f81771b0216220bbd04d1b02412c073904502ee3b8c23a857682ef039c82281491f8a4124295846d0a7d04c63f4904881cf014c06b8e2b1c5a1ef420084450956039c7f081310322009c06f80ed01d23f140bb85b520ba4c443688543209505de0e08401164a119423193490f96298482385290996413464785590ece469c5878177092e0e541548da683231e4402987bd080211146eb87e48263035c02987bd08021114046800101ef24b41808d2c81cf000406b80530f7a100403a80eb1366039c07b81311ab2228486c848a8263035c0298401088a38ac716856d026103de496816281cf06647eb40d781fa1434824904b01ae03dc7e2806703da3b8c06480e70802085408d811502c629244b681e3048a154440386751a961cfc6478cdf28161df40c842458a5214ac23084df2099085607384010a3a146c82481ed1dc6032482580d701ee3f140338e2b1c5a167c2cb8ff7209a137c9a48461221614a410a8fe1191e442439f8cdf28163d64806807306fe367a10ac05300ea06640758ead1669039e0f68ee32092412c06b80f71f8a019c286904518aa1ce46a580d30b3e036c7fb852901cd034e62a87410dd61cfc33a855106e214a406941ed81ae071e00082ac80cf0004236847b208a3b8c029806681ef412c82480f708f6052477140f7a096412406b910d209a165c08a8149038e3b8c07b8488838f411c8268bd320ea20da07bd04b209211ec28685290a6a41342cb8551028e201c3b88ff7103a1e1c0df800d0e22215a073cc8f01bb05c47f040db8b3e165c7fb904d09be43b206bc46b209641242868001209e1e4408a80d7104236043b68f5908a2338406d86750e7e337c771848102a63fdc2cf8d6501b9036e2948e2b1c5a15442a98597062e0dfc82640d78de21e441228115209e1e44825904901ae411424181531fee167c06d845319c203742b487c10d4213046038635132a13242c48e2523d2413414b903c81bb22b460689ef18022ff4031833681b74fb48238ea5095a2ffc60040d7822a413c2359049000210c428d851d084e25142408f591dc6030c66f87410dd6035c9f68ac3208e414425782b081af11ac7718cdf0e7e19d43c88663209614347158e2d08ae170406b904d0b2e1b842ab40d7a1da2062069c489208d031e62a84ad07fe38f439d40bb991e3f82056d4430cbd029e06187990105022626884cf20a25084826403b89662ae2000c0a71eb2034477180d5207a000482680891fee412439980bb015a40ec01d82c704b502b602b81bf0b3a133c03782dd152226e432782fb03d900ee0538f5901a23b8c02b80d5207a000482680891fee06fc824859d099e00ec35686a30d5e02ec7158215054212441d28fe1208601b444c40a7800241340448ff7037e41242ce84cf0e6602ec05384e90fe6193c0f580ad1f4202247fb80af07e1029e82484b3014e4112056d049000241340448ff70b3a133c39980bb0072063c0229045014e314404140a7a09202c425584af1bf6411a044c0d701b634b2022c4b318a21fd2000d2c3007641242948001208a01147718c550e721cfc6a5864f0a6a412c7e280d3191e410c7f08c5f038e03dc7d0808902e23fda044c59f1aee3eba022c001208a14a401d8733209202ec05780d901a2035c81e8f591fee01ac259853520963f142cf8059037610b433b8fa120a2011404487470e92473c3b8864f191e154453b8fe10a1a061c44e8fee811300ec35190491c561fd4449818703160aac1578fe12076039c59a40018a520004053853520963f140448369018e410c200803b0e6602b40248481255623b2063c0b1015a031c7fb8d431a59031e77190490b3e031c39c873f1a96193c3c68c8f1f5e037c6bb8fe0818f3b8c3998cdf0a5d022682485351f8a412c82785290e66037477180c701a63fdc3b7859f0dda15540318f8c8003412c000808901bb00ec056804908024aac99289f08113000401d8ee301ba02247e240dda092031c7fb859f017606ec069876f239e1bac3c383c71d6d034e0638ff70a5200ec3db8c8f068a33c47f040c78a5200ec39980b1015e25447ac8cdf0e72352c0638fc5191e3f841d391ae818f00ec044c3630fc5000605880ad208600047ac80c71fee035c6a1903d05c202240e383ee81133b8c02b806b0e6602ec3b58088818f410c82580c71dc6036481e83f305c206f40008f590e6641242cf806b10c2232406e88b6818f06f40008f5900d614a401d8733209202ec02b80312096167c31d8bc50e721cfc6a5876b0c9e0b9c1e58ca71f5e04b47f081871f8a0eac45040018e66412405d80d101aa034c771903d1fee0fcc0de904b0c760004063463b8b3e4f2a31bc67b209d0fbe29a8fc4818f015c0de8a43018d00ee1f7803b0a5f3d6406a8d2c807702b4058803b0a5e3fdc6a1903d07de1ff22f9c4cd208d14be1f78ee3006200ec3999049178a1cec8f7852f208a17cc25584af07b117ce05d80af1d021be4041452f87de3b8c0188733178a1cec8f79049015e) (ReplayFast.packedGroup 6 0x3240018fa100661654000904b0b5211ec03087410dd613a425584af03ee25147ac4085a0923b8c06480031f4200cc2ca800108d6018482787390e7e1d043c88d4b0c9e1bac042865301131e4400084ef0ce6242c8284085a09616540018fa100ce41342d493d9039e3f12033c0031f4207740e981d91f8a3fdc7f0818914ed014e62a8a1106e100f60018fa1208a4124000904b007a3f1407080531fee16a40dd884b031e06247ac8fe103b222bc2d5405383e6000c01e81610f2207dc01e8fc5208a412482580031f42144482786f100a6002c60f852b209a137c03386791879019e4c08be119ce22b42038f5880a7413c8248001107a204c000897914fa503c339866520a100f601e814d208a4124825846d00063e8428885951dc6010624180d2807b4bd42d48ff7208a412c0018fa10a2200f482786f11302185c005883d12fd00f60018fa103124f547f040038002000c0728053208a00f47e280e92092071c02081491dc602240968f59099e1334039928312e2413482381470a6a10243d488188083158c682403da0920104771803d01d63f8402990451c5638b40968c5509a21ce48288d4b112214a46474041807a02140758fe10006014c0148027208a412c0728e2b1c5a054c0858ff7209216a40e380cd209e019c448885320a217846b98673056240343f880410b96473c3ed87730846323c2a0862280cf00f4000800301ca054c7fb80eb1fc21654294806701ae3d62042c053208a412c2369048807b014c822904b000200f42358475055a3b8a01ec0a31fc207040428ff700a6411407280030b2a000482481c7019a035c7ac803d0316203a06bd1cb0ed90216029904501ca000c0008e2b1c5a021482681d30b4241240e381531dc602240968f5909a24a0c3b6905114c608044ba81a309461c22042c0a31fc2412c00185950a5625643b791090dda1cfc2a8850d01ae039400180011c5a337c7ac9283010a1db2051c053208a028c82680e702a63b8c82484cf0259039e05185a90005028e07280a2806f00dc5e2408594c625c2033cce9194d014e00180670aca147437f805301ca1004042844b0fca4ccc3c880bba1b2048a033d04b01ca000c2ca8401010a039c7718481032205242868fc5048a412403385510a7e201c25a8d4b0eea02ea073d04901ce3d640428513011105c68288673209d0226825847b19be1d04375873f0c9e1cec8f780bd01ca000c2ca84e9099e1344266904d20a2411c7d5807907d63f8481e8ca701123fda073d04b01ca41240b88ee3019211ec07387f123a6502c80691e91a5905c65298002810b1004825800101be03a40758fc51fc207040428f5902c60914094876f0dd6039c4968ee281cf039482480010eda412c0018595019211ec07341638902413c0f6930a810b03a47e280eb1fc20084200904b00061654000816308d61204771904f2092337c04287390316352c7fb8959209a074c0b4c4df0171058e0748fc501d63f840e080df2096000c2ca82450252473c88487870e7e329c7fb81531dc6337c23d9048827b38ac7168200825b03940018595038e3154508879e81cf12ac25e85f309d1039600180e525e9020e05e8cdf01061cfc826864f09cd03960fb800281bb4124771847b2095021601880bd08fa011466f84ab095e1d0482386eb1bf634bc26590510ce613ba022ccdf017a211a006cb790c022dda001c00d000641340e9800109be33da006c00d208a039c240804502c5020e066803119be1cec8f780831a0212ac1ec4045800644348264003a0964124073846b0b2e133c022818700063f140a48ee3019202147fb93d70f0e1e2c8e986eb19be502c2748f59201a12ac1668d2c810b098c001c045030e412482580e708d6072429580e51dc602146a580dd02523fdc001886881cb0034822848101cd0116824904b01ce01147fb81471f8a037406b80858a5611ac042904e81bb352c4ac80dc810b032426785970fda201c277861d0aa90116006904501ce01140f1848102c501160df9049019a133c8258597001a4114073846b000205247718057008a090c2748671095625147ac806b0062337c31d8739010e0bd4184903c808b06fc06687f10fe61f648e9864f19be502c42b8f5905e640348f4903c801b412c82480e708d602148268597099e04f47fb800d1f8a05247718c5511d21d040c386eb038e1e7a006c1bf019a133c2cb852b02d200340228fe101ca25643d0876f030e1bac0e384e8808b03ac02281c702fe13a40eb87f114aa410c8e783d5025901160c3819d008a3d620b4c0cd0d221bbc3f9878b09d2085453b413d81ba0214826904b2092051c7e2895922121cfc62a80d782a63b8a042c0851fee054c0428ff7028e3f148248ee318aa1ce46a581710bca3f82042c085221a3f12042c269010a3f84051c0eb1f5502168248269038e039c825859f019a11ac06b80850a52323c3b786eb0dda11642788555209e19c40f0408581464124825859f194e3d640b380cd1cb209a40e380e704b63b8c092846b01ae05a43f884e909e21344266867120a2411c827808527da04f41b481a90bbe2b820b4c26901464124825859f194e3d640b380cd1cb2096c77191cf0c7e137c0b481a9a09e104c82183c507e640f48f48fe5035240342cd83b10b962caa051d04904d2071c073825b1dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x19a047c0a71eb20004174903b05860c1a041c0031f420024824859d019a004c82384d309da1fc48e793d9209501660018fa1008a411401b8009209216740668013208e134c0df80711796414402c84ed0fe2473c033d3ad0a52306202cc6372091011601b80a71eb20024824859d0026411c0298040806f0024824859d019a004c82384d300063e842358037208a00fc1ff84ad09d21fc43ed93d3209500de05381631eb100462588e6c8013004c8238009099a4122004d04d03c6023c00890510136410c0de904b209a004c823807100063e8400080091dc600cc0628bc501061cfc173864f12ea032c03340098022414404d9043209a078c00180010186002402282e7017e25d2004d04b209a078c009904700063e8402c80091f8a412401b90450a2212b405040bf83ba057a022d04d00224144271809b2086412c0018fa10002029c7ac8073017e06240228fe08197167c82440bf837a004c82380710ed61e0c098408380ae020a008d04d03c60044047c08f2091004604d904305de06f4009904700e2000c7d080111dc6015c01980c5010746fc5e240118022411482681e3000600de24080828023026c82182ef037a412c009904700e2000c7d08511006e3b8c008805900123f1405f8f590196028406bc4ad20910286009904707fe000c7d0803f083e1f740508105030e062483a8fe0817f12c440540118026411c038904b0136410c0de82ef006e3b8c0018fa10022032c7ac80bf0962343494340cb88d63772008d04b0136410c00880c3819a4122008c013208e01c40de82ef006e3b8c1ff80031f42144401f91db250e254c3af87db23ce1e0c20f84ab09623d6402188ad2722061c15580cb0fa640f40088d5504be40ea01bc05708ea03148df80368137029c7ac904d000201cc0ef8168811f412c001846b08da4114041c23f02bd01066ee8ee2807b1e44000867321ea414201cc06d037206243bc401380263d6401c9045097a303201cc03d030e00e40208fe1010641340e280031f42038c82587d30eb6352c9ec8fc52092212c061403d80263d6401c8043010641340208fe12096000c7d08001012212f47ca9049208a11b42cb8511011e15442ab85290a561b7c01e8fc508ee05340c48ff6811f000c7d080e31012201c4d68d4b0fa64f640c4808e8073020c826848500724122047c0c31f89020e04d80131eb2000c7d0904b097a4114288803f209211b4255808300823f84071808f201a035c3e987630dce413c2e5842281af000c7d0900d209641142888f95209e166c2e58b1702d63082047c09b00263d6404784bf0279023e0018fa100263d6404d84bd208a412425580411fc2038c0008e2b1c5a0374047818701ae06947fb40dd80063e848258511007e11b4021804d1dc6403462a873b0c9626b42118225020d026e26d80131eb2000404d80d30125026e26d809b01a7007c250409b8136411426d80131eb20004048818701ae3fdc0d380d317ed035e0018fa1209601047f080e30372212c82440d3878238ac987409b80263d640008e2b1ada23ec550894501330f049874083872a136c0208fe100263d6482580031f4200046ff9045007e144404183291fed020e07181891cee07a2020c0790002010482684db008b076405c4041a092004c7ac904b090a000c7d085970082020c0cd8ff7037e03340f587870f16473c37593d91f8a075404c904501ae090c0228079000202e204cc0cd0b2e06fc0f5878b0dd601e4242800108da090c02280b8810701040098f59090a412401c904b0b2e15c40018fa1115a12f425f90451f2a14442d1897c8083004c7ac8485209200e4021904b0b2e133c03c80031f4200040c388ad095612f4822803f0a2211b402084e90fe2473c3ed877127b2107c21185571f8a0ff406084d908d24c946444041a092412c0098f59030e121401c88ad097a411423680031f4200fc255914d0b2e133c0b3809b013203340678ff7207a053416191e91f8a40ec806852b040624e427e877a80733b8c06480388027000c7d0801301063fda009c48501a601048268ee32096000c06e8fe10026061c9ea816081bb02f40018fa1031a1d7407080d72089034e01d904509b201ec82580031f42412400984b3031a3f840e6814d1f8a034c8268c0d21d2163a069c52b01a5029e0018fa10107063c00940419dc602f401cd04b208e000c7d08ee30066412423d8597099e309c0228039208a14440204045a08e13740b84039a09641242cb8ee308f6133c0018fa1006601843a086eb09d212ac6fd401381ca34b407280dd01ca039c1558ee30026000c7d080a7209200e402284ab095e411c20193df209a020c6b18ff681cf3b8c06e879681cb00ec00940c3829a3fda01dc00110d9004e8249045002611b48254013a09241140018fa120961fd43a3875f018614443e980130075029e82480c300063e8401c904b014e411423685110fea00ec3a380130409029e82586712092000c7d0803901ca411c25784cd08f2029a072c0d7000203844368ee281c3000c7d0803918a60112041c0031f42063c2ce808281af11ac000892d01b9034e0018fa1000207249a88767042647bc7408ff68197032c70440858d0a0fe42ed403d800200f443680850079028e25584af088a013c7ac40858802021423084df0996122482390491dc6) (q (ReplayFast.packedGroup 6 0x82c10489af222904fe5fc91f8827b11949768e1882634bb4237412d804e006c8908c2a808f0b6c0238cca82570924083c379020d04a612483790001049620d87d117ad048e3888b788223044438b8c1a8223151c56991b100161b7c3858a7310221c5c8da8d2306aa2d7c01b926f0826340c2b88dc9104e44b420e91c2821334dc8728bba81cf09240734107861a1eaa082d11f0d6a4c6c078c401005903b602e8f4681d716bc62c82250c02363a073c60105ee08840d940e593920002071c10101c308941988655096e1ed206fd1ab275d037611293a481b7159c66640bb817634a206cc37702ed035e1bc854481ab16f447940cd8aca1272065c0ed0331019e35f80668193003c37140c7801e4a4a062c5b50d6a4e0c02c845d1205030e10b8142817f2aa43888ae281730afc342404d8b020132053c3b90a95028e11282fb050a15243c940a1960e2f3a04dc2251619024e2db89c6811f15944d44083a36a3e7424691c280b30f4c2ed4037810e00dc3c880930142026c01b8791011e016496780830d6a02bc05b81d903be077400a8ea70d0a19f49cf8e571b82508c69a82cd057e0ec40538a75014629a462240a78a0e03cc1c9819f0af6477a051c17519de0572050c0370f220164049848f13f219f204dc03709ad024e96190f6806f023c02c92cf0f2200dc2c2939e806f1b5c6e085b51cae161c04790f70d0a035401b8459012635e49c782ea8127015422e8444811f472c041c0830d6a021c2d088eb0d0a01e49c5870105964d92044caf1166d021e34b867c810719f434b8e5700b219f445488ea80cf1b143658c6280b3493c03388fd00b244ac0334059898a0162033d1cb00b316dc02c8067010604e4815408380ce01642db80831aae1042041d1850941019e2db898b0d0a447c69b8b2280b316dc02c898b04624d14135867c80b316dc2ed86f30b6e0efc54c911f05462c8a029d233182d01368b5867e8097012c026802e808b1ad45e040419a7e282c10f8a70807f003c977403d816e02c405a90f7061100ee3888a82806f370472b85b50222120404240338e362bda009c3750de2141a008c255201d00262b28567062d001e003898b1cae11549cf400788b228644c5816d1892262c0038009149e1f9c00840099316002400383050cd22fec30140118022004c784826f2071004e13e82711dbd00468418ef104ee40a2004c16d000e4e0c2ed85b504a228644c58c490cce180a003c0070902166a003c459002222ec004800701b21a12003c009000e011c4d98cfb2445004633e8009890205b4004883d008e072c03b801105a20b5a008c023046e2bcc1b283e506320b12004c0471b2a001e24080290042009c0e5845902da11ac41e800709362ca409a806501e62f6c008911f21de1154009815f01d604244ff8bc90a0e19c40e5849b01be14a40048037007600cc7c6817b033e421a01dcf8d02f6067c84440379f1a05ec0cf8ffc806703342cf8555100e1dc46a587f109e20924255894b025647d40784013804223aa008c16d03961164003849b107a03cc5ed81350052009c0108b2901be011c294846b0cce312400985070f4a428c8498fcb0022426c2888fad02a603ac7ff8d4f0b3e24fc0944013907a03cc624866717b600a4010802712664f944ff83030f020edc13f908107ca067c6218010800f14240148021004e072c023845500261b6c0a0932513b60dcc0ef80068027115441e8459273e05b400982310725004e22c883d0cce1424010802702da253c3c48ae901e62f6c62483030f0209fc840907f1f521444008c6071879000e7da90b91f9e42cc86190091f1243040e48599002100060008ff7007a12ac01d9045006e41240099047095e3d646618e2d0802013c0048ee308d6000c7d080330192018439d89ad030e32ec7f080e3020a1434a0f844a807b0024771803708d6000c7d080332092032403087410dd6004c82384cd209e412c0008ff709d213ac2cb904d03a600f201dd04b006e11ac0018fa100123b8c0198013208e14440639048806f00247718037208a21c401b90450026411c06b803f000600dc7d09045209614440048161026a07d40099047007641341ff8ee3006600047fb841f0fae1b9c3b487410faa337c7f08e911eb100ee01f8009007500fe8248013208e00dc82280091dc611c462a80530e7216543b48589092615cc826403b800614d40b04037a092413c0018fa100123b8c01980011fee004c82384cd019211f403087410dd600dc7e281cf047e022414a904c806f0024001812502c1002601d904b2092004c82380031f42411401f83ff08da12b4288841f0fae1f743b486750ec21894827800b0aae154c2ca852901b5000682480a71eb201148228001001212ac4a2804f01260f0401b8013208e38b420080a3088e15ac94e4009814e3d6401b800900ae0102004c009209216740668013208e134c0df807100b2021c3988783078d01660538f59008a4114027803700e60024824859d019a004c82384d3037e15c400180011c5638b402c8fc500ce414417182e9207a40ec0478e9d0ce2061c276913d03d5019e20087cb09c24a3c36b85ed0172212429886950d6207c409f8d212556082c1924059801241242ce80cd037e016481e80830ce2023c8288067239e1e1c1e3406780063e840229045006e) (ReplayFast.packedGroup 6 0x234a07dc0df013a229c45c88cb12c6298c44240f191ba1c4449040dfa5aa473406f40ef92ae106c57f40df91960356388890e815b00dc38d888a814b1c44440409d83063e12049c70d175101e618a834080eb018c00786e90d121a1c6c7404f85a244ec6728d7919b6013c144842f00ea0434927822b1a5600b203ac563009e0b44002828919ca4a14049929c809f0274603809d00f201d437e8cdb1af2339400282d10a021adc37980a50dae16f447a804f262230ac0878324814b027400d8b24813b001403a82d10f9a024e37a851480eb01d400d839d0a3a498c8d280050ab50226239853a80eb35e48d2404fa2021714302402185a21f3400d929d1631006e00d8821000a0b4428086b722762abc0108ce5252a2b249f0810d009e01d4a1e8451165218e449e808905b603bc3b686d30dae4cac64940898cba332c05688ad08722c7a03ac501155e208489d918f0042001416880a508b2013c60693e101e605b4283839317b627bc5288129158d013e280802127c220841688049012615fc027404980560122027c451165100862808aaf2276208400284270042013c2b1851d0092022403a80d503fa4412044c13520ea00b480d83c900d101d622c8075004220848778c0d08aa19b42544075809e158c0108005011201d403c80b3016a23641e4858f0d3e01a43a540899042109c010804f009214742808aaf005a04d406a84270a022abc4108021009e012401681350a3a158c89d81fd1bf6022414e809d09520d1c3a58685081e2f0a04ed0ef289203ea044c2d10bb233742ff942121dd01262e28048809f0414010404985360522010c0490042109c2808aaf05a20224011809d1ab6013a04ec11b0a6d013e02780df0a0244ec410808900922abc00d82d10d6e08ea027cd7922762084024802100360b4428086b708b203bc4109285062e10d420980050da6013a044c4270a0202243c88d068113109c21a82d1011232142bf8d9e811301240108427086a1404557913b1042001416886b70a3a0b645b6809d173204d422c82a9025a022436981fd1fd9022609a82d105b214045578b992276208400290a70d3228540b682db1fda458c87140498042109c21a8501155e44ec16886b70f2202244bd92ab0412012422c8d3d025a037e36991a48113006c0108791084e10d42808aaf0d6e0224880845908aa171c34a823c811344ec0448135021a2f0c8c181cd01ab12040ae40898dae1b4c4109285000a00843c88427086a104c2808aaf005a08a4079804f97b6067c28383932336421454d8983072e0222024d013028600b2010c00507d21204213800503a2077c0ed93dd02ba05941f2401b9042001416885010de61a7435286a90dee23bc090929517da109c942801513ee44ec6cf80210eda2db416d93ef003500863799285147e081c00dc48107d90016002811701be0b44a0a860b09be006c010845d0092372c76592ff03be2b7c5ea404988ba1b6c28086b72202510c79e89cb16510086a0a84df0d6e349c23186f71c4d006ea0a8005022e037c06a86db0a021adc22c8451186621f2002c11701be035436d82d10a021adc89d80050092006c22c8021155e042c2938b6d041e35a407891448093001489d80df0db60b4428086b71592147c08c86f705b22db44338d6919c1006e002941509be04ec08b80df05a214043f093f51a2e1004670802d2692095c02780491cfa0b6c6a3815c800b04ec06f86db0a02208415987eb0dca10f4215801b02ae00141b7410b804601cc575834b0d6103c636d86f5250a00548aa835b0a750086410811701be035436d82d10a021adc560810b159235ec90e86f7086e008416c8a0301e102761688ac9086e0b64016401b85a20b6408b80df0a0206bc200857109be4d24223801b1b96027476581df15bd006e28086b7003616fa077c0ef0db9045e06f81171b9a26440a680df022e37342dd85010db62b5421a8b8902961ec40598526829b037c08b8dcd0b7614040a641178dee51143529107022e035400785010a3e4a1400a815306b630cc0d7415393ca0f72078c5c710fa03be00e823a81bf2a541ce86a905a229d406f831d063e03bc07840df863a0c6c06a801f00320b4420a8b2881ab035416886b701be147498740df99ca05ba06ac0d501be1ab428084991af230345648437185e41dc0b68c928293177493f85d881bf035418e831f05a2037c16c802d08022b2206fc0d50d5a236406f410b884e2b2206fcac901aa0c7418f80df0de61c8411e410585a21adc98740d5820a1bcc6e685b70b8a1b6c16885010d6e04ec56480d5004210dc9da82d90769041636d80df0de6373408685c30b6e171437982d10a021adc05682d919c1037e168860a812b098450440218282142400d86db090214ec010931f1c8223ac691401b80520084013810b19c2037c88b82c102a6006c0108027012a045c4a740df821614240a0831f0036008401386db0a7611540a480df093639f479e81550bae0e8c08240df82921204007815f0d6a370c2eb931b01be0f720afc027003647240a4c1410db6142429d8021004e11640148ce10292055400381e504a20c7c73e84df23963b2a0a9c02900360d7c565414d808a4d2a0a4c31f0052006c013802119c24d2c22c835e812b1ad404a85d706c1047614c811c828f1b243608c628287))) (q (ReplayFast.packedGroup 6 0x2e460e86a30db210049478683057e0eb205cc02904d901669c182512706093c2ed81cb223e1bd49c186b5286e0c6c36c8cd913964c4407c80f505be49e40b04029813e447c21480590bb60ee4014882d19fa4aac0bc80b9221d00a604f89c7179e00a408b40bb806e0bb4050856e813f244c2da939e813716dc953829d101a33ec590405f8246316a01ecbef164a101422d880d273d00a61dc86f50fbe00dc2b7400980122d92008c3bb02e50026420803716ce027c5b4801116de17f405d80291546001442c883f007a086c112800914661ae41de8b71261e2dac50e920b0c5a2d4201ec01116de00a4551800510b220a401b8b67013e4f245b4402980222dbc009803716ce027c5b4834501e6030437983bf176228ca008c013017600dc5b3809f16d223043008e411546092406f8a33044a1bc40148b4102da44a4342867d25aa1a5c639825500221a8c475803d02ae47a4199895b289226f2014c03716ce027c05d80131c822da4551824901be28cc11286cd0c020aac2d78671117a03c404d8b7100be1e4c3dd8835050201d494c82e307ae195c01440bb806e2d9c4e880bb146648445b7809f16d21fec41887572496390455140bb806e27445b3809f16d202ec00a8815154502ee009803724222dbc4e88b67013e2da40b68e411546021c0768c72813f123c86f407580262142035cb631435016e2dd82a480ab00dc68f40218af207fa002c70b0e2e1c545cd8d1f00c6003c00280370e2e1c2c47b8b81036e1ba408881970a8e26dc37986b70ac629cc38085ab0e2620444268437062e1a0416589d8800b347c01b87170e162e94010800516e215345398459175a16bc02a936f07bd001601b8ba500c6003c00285631af233944f080fd0826397c6428a4480431c5c031800f0e161ba435f8bad1a3e00dc5d286df0041015636f91a51a464b5438b8037174a466c5068758804300848cd822500e9008622c8014802f008400b402980420bf200fcda905f20bec4f04015871a005496d8a73002b00542008611003e016c0148055071636246d689ff02b50156014801500b6100430883130d72003c1c5813b02660f7413c8055084100a600a8029003e10043088313071604ec95992ed229230da02dc01f08021844189806b00b6278c3964029880200a400f84010c2245246c4402988c611841268364803f2bcc1db840117ca1004013801d15e60edc1c58dc50c7a4d7c05d8448802b1ae404f840d003e0c4c012802b0812047400a83610052102c2df8467016201ac007838b05c9047604f840d0816007c014802500560c4c35c800f0716054c1b085bf08ce02c403582e4813f0e2c04f41058aca469204fc611020a377403580b108c6118408e809f0692072c1b2409f86261ae456b809f06d50476058919d10b9041600782e4807f36645db4013a46e348c00986b9007e0e041be800f06ea48dc46f811d023e2dbc08286f5076e0c549af81a10e01047e1ba89170be1041601f837d070248dc08e811f1b462c2c007819f25aa259c1cd8104823f00fc1c09237023a4b541be8b0b0026003c0cf83e512ce2ee45fa84b516de04148c1816b073615c434b87031fe1047691b91a4822f00dc8d2403fa46e00fa087c71115ed00fe01f870b019200fa085cb1302361a8435185210dfe31ea082c00f020a2a9c1c18a1f00031c44000410587020df491b8b8c81cb02b4387824081ab047466a40ad971e02b41a78c8101aa158c2c58e5b0de103565c78c2501aa31bc072892e80030d3c640838d15ba04141a78c810722177c63a824904aa0002082c37d171d03ee09390cc81e30924306809b044a0a0a072c037257503568e180ef01a9037e1de839101c9035653291c302da311c27a8e4122522b7436885f718e902b638e8c6a813f14c404f40a59afe047c0528af3098e21fc439924f120e23c413d88b0814b046c21a80a5045a08d470a40a5887609d204ec41b15fe4ae204bc60109c901c69688e8280d705d42af404b8096025a005c6f30d3a1a941479159001617e462483f48043008438b806a80df0d5c95f406d853a0cf2035c0210e162382010c0fb00da221406f8895004221dc035806f2496087c0d5406d80420294035806f05ee01b408582b880db01c40f380d501e201b410d821f03c6088404e80ad111102761c889a7177901b617b80df00e201b4035806f056a1e9c395895d0216078c082899d013a227c63b889a821701c43d3872b00da01ac0c9410581f61c4444740fb81e203be1c886f081bf3904078409d86ee0c34035806f05ee087c0c2407181be21bc3888874804303c406f806d00e201ac077890910ea008447c895710361d444ce8195111e03f41de8391094a31ea010d1cd01de243c06f887512120274036807100d6158c010890109f24fcc3bd40efa39a03bc38888ca81df03bc01b87111efa236a077c10b020a473407d81170e2201b4038806b119e03bc087411781e21acc036807100d6158440b8725022e4c3c2b18711119e2b9c45f411780da01c42b0881b0eca0ef41dc8711110a258c45340fb81e2037c04e806d00e21c4445c918d07720b4407d88c30f921d3c2b0410580da01c408288450e9e042c4ab85610e22043e06f809d117e043c461410b8e222312082c0f100e201bc082810a821f158c010410b8e22235a082c631091e) (q (ReplayFast.packedGroup 6 0x3e720b8c005189105be002819e82d300141d94165800a4a5a0b1c00511e10586002888c82bf0014451415d800a248a0adc0050aa905260028556828b00145854133800a2d72097c00513bd0456002887e820b00145dc40fb800a2cfa079c005192d03260028af88183001454240bb800a259a01ac035017502662b2812c80fb045c0364063a39646dc0a6812e80ab1c4457240058dbe00148d2404988de0282002c0551a06056c002800f018100160ad86df00fa03cc04c86ab0d5e140c4718063000a216441487af01920c5c10d85d50b9e104c34681050092052403b80fb219a01441958cd7185904164718063000a2164414807d01920c5c10d815c8193056c04c86a7285603ca04cc15b018202640798063000a216441480c9020a01f418b821b0baa104c5c491b0820b15ac117833919910266079807d02660c5c08a8099020a03cc03e8133062e001442c882900c64f0c2098dc9044a48e204cc0f300fa04cc18b856b0132056a099c00510b220a403180f300fa056c2e4821b0afa510c2ea8413020a01246c6410580c6001442c88290baa104c0798b89121a43aa079c15b020a030607991b102720302082c6df21aa018c00288591052041410d8bf30e2e01f44e1410580fa0a9c18b407d9a3e01f40ad810500e604cc0a291b082671bcc1678133236105162b288fd0b5501f603e8145000a2164414806302bb2434906407d844a01f2082c15d0dbe04120aec07d028a001442c80630992104c06e407da346056c0a2807d0f52365c46a407d828a018c00288591052056c8d183bd0c42086c486815d21fe0ef43108dc525620324212807c82bb056c8d183bd028a05742618621093e1ea20aed1a30192056c0a2815d08b2057c011898482bf10943d4415da3460324212815b077a1bcc099811d028a057446387a882bb0514209800510b21fe40008e8f234603240ad86df023a0ef437981331fd1056e15380c1000a2164414806302b61c5c38589e112222eca0adc0c1000a216441487171a3e1254385869a82a71c4464f414d802a11641c5936f07f6122c8bd4143878625dc2a741118ace04420a0c77720e104ee04791a481cf26d45138a4501ce29e206fc2270661027e04f82f705f2259204fc33b124d00360099153029a027c5be813b16ee050451a838d0a662a9402f800d0492037c4e9822102861e4c41a862681bf05340a08a35071a2a94299805f0492037a0a0c13b0282123c0a6413b8276053660d8b7e828720a411087fb0286017a064c0150191050e0a18829121a2dec24a8d828287050c51a86170a662dfa0a1c143091e2dfa0a1c0130f5e08949268afd1052185c4868a9716f6274c2c090e082832ddc112801300be05045bf8a21061a2a9400288591052025a0a0c00100be2ddc0a18009029a03f452584f3028105365bb800d044a004c5df805e8287017c27b81418bee3904552413d891e017a09dc0191b05027e3868b808103020404f413981022f6204cc081013104de040837e826b0204753413381024342096c081261d04a6040928a824f020486b412381024ea2090c08126cd047e0409100823b31fc40891a4822302044d44103810204d429c91408043008400f40c98e1603240128d1c81931c5c0508d030c2a000408180090a9a0d0c3a2885f0e16032455a86c30dd1040e68191b1136e0302078c1171a4503960f780f08147184c05140ad810237ca000c0ad069e03940008a37171a39045538b8b006e123c5c280eb170d036612480d881f3106405040ad8e2202b2047c081011d0006077834f00022e3204dc027053e0c848ea809a81eb1bd401b83bf133103c69f7942e81db1204976406188d60182040d15b01021a12062c7110011020635980811a4500d601a86510c8e32a205dcc990c92326a01ac0351941020604086fb225616ac56240b9a34a237c5dc870d04e62ed2050c0bb018a02e405040c581722fa405dcafb0da244a457d40b995f602e400c858c81732d1405c8013002a178457d80bb169e2af4073824901be27aa05dcb450172180400980150bc21c343888b4b153e092405d8c71104e20c438387530c4d02ee009801515f6088406f89cc81732d1457d8a2f01721c4407588aa817328bc5a28afb01d6390455e40a18e222d1a04dc321094d016638d8008807b08846554025806e469400cc16d091e2fbc247868500324b8c05086f1089e0e44815939e80332c1c2ed8d31004a006401b803d0ade0ea402c91290da2101202cd12901761822012c025007b18248944025a23e0bb40b6851d091e04f200cc02502060062012d11f02da123c012842900532b0c33e4025891e176c0128ab71a6e1a12012d1790079006635a89a9003216dc0034019a23e001c927809b097604e2003c0070052006401286ad00b100961dc803709be302200cc6b5006e4e0c1dc801927060314128401980ee00640129439013e02cc05a85908053001c01483b9006e137c2c88c0901661a8c356832319fa447c60e826c805300dc65e40078dea4e0c35a8029017250dc18d81370d5616e4003822b028206ba003d3830d6a02e418d80290dea50dc09b85b50b72001c20240b9805202e472b80070bb616e420240b980521a1411983b927061ad415f83ad0d5a447c200809f875a1ab43518c2b286a25ea014c3b9013e176c88f802900b2) (ReplayFast.packedGroup 6 0x271428c805300fe041417b871d01e600dc5b0803d030a37e42d785b101fe062202dd319033e016c0298105138a46e407d82f7022e2d8401e893b042246d202dc11721aa2d8498c806900b501be1a28ceb028a04bc09881c30732062468491b480d3067c1a28ceb02f61c440b982211276051420d91b50622050202dc7111b8a33ca026c101030d001e000806902ce01348da8d230172001c5b083b90dea016c7b98287027605cc00ac5b107c6469400a884514ea0594367405b80d2059c0038b61009a46d4691811100de016c09d804502ca43540b98bd7225e433a037c3b90dea01ba02dc1690e22016a034cd2301720ee41d88287075e0c2c710800716c201348da85b10dea469400a813b14ea051c0b28173091a18ba026cd2301724bec003811107721bd4067829d14b21e3c58889770762198435786a3064601cc034804d039a075403b898f02464a7a03bc57d0941013658892fb009a207a034c661053a0ee4169808b0c660bfc03440739a4602e452c897702220ee437a807301163312039c0cb00df29d48d2406981a60242026c29d1b4a0c8c1dc83b1015e05fa003cd23000e013403e405b818246e202bc3b700de01e2028cd23008b0054016c19b2349006e90082bc801705b40a6816d0016068c0058ac908824e3c0058d79003600b42eb8085008a1b5c22f80510b1e074c9a740518036002c9c78ac1005a1bdc280811f0dfe03c429d810300ee0204034404580364e3c202402d9cae1012005c02d00ae05b40869295085e016c005877f0455002e280816d0036015c016805122760a2494a805b0bae046c07892131aa24a2400581750b4e02c402289cf0cda06240b880a101563e22005c02d023614040b6801b22760a2402d8d5124ea484c0058045031202840558ed31f0e064c7c1405b805a015c94a842f021a046c00d816d01e20e4c02d80b5016208ac4f680f680b703c40168057252a10bc028850100b617443c8810280b703c401b802d00ae4a54217801b0a0202240598ce10ba204da016c01b005a196c2ed402da276016c074805701e2046494a842f00e6493c01680e5043101ce0b691b500ae016c08c814b151603a428080730a724a6a039d295085e05b40788d9f203601dc0af81631afa00042468073022a0b445b6407382c201cc03f8f6f06ee220a02dc05b01e201a40748d5c80b74a5402bc5631979006e00d81a500ae2b544e3805b13e906960b6814c834735e464941a18ac6439a078ce4101e102ce059858e81e303c4720814d802a2d82033d3190312053400081a30342106c27b85af0dfe18042fa84fb104e47ac00a817701fa44b40b580670aba319c2bc830b06220cfc1c580c8834746942b28172834346942b190d4833f04848d2416195e605820cecba70b25044608891a4830f13d428b40ab830e02aa0cdc03716c1061e23f807f030d030606081010a310666388899a829311ac0a440a18c1a02820cbc6190141064e23d80a08323187c050418f80260d620c6c0132675062e009896a80eb1b3403a40a38026028a0adc01307a104c60098b04824b004c14040e581ca267a052c0130445015e17680a48073015c01c4109802617ea07fc4952369033e05c93be818f113448c4083882e0282027c131014101262418048802b348c8d280cf0b9200548da8001009e05cc04180c712564352063c0c7031e344441785b124361d14413912d234a216c56681090ae20634602404f802a46d400080c7031e3444413912d234a033c2e485650b46472c3148571009e435442d848510ca1004511404f809e46cc6bc4015802a031e8d280cf0142104c20c8c4c802b063c8d280cf0142005486a80c717c20492063d1a510621d545f091a5009e05ec3798a7519b6158c67280cf0b9205cc2928bd527ea345c5468a87076e0484143919b23fe47aa00ac001031e469406780a1002a466c07f810123d6031c1238121024a20c43ab924d029b425c0a24125a44a17bc0c440ffa3ca2b34061c5d310021a348fd40158a1a063c8d280cf0b92005406185d5104e44b4092818904aa2f842219055049203fa092c00120ee121442d8571236e3032067d1a50316348c0c990d5031e00040c88be102e6106c092801308d614a430085f510621d4c06785710d2e16a434082f1050209240a680ff9a2a33ca067c41b0bea20c43a98827225a18047e684f700261654338873710b615748da84870de60efc8f580ff031a056c25c8771184e1fc414280cf09dd049686a84f717c243540b98179024a1254300818883272fd40c8cd230002063c8cd819717c2064400d8ce508b205ec2098189071220c43ab8331065e42a434787110325064686a84f70321065e07e8d7921aa04040cad2d523d5064e2d78389104e20c491487570f3633ca0c8d0d502e6106c8f281790ba612542d78188831f348c8d280870b0e1614673822102f5062e22c8188821313dc55940b9a34a1a1405c81df263902e6090803707d204241dc8121011e00dc5b086f514ea062c05c919a82130ee4310838b276604248eb40b9844a02e20c5c121011e00dc2858f3d0e5d02e68da91eb21aa48d40b94047915a011a002c005017100f6002803c814b00140524083800a020a0a3c005028d06260028bda830f00141f34185800a1af20bdc00525b905e600281b482ef001452f4173800a)))) (q (q (ReplayFast.packedGroup 6 0x31c42f1870500c1005e32686450e22005c33e8ba0802f1c443268651004a2ebc322801727a20a1c92587ad23fa0e6458480230b6e0aac1938c691315005e32886570c9a196432287110bc2005c0128baf13ba4f440368287007e2c243ff886b00e9005e1a28249061a1b142f08b9f13ae354c12980591606153c09881070f761ebc3e280cf014a00e41cc925b043a0a1c14981c10bba1e742d68017109d00e64eb8b9f068a0c3403c805907ca2c0c2a78fc724b6031c064870f1ff200e477240599622263414e83e90d5a0f3a027c059005a02bc290401b8036013a009c013027d036600980e681ab004c72a40d380260832068cad1009d033e0099226819b004c9f540cb802647e204ec09d009d03260a8804e818f053c027408982ae013a040c159009d01e6009832c80e3004c198406180260d4202cc155009d00c601290f8805f016461f40078e22001a002c04f005e00b401e80711aca0184002850502aa055c386803080c3013c01e80711aca08e4030828b060600bc4ea80790362002c04080890ce640a43378a4e80f3013c016848117d501c6027802d00e2396c002407180c201e401740618e3200be01789b721cd00be834804f005e4c0404080611562492c3d9872300e201a46b28ba90ff62e82038c061172e01c400a4061809e0204087930105ee00bc10f924b0e221ecc4d28181057a305408e80c7070a0182063d24b0f661e5417b821f0e2243140348cb281871c4459d40c187724af205ec00d01b2017a04aca6d012902ee1dc819c812300b4290404381a2010c96a809081732eb4059c71b196502c68e38a56804f01bc21f4023804e008c00e81ad053e177200ac07b002900ce0198ab4800b162c00240af9ef20012055cb1d00090276916800481331b54002408b8da20012044c3030472408a042d1290009020e002816d18e502061c7800480ff184c64f407d800a05b409e407b82da0012008c01101a901e6386801880e706440508cb280c300140508197091e327a018c2390082143400f830300e63d2c76c80bd0062018439f867510560522039c2390082007c1819024803300148738019190e065c00290e70032321c01e913900e601e42098083180615a4720848f0a3e2b8c64684f30bed01e60028073001600f489c90e70032321c720848f15c6323406e8b55049201de41a838680e7001401e913904ce439c00c8c87108203e4039822501c6264c0568c0317e620c43ab92271c822b8a039c00521ce0064643884101f200f489c8b01000a00646438b9b072e062c6468495192101c62b1835d0b5501be3889308805f001401686f122521a842908e5b005e44e2034c48f000901960028067018a2b3c01e8a5b00b230fc00c848f00ca30d2033ce41000901960758c3a80c7004c07c80e080b734647c840578d8a1b1c02f4053861e0c3454e4035844a00d2028cc5d195e32944988cb8809f1bc4002403d81de0012016c005001644a436886a1005a03b401e404b80ca488a01ec005007a44a436881a1001619f427087ce808b18042a7403d800a44a40d086d100162fba010c303204e008481b4037a2721c3c3888b9301d62aa2017c10b000900b6002852300161bc489486d1179a006e0ab804e802b001489486d1009d001e112895e800b00143888007234a348c0ae8272800b0014003400f89ea1b1c32040079a46003c00d80152336469486a8711005e00dc854880116c21d5c0169097000e067c0bd80c101bd00b68d2803716922d82007c01b002a00240828fbb005a05140228177234a13d4363803716c200bc3fb880123fa4f1c3ab85af0b6206248da9065050e1ffc007816e805f46940228177009a0652007c03716c200b40a280151f76003c725402d8012001c028800d09ea04bc00a8fbb0036469401b8b61033e089c0b491e50186145a00dd0d5234a00dc5b0841b17c205ca00ac01b000e004c86a802f212e00f48da8001234a00b40b983bd002a092c96a91a523d6060c0b5829115a236e200ac48d234a00dc5b0841b008a05dc27a86f70ace47ac0b5801510c648fc04e403da34a00dc5b083bd000e00f2017c013003643540168173234a00dc5b0804502ee0ef40038105005e46d401ec12d092a019a017c03716c216c400091e302f900b68d2803716c201140bb84f5077a001c5318099022600040c191b523d616c40168105028a1b1c2bc816b1b9e36e41c58cf2805b060c000909702d64fec6dc81592395006e00d802d02f61c448d282f70aca00dc26a8b61007a425c02591b5127600ba025d1e3056d00be01b8b61019a12540c4837b00c60322016c02d025e006c110802f028a014c8da804b00f6469487490f1082612140638d1080a700bc00d86f300a60efc8d24053825e041424a818900ce1fec24e91a5104e1ee48fe806f00c633ca025c12f044200bc0a2828d05761e8c38f91e3114900be164801b80b6014c08b8b61018a01a4099812f0176106c03f8221008a05dc8d286c709ea006c02583b7062a01c48da81790b623a0c07e8827005e4d7c3208b2d2226015c43d860f19a233cc7ae834d1e6501c602d811716c2014c0628069026604bc05d841b234a006c110807f092a03d40c4828725a217d200dc22100fe106c441814500e246d424a818900ce17d4418875515ea006a038c28d00e101a6388805380b6) (q (ReplayFast.packedGroup 6 0x284388801f804a2e942c18ae4803b019c555401b802e004496a91568033492c3d987270bd5005e0058067000e006408080170036253438889468037005c00d8ab50e3a4b5405f401b8bc24b5401b4019800e025c003822510621d5c0384017800e16bc3008225004617dc12482250d9a143c06a8076800f001c87e8017004a00ea00bd20921f20014034801914f216bc00b8a5b01f2065c2e68069003229e400b8067144e1b3412485af032e319200cc711000d005e0038711002e01a403380d8802f01ec03480072272019c042867d17c2021c35192d518e63e3427180790102010c05d802728921c441a98942800f01a40088a3b000e26ac51e85af0c021fec413870700f6291402b80170bce019c0354011804a000a003c0311476001c87c8495147a18042d78a4500b21b14042807b01321a8c50d806b014a029c6188948800f28ec003888700ce43e403491e3147a0954035860120b641044fc8742800f29140188011000a28ec178800900b218040338a1b14f620d441c88290e6a2c6c0ad8a31145202b41dc8007278248e2001c01f0e1a000a003c3b9053a026c5034003807a43e4002801f018a007c00d8003000e007c388807b010a003404584f50bee2ea2001d0e7000a019c001803d047201a477a80850d3e0074181801f223e104c014801900ca13d4388800500ca290406989648033019c2b3812101a20f9400c8264803b006c00f4007803e001c00dc7110071001e0348007003600745d080670006086c06787ad0f7200745d480750032007c02c8b5b0f661ca40368baf119a000200dc007000a006c032801f00ce439c388807b00d2023c558896500ae2ea400c81010255006e046801a8007000c00f801d00561c345d0802113162ebc00f8059014216cc03d8a2b001a2d6c0be800080570074001801f0e1a1804010c06917510076388801e802301a451e4003807a000c87c4007807a43e2001c003003e019c003870d0031001e00183c321ce0214351808b00ce001c0478e1f04aa4b54008801d149e186c184401d810222b41fb89890b4900460ec84df00f6164a003c0ab21ce0214045806706060084008808101124e444df8006802300145278253003a00ac2258048800f02ac042808b00ce022412a800506060214045800700220192010c303010a022c033802c802304047d18f9f04b23e9a003c01f00ce00f40038011013e403a001c0ab21ce0214045806700060084296802d972a02048e54021810a1a74045801f206a00bc093802d0016001c12e810101123ec2001c0ab21ce0214045800305aa008481a802d04ba414c12c907d258a0db4523402d80ce0952010c03d010a022c03383e50a5a0ee45ca80810b56159c0234003810a1a7c045807b003e019c1818b95010202249c88003005e00b48e3866d11ca00042ee80b112aa008402d8006805f0c0c81a907d044a07ea016c30300ce00f41f283a1073e0eec02d80a906ce0042001c08501160c0c0338b952722199c01680c90112020403d8001005e471c0588bf7004200d4001402f803e00f481a870d012900b600284810885007e01e90f921ce00cc016803d00f60214045802f0606007c11c8041204e011401f804f01ae01fa017c005005e0214045807b006600b4027805f005a00cc03d80850116013c0268139061a0894309942900a1013e6308cb3195213d42fb404d800a0214045807b006600b41868065009a033408087b30e46013c0298c611966190c654405381160c34029805f8e362e92029c71b02122eb2027c68b09ea315c45a8c60809b265c4d28109133500ce002802d0066439c03d808500d202ac34e869f0436036c88f80650826033c3d987b50f2a1d14027805300be092409282fb001a01344b4405f80be01344cd404f8f6a1d14027871b00a7318402689a4809f2edc3038bac807f001461f8607187500ce873803f00d2011410f8032808b285c3038a0e806700b406787ad0f7200f404286bb061a01a434e803f00e600cc0278061008a30443038c14808b00b406787b30302007c0339301008a0af400c81211349013e12480b8807f01a4016803f008b1c6c98080d7175900fe5db8cb30b06285a019cbcf145610cc355869f02520122016c067006500a603d80290019006600c873c805301ec6b54019879a2cf200ac19700c5004649281b080170194002c069000a013c63b4005815e00140448090800b00540578019001600b4042851f17da148404c84270f9e02d405b91c7158600443ba867d010a026405b86a300320304002401b818633fa00cc067009e00642ca800b0b12000400d80691aca00641f2800b200619ac2a784ff09f200f43658027008a0894614870f00a5006e005802d010a1a84045801b0a410066027800b18ee439c0348019007e109c0144019a1ce01a40129157007a00dc00c407980d20224041406f8e1e2f8a02cc711002d00fe042802d25e500e60338ab0802f019c00b864d0c8a19f45584017807a1c4400b864d1482194491c8645004a28ec1a286c50bc201ac40a89ab00b201bc51481310f7e1c9c1c3402387c2033a00bc2490e22008c00b85af061a19443268645007e01e433e8038814b003427c800080f31b1403087bf0e4e17a201fc601002d00e61e18baf13ba2c4401f4023802e0c3436280cb044e1ecc3d687230f72) (ReplayFast.packedGroup 4 0x1c0018009001601a40068001033100160028c3a801b040400a4009800600040348152800701a4001800900022ea40008bad0e1e2f845c940038ce2000a004c00f002e00140048001000e01a45ac807b00ce106c0068aad09ea034c96a8960802f000400b80691725005e034800107b5003e00080691739000603380110036005c2f08aab0492000437a809d0a9e09547174001800a006c00480010022005c00c800f026a2e4429e807b00190006007801b002e004455582490bc2000496a807b174a09545c885890aea4162007c011000a005c00d8007003a00244af810100321b341248107019a1eb4002830d068a00242f08ba5010a01ec35180bd0286003c2d98b9e803b006c00b801d003600940338a6680370044388801f0036005c96a8996803f005c8ab401b8006001403280070202006400b80250e22019c57286cd0492033408387ad0a9e44b400087c30b6602140fc8ca48033000c00b80252246005c00d8025000e019c00c805505ee087c012924b0e221ecc4cb81810e3a0af46438be118150066002801900f6006c0338007002e00940328aab12be003427a80d30826012c241401980ce005c01280070142007c362805900420bdc5558249003100860508067004a005c003802115560924925926703190086003801700ce))) (q (ReplayFast.packedGroup 2 0x3e000803d0022000c059801100061c740048c8c801b004464f80a31965002600480690106021a005c03d0005000601e8000801300f4008806900060004004871100090026004800700060004033800b193e2bb407c830d187208940cb818f0f66004c6578723141e1bcc5f981271821002e38880028013) (q (ReplayFast.packedGroup 1 0xf4003800d00ce01f45f08aed09ea304420d80d325aa266a005c0110e3a002a004c05d00d200540048001001e004c0494015800201bc00740138e22) (ReplayFast.packedGroup 0 0x3d00020044001400180d200043888011001600240028c9f191a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38400 : (runProg 6 (evenMask 217) (s38400,get4 s38400 0) p38400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h87 h96 h99 h104 h108 h109 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7456 u104 104),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5291 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5736,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u20 Z2670 20),Z6350,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z268,(R Z4251 u127 127),(R Z7729 u108 108),Z268⟩,⟨(R u20 Z992 20),Z5415,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u99 Z1848 99),(R (R Z5837 u109 109) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6564 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z459,Z459⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5514 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2112 121),Z6028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6861 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z649 u109 109),Z5019,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u20 Z1403 20),(R (R Z5624 u96 96) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2426,Z6184,Z2426,Z2426⟩,⟨Z3458,Z7026,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7514,(R u65 Z28 65)⟩,⟨(R u20 Z877 20),Z5320,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1735,(R Z5762 u109 109),Z1735,Z1735⟩,⟨(R u20 Z2686 20),(R Z6396 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4356,(R Z7766 u116 116),(R u7 Z308 7)⟩,⟨(R Z1070 u87 87),(R Z5432 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1919 u109 109),Z5857,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2956 121),Z6628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,(R Z4731 u127 127),Z486,Z486⟩,⟨(R u121 Z1279 121),(R Z5559 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z6062,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z6896 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z685,(R Z5053 u127 127),Z685,Z685⟩,⟨Z1476,(R Z5640 u96 96),Z1476,Z1476⟩,⟨Z2484,(R Z6228 u116 116),Z2484,Z2484⟩,⟨Z3524,Z7097,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R Z7586 u116 116),(R u1 Z45 1)⟩,⟨Z917,(R Z5349 u96 96),Z917,Z917⟩,⟨Z1758,(R Z5788 u127 127),Z1758,Z1758⟩,⟨(R Z2770 u118 118),Z6448,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4432 u96 96),(R (R Z7851 u108 108) u116 116),(R u7 Z337 7)⟩,⟨Z1104,(R Z5456 u109 109),Z1104,Z1104⟩,⟨(R (R Z1971 u104 104) u118 118),Z5956,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6694 u108 108) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,Z4948,Z535,Z535⟩,⟨Z1338,(R Z5588 u96 96),Z1338,Z1338⟩,⟨Z2245,Z6106,Z2245,Z2245⟩,⟨Z3359,Z6933,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z5223,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R Z5662 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7203,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,Z7635,(R Z163 u12 12)⟩,⟨(R u20 Z975 20),(R Z5389 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5815 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2854,(R Z6516 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4467 u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5492,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5990,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z3088 64),Z6807,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4986 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1378,(R Z5608 u96 96),Z1378,Z1378⟩,⟨(R Z2321 u61 61),Z6148,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,Z6976,Z3417,Z3417⟩⟩,⟨⟨Z754,(R (R Z5246 u96 96) u127 127),Z754,Z754⟩,⟨Z1591,Z5696,Z1591,Z1591⟩,⟨Z2613,Z6312,Z2613,Z2613⟩,⟨Z3661,Z7322,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R Z7488 u116 116),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z5300,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5741,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2674,Z6360,Z2674,Z2674⟩⟩,⟨⟨Z289,Z4291,(R Z7737 u108 108),Z289⟩,⟨Z1025,Z5419,Z1025,Z1025⟩,⟨Z1876,Z5843,Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6582 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4647 u109 109) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5518 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z6883 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z653,(R Z5028 u127 127),Z653,Z653⟩,⟨(R u20 Z1412 20),(R (R Z5628 u96 96) u109 109),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6194,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3472,(R Z7036 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7521,(R u65 Z32 65)⟩,⟨Z895,(R Z5327 u96 96),Z895,Z895⟩,⟨Z1741,Z5771,Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6408,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4372 u96 96),(R Z7791 u108 108),(R u7 Z316 7)⟩,⟨(R Z1075 u87 87),(R Z5436 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z1923 u109 109),(R Z5861 u127 127),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4924 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1302,(R (R Z5565 u109 109) u127 127),Z1302,Z1302⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨Z695,Z5194,Z695,Z695⟩,⟨Z1487,(R Z5644 u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6238,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3534,Z7127,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R Z7592 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),Z5356,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1762,Z5796,Z1762,Z1762⟩,⟨Z2827,Z6460,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),(R Z4441 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z5463 u127 127),Z1110,Z1110⟩,⟨(R (R Z1976 u104 104) u118 118),Z5964,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),Z6708,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4955,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1347,(R Z5594 u96 96),Z1347,Z1347⟩,⟨Z2253,Z6114,Z2253,Z2253⟩,⟨Z3376,(R Z6944 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z5670,Z1557,Z1557⟩,⟨Z2560,(R Z6280 u108 108),Z2560,Z2560⟩,⟨Z3595,Z7227,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z7643,Z194⟩,⟨(R u20 Z979 20),Z5401,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5821 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2874 u87 87),Z6532,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u65 Z415 65),Z4487,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5998,Z2052,Z2052⟩,⟨(R Z3095 u58 58),Z6817,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z606,(R (R Z4990 u96 96) u127 127),Z606,Z606⟩,⟨Z1388,(R Z5612 u96 96),Z1388,Z1388⟩,⟨(R u126 Z2391 126),(R Z6156 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R Z6990 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z779 u12 12),Z5256,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5701 u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R Z2637 u35 35),Z6326,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3675,(R Z7358 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7500,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5308,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5746 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨Z295,Z4313,(R Z7746 u116 116),Z295⟩,⟨Z1044,Z5424,Z1044,Z1044⟩,⟨Z1888,(R Z5849 u127 127),Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4672 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R Z5531 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6044,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6887,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z673 u30 30),Z5040,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u76 Z1436 76),(R Z5632 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2452 u127 127),Z6202,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,(R Z7066 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z7535 u108 108),(R u1 Z36 1)⟩,⟨Z908,(R Z5341 u96 96),Z908,Z908⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R Z2745 u61 61),Z6428,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4408,(R (R Z7813 u108 108) u116 116),(R u71 Z322 71)⟩,⟨Z1082,(R Z5440 u96 96),Z1082,Z1082⟩,⟨Z1931,Z5866,Z1931,Z1931⟩,⟨(R u121 Z2964 121),(R Z6678 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4930,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5579,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u99 Z2230 99),Z6090,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3328,Z6907,Z3328,Z3328⟩⟩,⟨⟨Z702,Z5205,Z702,Z702⟩,⟨Z1497,(R Z5648 u96 96),Z1497,Z1497⟩,⟨(R u57 Z2512 57),Z6246,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7143 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7596,(R u65 Z69 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5371,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u99 Z1793 99),(R Z5801 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2836,(R Z6478 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),(R Z4448 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,Z5479,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z5972,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6719,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4968,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1363,(R Z5598 u96 96),Z1363,Z1363⟩,⟨(R Z2264 u12 12),Z6122,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3384,(R Z6955 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z5237 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1566,(R Z5679 u127 127),Z1566,Z1566⟩,⟨(R Z2584 u58 58),Z6294,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,Z7294,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4072 u96 96),Z7688,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z983 20),(R Z5407 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1831,(R Z5829 u109 109),Z1831,Z1831⟩,⟨Z2878,Z6546,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5504,Z1182,Z1182⟩,⟨Z2056,(R Z6012 u104 104),Z2056,Z2056⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6838,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z620,Z5000,Z620,Z620⟩,⟨Z1392,(R (R Z5616 u96 96) u127 127),Z1392,Z1392⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3441,(R Z6996 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z788,Z5268,Z788,Z788⟩,⟨(R u64 Z1613 64),(R Z5707 u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u99 Z2655 99),(R Z6334 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3691,Z7369,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7507 u104 104),(R u65 Z20 65)⟩,⟨Z859,(R Z5312 u127 127),Z859,Z859⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,⟨(R u20 Z2682 20),(R Z6384 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4328,(R (R Z7761 u104 104) u116 116),(R u7 Z302 7)⟩,⟨Z1054,Z5428,Z1054,Z1054⟩,⟨Z1897,Z5853,Z1897,Z1897⟩,⟨(R u121 Z2952 121),(R Z6610 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4707 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),(R Z5550 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6052,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6891,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z679,Z5049,Z679,Z679⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5636 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,(R Z6218 u108 108),Z2461,Z2461⟩,⟨Z3517,(R Z7078 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3792,(R Z7566 u116 116),(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R Z5345 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,⟨Z2764,(R Z6436 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4427 u96 96),(R Z7842 u116 116),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5447,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5870 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6686 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4935,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1328,(R Z5583 u127 127),Z1328,Z1328⟩,⟨(R u99 Z2235 99),Z6098,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5209 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1535 126),(R (R Z5652 u96 96) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),Z6256,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7179,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R Z7627 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),Z5380,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 Z1799 99),Z5809,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2843,Z6492,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z366 71),(R Z4456 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u118 118),(R Z5484 u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5980,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3059 121),Z6795,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4978 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1372,(R Z5603 u96 96),Z1372,Z1372⟩,⟨Z2310,Z6134,Z2310,Z2310⟩,⟨Z3390,Z6961,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z5242 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,Z5691,Z1574,Z1574⟩,⟨(R (R Z2607 u116 116) u118 118),Z6302,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,(R Z7305 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4204 u96 96),Z7696,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z987 20),(R Z5411 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1835,(R Z5833 u109 109),Z1835,Z1835⟩,⟨(R u64 Z2895 64),(R Z6554 u108 108),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4587 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1195 20),(R Z5508 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2095 57),Z6020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),(R Z6846 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z631,Z5010,Z631,Z631⟩,⟨(R u20 Z1396 20),(R Z5620 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2413,Z6176,Z2413,Z2413⟩,⟨Z3449,Z7003,Z3449,Z3449⟩⟩,⟨⟨Z799,Z5280,Z799,Z799⟩,⟨Z1623,(R Z5730 u109 109),Z1623,Z1623⟩,⟨(R Z2661 u116 116),(R Z6342 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,Z7414,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z7457 u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5737 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6352,Z2671,Z2671⟩⟩,⟨⟨Z269,Z4256,(R Z7732 u116 116),Z269⟩,⟨(R u20 Z994 20),(R Z5416 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5838,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6568,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4624 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z5515 u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2117 121),Z6030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),(R (R Z6874 u104 104) u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z650 u109 109),(R Z5020 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u20 Z1405 20),(R (R Z5625 u96 96) u109 109),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2427,Z6186,Z2427,Z2427⟩,⟨Z3469,(R (R Z7029 u104 104) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7517 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z878 20),Z5324,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1738,(R Z5766 u109 109),Z1738,Z1738⟩,⟨Z2687,Z6398,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z309 7),Z4364,(R Z7768 u116 116),(R u7 Z309 7)⟩,⟨(R Z1072 u87 87),(R Z5433 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1920,Z5858,Z1920,Z1920⟩,⟨(R u121 Z2957 121),(R Z6654 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z4732 u127 127),Z491,Z491⟩,⟨(R u121 Z1280 121),(R Z5562 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u108 108),Z6068,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R Z6897 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z689,Z5054,Z689,Z689⟩,⟨Z1481,(R Z5641 u96 96),Z1481,Z1481⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6232,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3527,(R Z7105 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z7588,(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R Z5350 u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1759,(R Z5793 u109 109),Z1759,Z1759⟩,⟨Z2771,Z6452,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z338 7),(R Z4435 u96 96),(R Z7852 u116 116),(R u7 Z338 7)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R (R Z1973 u104 104) u118 118),Z5958,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),(R Z6700 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,(R Z4951 u127 127),Z538,Z538⟩,⟨Z1339,(R Z5589 u96 96),Z1339,Z1339⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z5224,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z6274 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7204,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3866,(R Z7638 u104 104),(R u76 Z182 76)⟩,⟨(R u20 Z976 20),(R Z5395 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5816 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2857,(R Z6520 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4468 u96 96) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5493 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5992,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3089 64),Z6808,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4987 u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1379,(R (R Z5609 u96 96) u109 109),Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z6150 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,(R Z6978 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z758,Z5248,Z758,Z758⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5697 u127 127),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2620,Z6314,Z2620,Z2620⟩,⟨Z3663,Z7332,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7490,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5742 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u20 Z2675 20),Z6362,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z292,Z4303,(R Z7739 u116 116),Z292⟩,⟨Z1027,Z5420,Z1027,Z1027⟩,⟨Z1877,Z5844,Z1877,Z1877⟩,⟨(R u57 Z2945 57),(R Z6584 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4648 u109 109) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1235,(R Z5519 u96 96),Z1235,Z1235⟩,⟨(R Z2131 u109 109),Z6038,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6884,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z654,(R Z5029 u109 109),Z654,Z654⟩,⟨(R u76 Z1423 76),(R (R Z5629 u96 96) u109 109),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2449 u109 109),Z6196,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3475,Z7055,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7522,(R u65 Z33 65)⟩,⟨Z897,Z5336,Z897,Z897⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z6410,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4380,(R (R Z7792 u108 108) u116 116),(R u7 Z317 7)⟩,⟨Z1076,(R Z5437 u96 96),Z1076,Z1076⟩,⟨Z1924,(R Z5862 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6668 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4925,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5566,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,(R Z6082 u104 104),Z2196,Z2196⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩,⟨⟨Z699,(R Z5195 u96 96),Z699,Z699⟩,⟨Z1490,(R Z5645 u96 96),Z1490,Z1490⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6240,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3550,(R Z7133 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7593 u108 108),(R u65 Z66 65)⟩,⟨Z943,Z5357,Z943,Z943⟩,⟨Z1763,Z5798,Z1763,Z1763⟩,⟨Z2828,Z6472,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z342 7),(R Z4443 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,Z5466,Z1113,Z1113⟩,⟨Z1977,Z5966,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z6712 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4964,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1349,(R Z5595 u96 96),Z1349,Z1349⟩,⟨Z2254,Z6116,Z2254,Z2254⟩,⟨Z3378,Z6948,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z5234 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R Z5672 u109 109),Z1558,Z1558⟩,⟨Z2576,Z6284,Z2576,Z2576⟩,⟨Z3596,Z7256,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3922 u96 96),Z7646,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),(R Z5402 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1818,(R (R Z5822 u109 109) u127 127),Z1818,Z1818⟩,⟨(R (R Z2875 u87 87) u127 127),Z6534,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5501,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6006,Z2053,Z2053⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6829,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z609,Z4991,Z609,Z609⟩,⟨Z1389,(R Z5613 u96 96),Z1389,Z1389⟩,⟨(R u126 Z2393 126),Z6158,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,Z6992,Z3427,Z3427⟩⟩,⟨⟨(R Z780 u12 12),(R Z5257 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5704 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2638 u35 35),Z6328,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3677,(R Z7360 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,Z7502,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5309 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u20 Z2679 20),Z6378,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z296,Z4316,Z7747,Z296⟩,⟨Z1046,Z5425,Z1046,Z1046⟩,⟨Z1893,Z5850,Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z6596 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4676,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R Z5534 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6046,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6888,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5041 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5633 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6212,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3509,Z7067,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,Z7536,(R u1 Z37 1)⟩,⟨Z909,(R Z5342 u96 96),Z909,Z909⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨Z2757,(R Z6430 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R Z7817 u116 116),(R u71 Z324 71)⟩,⟨Z1088,(R Z5441 u96 96),Z1088,Z1088⟩,⟨Z1937,(R Z5867 u127 127),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6680 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4931,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1316,(R Z5580 u127 127),Z1316,Z1316⟩,⟨(R u99 Z2232 99),Z6092,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3337,Z6909,Z3337,Z3337⟩⟩,⟨⟨Z703,Z5206,Z703,Z703⟩,⟨Z1498,(R (R Z5649 u96 96) u127 127),Z1498,Z1498⟩,⟨(R u57 Z2518 57),Z6248,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7158 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R Z7603 u116 116),(R u65 Z70 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5372 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1794 99),Z5804,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2837,(R Z6480 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z362 71),(R Z4451 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),(R Z5480 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z6729 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4971 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1364,(R Z5599 u96 96),Z1364,Z1364⟩,⟨(R Z2266 u12 12),Z6124,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3385,(R Z6957 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z5238 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1568,(R Z5680 u109 109),Z1568,Z1568⟩,⟨(R (R Z2585 u54 54) u58 58),Z6296,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R Z7692 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z984 20),Z5408,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1832,(R Z5830 u109 109),Z1832,Z1832⟩,⟨Z2884,Z6548,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z427 65),Z4556,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1187 20),(R Z5505 u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,(R Z6014 u108 108),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6840,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z621,Z5002,Z621,Z621⟩,⟨Z1393,(R (R Z5617 u96 96) u109 109),Z1393,Z1393⟩,⟨Z2402,Z6170,Z2402,Z2402⟩,⟨Z3443,(R Z6997 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z791 76),Z5275,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1614,Z5715,Z1614,Z1614⟩,⟨(R u99 Z2656 99),(R Z6336 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3692,Z7400,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7508 u108 108),(R u65 Z21 65)⟩,⟨Z864,(R Z5314 u96 96),Z864,Z864⟩,⟨Z1729,Z5755,Z1729,Z1729⟩,⟨Z2683,(R Z6386 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z303 7),Z4331,(R Z7762 u104 104),(R u7 Z303 7)⟩,⟨Z1056,Z5429,Z1056,Z1056⟩,⟨Z1898,Z5854,Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z6614 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4716,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1274 121),(R Z5551 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6054,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6892,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z680,(R Z5050 u127 127),Z680,Z680⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5637 u96 96) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),(R Z6220 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3519,(R Z7080 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z7568,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z5346 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5782 u127 127),Z1755,Z1755⟩,⟨(R Z2766 u118 118),Z6438,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z334,(R Z4428 u96 96),(R (R (R Z7844 u104 104) u108 108) u116 116),Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z5452,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1955,(R Z5871 u127 127),Z1955,Z1955⟩,⟨Z3018,(R Z6688 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z529 76),(R Z4936 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1331,Z5584,Z1331,Z1331⟩,⟨(R Z2238 u108 108),Z6100,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z5220,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1536 126),(R Z5655 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),Z6258,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7185,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R Z7632 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z972 20),(R Z5381 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u99 Z1802 99),(R Z5810 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2850,Z6496,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4459 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R Z5486 u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),Z5982,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),Z6796,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4981 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1373,(R Z5605 u96 96),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z6136,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R Z5243 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,(R Z5692 u127 127),Z1577,Z1577⟩,⟨(R (R Z2608 u116 116) u118 118),Z6304,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3635,Z7306,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z247,(R Z4221 u109 109),Z7697,Z247⟩,⟨(R u20 Z988 20),Z5412,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1836,(R (R Z5834 u109 109) u127 127),Z1836,Z1836⟩,⟨Z2897,Z6558,Z2897,Z2897⟩⟩,⟨⟨Z436,Z4596,Z436,Z436⟩,⟨(R u20 Z1200 20),(R Z5509 u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2097 57),(R Z6022 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),(R Z6854 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z637,Z5012,Z637,Z637⟩,⟨Z1398,(R Z5621 u96 96),Z1398,Z1398⟩,⟨Z2417,Z6178,Z2417,Z2417⟩,⟨Z3451,(R Z7014 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z802 76),Z5282,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u64 Z1626 64),(R (R Z5731 u109 109) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2667,(R Z6344 u116 116),Z2667,Z2667⟩,⟨Z3710,Z7434,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,Z7458,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6354,Z2672,Z2672⟩⟩,⟨⟨Z270,(R Z4263 u96 96),Z7735,Z270⟩,⟨(R u20 Z996 20),(R Z5417 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6572,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4636 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5516 u96 96),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z6032,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),(R (R Z6876 u104 104) u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z651 u109 109),Z5022,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1407,(R (R Z5626 u96 96) u109 109),Z1407,Z1407⟩,⟨Z2432,Z6188,Z2432,Z2432⟩,⟨Z3470,(R Z7030 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7518 u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z879 20),Z5325,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1739,(R (R Z5767 u109 109) u127 127),Z1739,Z1739⟩,⟨Z2719,Z6400,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),(R Z4368 u127 127),(R (R Z7787 u104 104) u108 108),(R u7 Z314 7)⟩,⟨(R Z1073 u87 87),(R Z5434 u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z1921 u109 109),(R Z5859 u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2958 121),(R Z6656 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨Z1282,(R Z5563 u109 109),Z1282,Z1282⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩,⟨⟨Z692,(R Z5055 u127 127),Z692,Z692⟩,⟨Z1484,(R (R Z5642 u96 96) u127 127),Z1484,Z1484⟩,⟨(R (R Z2503 u108 108) u128 128),Z6234,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3531,Z7119,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,Z7589,(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R (R Z5351 u96 96) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1760,(R Z5794 u109 109),Z1760,Z1760⟩,⟨Z2825,Z6454,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4439 u96 96) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,Z5459,Z1107,Z1107⟩,⟨(R (R Z1974 u104 104) u118 118),Z5960,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R Z6702 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z545 u67 67),Z4952,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1341,(R Z5592 u96 96),Z1341,Z1341⟩,⟨Z2248,Z6110,Z2248,Z2248⟩,⟨Z3373,Z6938,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z5226,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5665,Z1554,Z1554⟩,⟨(R u121 Z2551 121),(R Z6276 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7217,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3868,(R Z7639 u108 108),(R u76 Z185 76)⟩,⟨(R u20 Z977 20),(R (R Z5396 u109 109) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5819 u109 109),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2863,Z6524,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),Z4472,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R Z5498 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5994,Z2041,Z2041⟩,⟨(R u64 Z3090 64),Z6809,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4988 u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1381,(R Z5610 u96 96),Z1381,Z1381⟩,⟨(R u126 Z2388 126),(R Z6152 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z761,Z5249,Z761,Z761⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5699,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R Z2634 u35 35),Z6316,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3666,Z7334,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7491,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z5305,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5744,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u20 Z2676 20),Z6366,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z293,Z4308,Z7742,Z293⟩,⟨Z1032,Z5422,Z1032,Z1032⟩,⟨Z1879,(R Z5846 u127 127),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6586 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4668,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R (R Z5520 u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6885,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z657,(R (R Z5035 u109 109) u127 127),Z657,Z657⟩,⟨Z1424,(R (R Z5630 u96 96) u109 109),Z1424,Z1424⟩,⟨(R (R Z2450 u109 109) u127 127),Z6198,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3780,(R Z7529 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z899,(R Z5339 u127 127),Z899,Z899⟩,⟨Z1744,(R Z5773 u127 127),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z6412,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4392 u109 109),(R (R Z7808 u104 104) u108 108),(R u71 Z318 71)⟩,⟨Z1077,(R Z5438 u96 96),Z1077,Z1077⟩,⟨Z1925,Z5864,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4928,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5571 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2210 u35 35),(R Z6084 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3324,Z6905,Z3324,Z3324⟩⟩,⟨⟨Z700,(R Z5200 u109 109),Z700,Z700⟩,⟨Z1495,(R (R Z5646 u96 96) u127 127),Z1495,Z1495⟩,⟨Z2507,Z6242,Z2507,Z2507⟩,⟨Z3563,Z7136,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7594,(R u65 Z67 65)⟩,⟨Z958,Z5361,Z958,Z958⟩,⟨Z1764,Z5799,Z1764,Z1764⟩,⟨Z2830,(R Z6474 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R Z4444 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5471,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5968,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z6713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4965 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1355,(R Z5596 u96 96),Z1355,Z1355⟩,⟨Z2256,Z6118,Z2256,Z2256⟩,⟨Z3380,Z6949,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R Z5235 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z5673,Z1560,Z1560⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6288 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3609,Z7262,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4064,(R Z7650 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z981 20),Z5405,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1829,(R Z5826 u109 109),Z1829,Z1829⟩,⟨(R (R Z2876 u87 87) u127 127),Z6536,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4524 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5502 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨(R (R Z3120 u108 108) u128 128),Z6830,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z615,Z4995,Z615,Z615⟩,⟨Z1390,(R Z5614 u96 96),Z1390,Z1390⟩,⟨(R u126 Z2394 126),Z6160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,Z6993,Z3428,Z3428⟩⟩,⟨⟨(R Z783 u12 12),Z5266,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1611,Z5705,Z1611,Z1611⟩,⟨(R u99 Z2651 99),(R Z6330 u104 104),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3689,Z7364,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,Z7503,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5751 u127 127),Z1723,Z1723⟩,⟨Z2680,Z6380,Z2680,Z2680⟩⟩,⟨⟨Z297,(R Z4319 u96 96),(R Z7754 u104 104),Z297⟩,⟨Z1047,Z5426,Z1047,Z1047⟩,⟨Z1894,(R Z5851 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6600,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4688,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1268 121),Z5540,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6048,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6889,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5045,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,(R Z5634 u96 96),Z1447,Z1447⟩,⟨Z2454,(R Z6214 u104 104),Z2454,Z2454⟩,⟨Z3512,Z7069,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R Z7537 u116 116),(R u1 Z38 1)⟩,⟨Z910,(R Z5343 u96 96),Z910,Z910⟩,⟨Z1752,(R Z5778 u127 127),Z1752,Z1752⟩,⟨Z2758,(R Z6432 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),(R Z4420 u127 127),(R Z7834 u104 104),(R u71 Z326 71)⟩,⟨(R Z1097 u30 30),(R (R Z5442 u96 96) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5868 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6682 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4932,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1322,Z5581,Z1322,Z1322⟩,⟨(R u99 Z2233 99),(R Z6094 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨Z704,(R Z5207 u127 127),Z704,Z704⟩,⟨Z1499,(R Z5650 u96 96),Z1499,Z1499⟩,⟨(R u121 Z2535 121),Z6252,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R Z7172 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R Z7610 u116 116),(R u65 Z71 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5373,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u99 Z1796 99),Z5805,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2839,Z6484,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z363 71),(R Z4453 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),(R Z5481 u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6770,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4973,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1367,(R Z5601 u96 96),Z1367,Z1367⟩,⟨(R Z2267 u12 12),Z6128,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3386,Z6958,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z5240 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1571,(R (R Z5686 u109 109) u127 127),Z1571,Z1571⟩,⟨(R (R Z2586 u54 54) u58 58),Z6298,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4119 u127 127),Z7694,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z985 20),Z5409,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1833,(R (R Z5831 u109 109) u127 127),Z1833,Z1833⟩,⟨(R u64 Z2887 64),(R Z6550 u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4564,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5506,Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R Z6016 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6842,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z623,Z5005,Z623,Z623⟩,⟨Z1394,(R Z5618 u96 96),Z1394,Z1394⟩,⟨Z2404,Z6172,Z2404,Z2404⟩,⟨Z3445,(R Z6999 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z795 76),(R Z5276 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u64 Z1615 64),(R Z5716 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u99 Z2658 99),Z6338,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3696,Z7402,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R Z7510 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z866 20),Z5316,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1730,Z5758,Z1730,Z1730⟩,⟨(R u20 Z2684 20),Z6390,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4340 u109 109),(R (R Z7764 u108 108) u116 116),(R u7 Z304 7)⟩,⟨Z1058,(R Z5430 u127 127),Z1058,Z1058⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,⟨(R u121 Z2954 121),Z6620,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z483,Z4724,Z483,Z483⟩,⟨(R u121 Z1276 121),Z5552,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6893,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z683,Z5051,Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5638 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z6224,Z2463,Z2463⟩,⟨Z3521,Z7081,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7578,(R u1 Z42 1)⟩,⟨(R Z914 u84 84),(R Z5347 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨(R Z2767 u118 118),Z6440,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4429 u96 96),(R Z7847 u104 104),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5453 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,(R Z5872 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z6690 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z531,(R Z4939 u96 96),Z531,Z531⟩,⟨Z1336,(R Z5585 u127 127),Z1336,Z1336⟩,⟨Z2243,Z6102,Z2243,Z2243⟩,⟨Z3353,(R Z6928 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R Z5221 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5657,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),Z6260,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z7187,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7633,Z141⟩,⟨(R u20 Z973 20),Z5383,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 Z1805 99),(R Z5813 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2851,Z6500,Z2851,Z2851⟩⟩,⟨⟨(R Z386 u104 104),(R Z4463 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1132 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),(R Z6804 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4983 u96 96) u109 109),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1375,(R Z5606 u96 96),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6138,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z6963,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R Z5244 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1578,Z5693,Z1578,Z1578⟩,⟨(R Z2611 u118 118),Z6308,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3637,Z7308,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z259,(R Z4224 u109 109),(R Z7703 u116 116),Z259⟩,⟨(R u20 Z989 20),Z5413,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1837,(R Z5835 u109 109),Z1837,Z1837⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6560,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4600,Z440,Z440⟩,⟨Z1206,(R Z5512 u96 96),Z1206,Z1206⟩,⟨(R u57 Z2100 57),(R Z6024 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R Z6858 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z646,Z5014,Z646,Z646⟩,⟨(R u20 Z1399 20),(R Z5622 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2423,Z6180,Z2423,Z2423⟩,⟨Z3454,(R Z7022 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z808 u96 96),(R Z5288 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨Z2668,Z6346,Z2668,Z2668⟩,⟨Z3712,Z7444,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R (R Z7484 u108 108) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5297 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),Z5740,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2673 20),Z6356,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z271,(R Z4264 u96 96),(R Z7736 u104 104),Z271⟩,⟨Z1023,(R Z5418 u96 96),Z1023,Z1023⟩,⟨Z1873,(R Z5842 u127 127),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6580,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4644 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5517 u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z6034,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),(R (R Z6879 u108 108) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨(R u20 Z1409 20),(R (R Z5627 u96 96) u109 109),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2434,Z6192,Z2434,Z2434⟩,⟨Z3471,(R (R Z7032 u108 108) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7520 u116 116),(R u65 Z31 65)⟩,⟨Z882,(R Z5326 u127 127),Z882,Z882⟩,⟨Z1740,Z5768,Z1740,Z1740⟩,⟨Z2735,Z6404,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),(R Z4371 u96 96),(R Z7788 u104 104),(R u7 Z315 7)⟩,⟨Z1074,(R (R Z5435 u96 96) u109 109),Z1074,Z1074⟩,⟨(R Z1922 u109 109),Z5860,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u121 Z2959 121),(R Z6660 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4922,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,(R Z5564 u109 109),Z1288,Z1288⟩,⟨(R Z2188 u108 108),Z6078,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z6899 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z693,(R Z5056 u127 127),Z693,Z693⟩,⟨Z1485,(R Z5643 u96 96),Z1485,Z1485⟩,⟨(R (R Z2504 u104 104) u128 128),Z6236,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3533,(R Z7126 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7591,(R u65 Z64 65)⟩,⟨(R u20 Z924 20),Z5353,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1761,(R (R Z5795 u109 109) u127 127),Z1761,Z1761⟩,⟨Z2826,Z6456,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4440 u96 96) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R Z1975 u118 118),Z5962,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3030 57),(R Z6704 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4953 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1346,(R Z5593 u96 96),Z1346,Z1346⟩,⟨Z2250,Z6112,Z2250,Z2250⟩,⟨Z3375,(R Z6942 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z5227 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,Z5666,Z1555,Z1555⟩,⟨Z2556,(R Z6278 u108 108),Z2556,Z2556⟩,⟨Z3593,Z7218,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3875,(R Z7641 u116 116),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z978 20),Z5397,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5820 u109 109),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6528 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4485,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),Z5499,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,Z5996,Z2044,Z2044⟩,⟨Z3091,(R Z6816 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z599,(R Z4989 u96 96),Z599,Z599⟩,⟨Z1384,(R Z5611 u96 96),Z1384,Z1384⟩,⟨(R u126 Z2390 126),(R Z6154 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z6988 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z774,(R Z5250 u109 109),Z774,Z774⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5700,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2635,Z6318,Z2635,Z2635⟩,⟨Z3670,Z7353,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z7499 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6368,Z2677,Z2677⟩⟩,⟨⟨Z294,(R Z4311 u127 127),(R Z7743 u104 104),Z294⟩,⟨Z1038,(R Z5423 u109 109),Z1038,Z1038⟩,⟨Z1885,Z5848,Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6588 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,(R Z4671 u127 127),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5524 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6886,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨(R u76 Z1430 76),(R (R (R Z5631 u96 96) u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6200,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,(R Z7064 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7531,Z35⟩,⟨Z907,(R Z5340 u96 96),Z907,Z907⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z6416,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4396,(R (R Z7810 u104 104) u116 116),(R u71 Z320 71)⟩,⟨Z1079,(R Z5439 u96 96),Z1079,Z1079⟩,⟨Z1928,(R Z5865 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4929 u109 109),Z519,Z519⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5576 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2226 99),(R Z6086 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z701,Z5201,Z701,Z701⟩,⟨Z1496,(R Z5647 u96 96),Z1496,Z1496⟩,⟨(R u57 Z2509 57),Z6244,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7139,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R Z7595 u116 116),(R u65 Z68 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5362 u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u99 Z1792 99),Z5800,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2833,(R Z6476 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z344 7),(R Z4447 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1116,(R Z5472 u127 127),Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z5970,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6717,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4966 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1358,(R (R Z5597 u96 96) u127 127),Z1358,Z1358⟩,⟨Z2259,Z6120,Z2259,Z2259⟩,⟨Z3382,Z6950,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z5236 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1564,Z5678,Z1564,Z1564⟩,⟨(R (R Z2582 u54 54) u58 58),Z6292,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,(R Z7292 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4071 u96 96),Z7651,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),Z5406,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1830,(R (R Z5827 u109 109) u127 127),Z1830,Z1830⟩,⟨(R (R Z2877 u87 87) u127 127),Z6538,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5503,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z6010 u104 104),Z2055,Z2055⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6837 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z618,Z4996,Z618,Z618⟩,⟨Z1391,(R Z5615 u96 96),Z1391,Z1391⟩,⟨(R Z2396 u109 109),(R Z6162 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3430,Z6995,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z785 76),(R Z5267 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1612,(R Z5706 u127 127),Z1612,Z1612⟩,⟨Z2652,(R Z6332 u104 104),Z2652,Z2652⟩,⟨Z3690,Z7367,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7504,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5311 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5752 u127 127),Z1724,Z1724⟩,⟨(R u20 Z2681 20),(R Z6382 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z298,(R Z4320 u96 96),(R Z7757 u116 116),Z298⟩,⟨Z1049,Z5427,Z1049,Z1049⟩,⟨Z1895,(R Z5852 u127 127),Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6608,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4704,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),Z5545,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6050,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6890,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R Z5635 u96 96),Z1461,Z1461⟩,⟨Z2459,(R Z6216 u104 104),Z2459,Z2459⟩,⟨Z3515,Z7073,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7564 u116 116),(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R (R Z5344 u96 96) u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,Z5780,Z1753,Z1753⟩,⟨Z2761,(R Z6434 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R Z4421 u96 96),(R Z7837 u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5444,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5869,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6684 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4934,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1325,Z5582,Z1325,Z1325⟩,⟨Z2234,(R Z6096 u116 116),Z2234,Z2234⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨Z705,Z5208,Z705,Z705⟩,⟨(R u126 Z1533 126),(R (R Z5651 u96 96) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2538 121),Z6254,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3570,Z7178,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7619 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u67 67) u87 87),Z5375,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u99 Z1797 99),(R Z5806 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2842,(R Z6488 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z365 71),(R Z4455 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),(R Z5483 u109 109),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z5978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),Z6793,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4975,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1369,(R Z5602 u96 96),Z1369,Z1369⟩,⟨(R Z2268 u12 12),Z6130,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,Z6959,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z5241 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1572,Z5687,Z1572,Z1572⟩,⟨Z2596,Z6300,Z2596,Z2596⟩,⟨Z3632,(R Z7303 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4203 u96 96),(R Z7695 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z986 20),Z5410,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1834,(R Z5832 u109 109),Z1834,Z1834⟩,⟨Z2888,(R Z6552 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1193 20),(R Z5507 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6843 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,Z5008,Z625,Z625⟩,⟨Z1395,(R Z5619 u96 96),Z1395,Z1395⟩,⟨Z2407,Z6174,Z2407,Z2407⟩,⟨Z3446,Z7000,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z797 76),(R Z5277 u109 109),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u64 Z1616 64),(R Z5725 u109 109),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u99 Z2659 99),Z6340,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3707,Z7413,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,Z7512,(R u65 Z23 65)⟩,⟨(R u20 Z875 20),(R Z5319 u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨(R u20 Z2685 20),Z6392,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z305 7),Z4343,(R Z7765 u108 108),(R u7 Z305 7)⟩,⟨Z1067,(R Z5431 u96 96),Z1067,Z1067⟩,⟨Z1903,(R Z5856 u127 127),Z1903,Z1903⟩,⟨(R u121 Z2955 121),(R Z6622 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,(R Z4728 u127 127),Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5558 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),Z6060,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨Z684,Z5052,Z684,Z684⟩,⟨Z1475,(R Z5639 u96 96),Z1475,Z1475⟩,⟨Z2472,(R Z6226 u116 116),Z2472,Z2472⟩,⟨Z3522,(R Z7093 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,Z7579,(R u1 Z44 1)⟩,⟨(R Z916 u84 84),(R Z5348 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1757,(R Z5787 u127 127),Z1757,Z1757⟩,⟨(R Z2769 u118 118),(R Z6444 u116 116),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4431 u96 96),(R (R Z7849 u108 108) u116 116),(R u7 Z336 7)⟩,⟨Z1103,Z5454,Z1103,Z1103⟩,⟨Z1959,Z5954,Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z6692 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z532,Z4946,Z532,Z532⟩,⟨Z1337,(R Z5586 u127 127),Z1337,Z1337⟩,⟨Z2244,Z6104,Z2244,Z2244⟩,⟨Z3355,(R Z6930 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R Z5222 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z5660,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z6262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3577,Z7201,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3863,Z7634,(R u20 Z160 20)⟩,⟨(R u20 Z974 20),Z5388,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u99 Z1808 99),Z5814,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2852,Z6512,Z2852,Z2852⟩⟩,⟨⟨Z387,(R Z4464 u96 96),Z387,Z387⟩,⟨(R u7 Z1135 7),Z5489,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5988,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3071,Z6805,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4985 u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1376,(R (R Z5607 u96 96) u127 127),Z1376,Z1376⟩,⟨(R (R Z2320 u46 46) u61 61),Z6146,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,Z6972,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R Z5245 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,Z5695,Z1579,Z1579⟩,⟨(R (R Z2612 u116 116) u118 118),Z6310,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3641,Z7309,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z267,Z4248,Z7711,Z267⟩,⟨(R u20 Z990 20),(R Z5414 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1838,(R (R Z5836 u109 109) u127 127),Z1838,Z1838⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6562 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z458,Z4616,Z458,Z458⟩,⟨Z1224,(R (R Z5513 u96 96) u109 109),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z6026,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3209 126),(R Z6859 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u109 109),Z5015,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1401,(R Z5623 u96 96),Z1401,Z1401⟩,⟨Z2425,Z6182,Z2425,Z2425⟩,⟨Z3456,(R Z7025 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z811,(R Z5290 u109 109),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5733,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6348,Z2669,Z2669⟩,⟨Z3713,Z7452,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38400 ok38400)
