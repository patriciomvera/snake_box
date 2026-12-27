import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s28628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144000075715018763) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 8043600165833586163756) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 1008922871475208276) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 6494001601647080685604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112161730035853) (lf 1008923970718318603) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651925158) (lf 8855473077860397006892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 9372026979807314968678) (lf 136903762043093) (lf 136903762043093)) (lf 1720444884563640382)) (node (node (lf 12416376969) (lf 85768618278940) (lf 12416376969) (lf 12416376969)) (node (lf 56630687899719) (lf 1080987063388209204) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144037465621479638) (lf 1103478676869480486) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227943)) (node (node (lf 1843361) (lf 1080963973643681832) (lf 1843361) (lf 1843361)) (node (lf 44535388921869) (lf 8855392028460266979400) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121016361) (lf 6051198665889813790732) (lf 8121016361) (lf 8121016361)) (lf 3490139))) (node (node (node (lf 1597603) (lf 1008900880973791243) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 8855337969871575646252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 8486511197877514797142) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 8191291207615796346916) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1080987063388209163) (lf 5436088337) (lf 5436088337)) (node (lf 368669) (lf 1144014369366392884) (lf 368669) (lf 368669)) (node (lf 16711950553) (lf 1103490769484300296) (lf 16711950553) (lf 16711950553)) (lf 3252619)) (node (node (lf 972878685320413320) (lf 954848889621086236) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 48933166964805) (lf 1144046255204073524) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709890961569) (lf 1103492971191943216) (lf 123709890961569) (lf 123709890961569)) (lf 3359031)) (node (node (lf 29140078370853) (lf 963886874261880872) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301381) (lf 8486511190180933402696) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630363545429098570) (lf 7305604284502109274124) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 126450682724363) (lf 10000375941) (lf 10000375941)) (node (lf 11216124826914795126800) (lf 8486457131592242069548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 9150593986731289870426) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 936849889374634032) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 1144046255204073483) (lf 14161240211) (lf 14161240211)) (node (lf 12752126112) (lf 1035940071326974004) (lf 12752126112) (lf 12752126112)) (node (lf 999920078253801626) (lf 1103475377126588436) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195149)) (node (node (lf 2214830101) (lf 819749693805658152) (lf 2214830101) (lf 2214830101)) (node (lf 5436416009) (lf 9371900852629469298742) (lf 5436416009) (lf 5436416009)) (node (lf 15504007331) (lf 1103500669249847366) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 88859811120685952419553286) (lf 123152013983784) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663175) (lf 9371999941716876279880) (lf 1663175) (lf 1663175)) (node (lf 15906726061) (lf 936849886958714892) (lf 15906726061) (lf 15906726061)) (lf 3391859))) (node (node (node (lf 9740205152083120300038) (lf 1144024264971190283) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 34638307680295) (lf 8634058105779951190060) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 9150621011627589025888) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 7969930297422576746566) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832447049751) (lf 6715389547731715719196) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042054213) (lf 117654455762996) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701915) (lf 1103492969715548186) (lf 69825498701915) (lf 69825498701915)) (lf 3227927)) (node (node (lf 2214846487) (lf 116553870114856) (lf 2214846487) (lf 2214846487)) (node (lf 972891882211819656) (lf 8855491097756464660534) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407143297191) (lf 828747002958528520) (lf 131407143297191) (lf 131407143297191)) (lf 3342673)) (node (node (lf 3288670217) (lf 900814488306352172) (lf 3288670217) (lf 3288670217)) (node (lf 15101206733) (lf 1035940071327170636) (lf 15101206733) (lf 15101206733)) (node (lf 13503584177088541540398) (lf 972878684648833046) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 112155286634507) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 8633895976193365557292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 132507191877809) (lf 7453250307880231714852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253963) (lf 1117010363385823243) (lf 253963) (lf 253963)) (node (lf 1515703) (lf 9371999926323713490988) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 9372063014101892137072) (lf 15101272279) (lf 15101272279)) (lf 140204310388927)) (node (node (lf 12416458901) (lf 1116978477548339228) (lf 12416458901) (lf 12416458901)) (node (lf 12027736550504384708614) (lf 128649974808628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332689952801) (lf 1103496269055787046) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 2886000675) (lf 954873077803057192) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 963880278131654728) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584129065) (lf 828743704692031500) (lf 7584129065) (lf 7584129065)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1053936877918584843) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 7896125292435443646508) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 9371954913417183887446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 128649974808587) (lf 1812111379) (lf 1812111379)) (node (lf 1432179319744348190) (lf 981894675969933364) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 52232909840411) (lf 1103503963624030216) (lf 52232909840411) (lf 52232909840411)) (lf 3326211)) (node (node (lf 10404368998033136959498) (lf 981870487385358364) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5436416071) (lf 8486403093894271664182) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714698912) (lf 1103512762401538096) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244351)) (node (node (lf 55528894275589) (lf 1080980466318344232) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 9371954905720602493000) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164155175485482) (lf 6125057699778824273932) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 136347495333899) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1144034160576069722) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800663) (lf 999906881764573252) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 819740897712603164) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 1144026463994478644) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 1103490770289606676) (lf 14832853205) (lf 14832853205)) (lf 3162383)) (node (node (lf 88521223397517) (lf 963864884028997672) (lf 88521223397517) (lf 88521223397517)) (node (lf 110514274869385) (lf 8855401025763917086774) (lf 110514274869385) (lf 110514274869385)) (node (lf 1603336999258325028) (lf 1103503968053215306) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211)) (node (node (lf 15436406946) (lf 126450683117608) (lf 15436406946) (lf 15436406946)) (node (lf 1958087) (lf 8043735291414593568844) (lf 1958087) (lf 1958087)) (node (lf 1080994218401956012) (lf 828747003763834900) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3252619))) (node (node (node (lf 352267) (lf 1035940071326973963) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 1008900881242652716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 9372026976508780085344) (lf 66526963769431) (lf 66526963769431)) (lf 206716307161176)) (node (node (lf 84023517546408279781031942) (lf 7895981168451274506268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 1117010363385823284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756520478) (lf 134702523744288) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3195163)) (node (node (lf 4228112411) (lf 6711312424) (lf 4228112411) (lf 4228112411)) (node (lf 12175256454401242972170) (lf 9372062982216054931510) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1071983720075411622) (lf 6494001586253917896712) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473749)) (node (node (lf 11611234467) (lf 981879282806980652) (lf 11611234467) (lf 11611234467)) (node (lf 16175079633) (lf 9150639015030982262860) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 7453250302382673575962) (lf 16175194347) (lf 16175194347)) (lf 819740897712504843)))) (node (node (node (node (lf 548883) (lf 126450682626059) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 9150621005030519259220) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 999900283352629284) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 12819259547) (lf 954863182198259764) (lf 12819259547) (lf 12819259547)) (node (lf 123709622493385) (lf 1103469878763061256) (lf 123709622493385) (lf 123709622493385)) (lf 140204243271870)) (node (node (lf 14564139157) (lf 9150404801462079504412) (lf 14564139157) (lf 14564139157)) (node (lf 15503794375) (lf 1053968763756265524) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457250336) (lf 1103489672254357546) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 15235063971) (lf 1035937872303685672) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 9371909869724328706120) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098313) (lf 7453151215494289850380) (lf 8121098313) (lf 8121098313)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 109955995041803) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 8486421102795223040044) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1144031961552814166) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 1053968763756265483) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 1053952271081603124) (lf 17114325175) (lf 17114325175)) (node (lf 1558295504352788506) (lf 1103478675124649996) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 14698111123) (lf 9150593952646429409308) (lf 14698111123) (lf 14698111123)) (node (lf 4899528713) (lf 7822338321638029361206) (lf 4899528713) (lf 4899528713)) (node (lf 6913040483) (lf 134704671424600) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 94569074278532) (lf 1035945568885194792) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707800064226900869260) (lf 1117002666804543560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 129207851638955) (lf 7453223273088327909388) (lf 129207851638955) (lf 129207851638955)) (lf 3260783))) (node (node (node (lf 188423) (lf 954873077803057163) (lf 188423) (lf 188423)) (node (lf 1499315) (lf 8486466138791496826924) (lf 1499315) (lf 1499315)) (node (lf 135804653068439) (lf 9150666044325327929434) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 1071965575314260038) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 981870486713860124) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 116554944118836) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 1103472078725873686) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 121506840682637) (lf 1035922479140667432) (lf 121506840682637) (lf 121506840682637)) (node (lf 119311039013061) (lf 9150566945342316298294) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 1103512764549021776) (lf 7449927751) (lf 7449927751)) (lf 3391821)) (node (node (lf 22542605918217) (lf 139646433263656) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 8043744298613848326220) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 6494001592850987663380) (lf 62129856929839) (lf 62129856929839)) (lf 3449251))) (node (node (node (lf 80999653353768227677749252) (lf 981901273039798283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1144040757645852772) (lf 66526426865737) (lf 66526426865737)) (lf 136905573990584)) (node (node (lf 117659959222418) (lf 8633850931400998748188) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111478853765) (lf 1035947767908483124) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202833862875) (lf 134702523777060) (lf 140202833862875) (lf 140202833862875)) (lf 3178785)) (node (node (lf 6375858207) (lf 136347495333928) (lf 6375858207) (lf 6375858207)) (node (lf 14698520779) (lf 8633995070778330677320) (lf 14698520779) (lf 14698520779)) (node (lf 7584145509) (lf 936849886690279432) (lf 7584145509) (lf 7584145509)) (lf 3490135)) (node (node (lf 128654404575394) (lf 1053936877918650412) (lf 128654404575394) (lf 128654404575394)) (node (lf 132506252353737) (lf 8265105231896812109908) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485287) (lf 7010501426313609642016) (lf 140203773485287) (lf 140203773485287)) (lf 963856087935844363)))) (node (node (node (node (lf 1335429) (lf 918828887084204043) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 8265042159511796252716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 981902373222563926) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974931) (lf 8191237164420267802660) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 1144034160575987723) (lf 2214731785) (lf 2214731785)) (node (lf 12752076954) (lf 100062269456436) (lf 12752076954) (lf 12752076954)) (node (lf 14564368585) (lf 1103478674856214536) (lf 14564368585) (lf 14564368585)) (lf 3162371)) (node (node (lf 14564139145) (lf 8855337961075482624028) (lf 14564139145) (lf 14564139145)) (node (lf 15503909063) (lf 1080992560946430004) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212065) (lf 134702523875376) (lf 123710025212065) (lf 123710025212065)) (lf 3326257)) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 8855419050058031251528) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 119852807651335) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688745) (lf 7896161321232462676012) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426780905495) (lf 9372026971011221946454) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019663920054450) (lf 1071957877524906022) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 1080992560946429963) (lf 10403111059) (lf 10403111059)) (node (lf 12416589985) (lf 954875276826345524) (lf 12416589985) (lf 12416589985)) (node (lf 122610245001371) (lf 1103492968776024076) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 18143888236557) (lf 8855473069064303984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166948361) (lf 8265096208204882935862) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 1368103) (lf 1035947767908483112) (lf 1368103) (lf 1368103)) (node (lf 1712331) (lf 9150620998433449492552) (lf 1712331) (lf 1712331)) (node (lf 1062978719843958954) (lf 7453250294686092181516) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408241))) (node (node (node (lf 9740061023700435124228) (lf 1035937872303685643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1080987063388242016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 7969903274725300846660) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 1080949679992406044) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 1117009263874179124) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 134702523662358) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 990879889489084556) (lf 1144008871808172072) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 972891882211819716) (lf 1080963973644058678) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 2751782921) (lf 1117021358502264872) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226405969936) (lf 8486484170782192386124) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 61030076833839) (lf 7674755343157132083220) (lf 61030076833839) (lf 61030076833839)) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 1080980466318344203) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617327796375) (lf 1080958476085919788) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498056) (lf 1144046255204073572) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16376496348)) (node (node (lf 14563860629) (lf 900805692213329948) (lf 14563860629) (lf 14563860629)) (node (lf 954873085387358340) (lf 1144034160575987764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070935) (lf 1103496268921569316) (lf 14967070935) (lf 14967070935)) (lf 3326241)) (node (node (lf 1297089471455674384) (lf 1008906378532012072) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 129207314768067) (lf 7896161336625625464904) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121098343) (lf 7969930263337716285448) (lf 8121098343) (lf 8121098343)) (lf 3359067)) (node (node (lf 3020251173) (lf 7379517379178834346028) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (node (lf 1144046262788374758) (lf 7674593220167616217120) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1035913683047514123))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 155653) (lf 155653)) (node (lf 11068262641749675245580) (lf 8264961094718503436332) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 828753601907441700) (lf 7583965233) (lf 7583965233))) (node (node (lf 139275) (lf 117654455762955) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 9150620983040286703660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 9372063008604333998182) (lf 14564384981) (lf 14564384981)) (lf 1720444884563509310)) (node (node (lf 14563860617) (lf 1035913683047710748) (lf 14563860617) (lf 14563860617)) (node (lf 12027664485213765386246) (lf 1117015860944044084) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 1335331) (lf 1116992771199516712) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 9150539933640156676168) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912811049) (lf 6124985642184786214924) (lf 6912811049) (lf 6912811049)) (lf 3162463))) (node (node (node (lf 106663500726404) (lf 94564711235595) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 8634085150467459645526) (lf 121510330671253) (lf 121510330671253)) (node (lf 1666396739890462770) (lf 8781587017975575740452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 918844280247222324) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1103492968507588616) (lf 16711885001) (lf 16711885001)) (lf 3260675)) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 1144050653250650164) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 1103496269726875696) (lf 123709622460577) (lf 123709622460577)) (lf 3408183)) (node (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323589) (lf 8634085142770878251080) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630363545429098538) (lf 7453178237092054122508) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 128649974415371) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795094032) (lf 8634031084182186917932) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 1035947767908565082) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 999903583229689918) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1144050653250650123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349472928) (lf 1053954470104891444) (lf 12349472928) (lf 12349472928)) (node (lf 990912328639266970) (lf 1103478675661520916) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301)) (node (node (lf 2214830093) (lf 900814488306286632) (lf 2214830093) (lf 2214830093)) (node (lf 5973286921) (lf 8043744286519220420662) (lf 5973286921) (lf 5973286921)) (node (lf 15772442819) (lf 1103503967784779846) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 88859811120685952352403462) (lf 1035951066443415592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827019) (lf 9150666034429723279432) (lf 1827019) (lf 1827019)) (node (lf 16175177933) (lf 999900281742016524) (lf 16175177933) (lf 16175177933)) (lf 3424627))) (node (node (node (lf 13422895236) (lf 963882476215304203) (lf 13422895236) (lf 13422895236)) (node (lf 34638307680279) (lf 8855419034664868462636) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 9371981940512506298464) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 8781587036667273412678) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 7379472334386467536924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042086981) (lf 1035945568885194804) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701911) (lf 1103472079396962336) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 4228128799) (lf 117653515960360) (lf 4228128799) (lf 4228128799)) (node (lf 972891882211803272) (lf 9150639002936354357302) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 135805189808295) (lf 6125057697579801018376) (lf 135805189808295) (lf 135805189808295)) (lf 3375445)) (node (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 1080976068271964236) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538450182190) (lf 999900282413105174) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3473791)))) (node (node (node (node (lf 286731) (lf 119852807553035) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 8855256905078282829868) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1035944469373681748) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 828759099465662500) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 1144031961552699403) (lf 385035) (lf 385035)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 1103458883646619656) (lf 136903762043081) (lf 136903762043081)) (lf 140204310257855)) (node (node (lf 14563942549) (lf 1144000075715215388) (lf 14563942549) (lf 14563942549)) (node (lf 118210990497987) (lf 131948912345140) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332287299617) (lf 1103500667102363686) (lf 53332287299617) (lf 53332287299617)) (lf 3244331)) (node (node (lf 11208532131) (lf 963880277192015912) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104460) (lf 8486466154184659615816) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121000009) (lf 7010429357724455305228) (lf 8121000009) (lf 8121000009)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834291348) (lf 1035945568885309526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219))) (node (node (lf 3422724115) (lf 131948912345099) (lf 3422724115) (lf 3422724115)) (node (lf 11732696719070564040734) (lf 1008916274136809524) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558297154224275530) (lf 1103463281961631756) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 10537361555) (lf 8486484144393913319452) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453641) (lf 8633977046484216512566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1013431976446263456) (lf 134703329247300) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277119)) (node (node (lf 88255274378863047984037892) (lf 1117009263874179112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886822541) (lf 1035937872303915080) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245323) (lf 6272631652368769122316) (lf 131407546245323) (lf 131407546245323)) (lf 3506539))) (node (node (node (lf 13221798021) (lf 139646432870411) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8043744281021662281772) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 9150621008329054142554) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800631) (lf 909835988728627270) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931262867980292) (lf 900805692213231644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5033746499) (lf 963886874261880884) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 1103492969312894996) (lf 14832853197) (lf 14832853197)) (lf 3211535)) (node (node (lf 121506840682651) (lf 981879282806915112) (lf 121506840682651) (lf 121506840682651)) (node (lf 119311039013063) (lf 9150548930943806783542) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 1103512764146368586) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 15436529831) (lf 128649974808616) (lf 15436529831) (lf 15436529831)) (node (lf 1958111) (lf 8486457149184428113996) (lf 1958111) (lf 1958111)) (node (lf 1957999) (lf 828750302298767380) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 8486511174787770613804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882121) (lf 9372063005305799114848) (lf 66526426882121) (lf 66526426882121)) (lf 136905708437720)) (node (node (lf 12282159251) (lf 8043555121041219354652) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342723) (lf 1144031961552699444) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913288357932669026334) (lf 1103490771094913056) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3244315)) (node (node (lf 6375596059) (lf 126450682724392) (lf 6375596059) (lf 6375596059)) (node (lf 12175328511995280900106) (lf 8265060189303468556360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1108012517094375590) (lf 828753600028393480) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490133)) (node (node (lf 129204227498147) (lf 1008900880973856812) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085556937) (lf 9150666036628746534988) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 891813891624452122) (lf 140203907735783) (lf 140203907735783)) (lf 900805692213133323)))) (node (node (node (node (lf 548899) (lf 136347495235595) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 9150639019429028773972) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124760752) (lf 1071957877390688292) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731789) (lf 1053962166686400523) (lf 2214731789) (lf 2214731789)) (node (lf 12819194011) (lf 963870381587218484) (lf 12819194011) (lf 12819194011)) (node (lf 136904298930389) (lf 1103472077786349576) (lf 136904298930389) (lf 136904298930389)) (lf 140204243140798)) (node (node (lf 12416458889) (lf 8265042150715703230492) (lf 12416458889) (lf 12416458889)) (node (lf 127008023060679) (lf 1080990361923141684) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738332016672) (lf 1103490771766001706) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211569)) (node (node (lf 11476983971) (lf 1080973869248479272) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 8265123239698251857992) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121098281) (lf 7674512144379207122956) (lf 8121098281) (lf 8121098281)) (lf 3473761))) (node (node (node (lf 4630618117) (lf 112155286732811) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 8633995055385167888428) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 9150621006130030886998) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 936849888703545382) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1080990361923141643) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 1080973869248479284) (lf 17114325175) (lf 17114325175)) (node (lf 12765570287405265141786) (lf 134702523580428) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178761)) (node (node (lf 119857237680274) (lf 1035913683048103964) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933703852101) (lf 8633995060882726027318) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181475939) (lf 134705074077790) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 11074289796) (lf 1080981565829988392) (lf 11074289796) (lf 11074289796)) (node (lf 8707854109071898132620) (lf 1144024264971419720) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458690250) (lf 7969732107153134878732) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3285391))) (node (node (node (lf 319495) (lf 981894675969933323) (lf 319495) (lf 319495)) (node (lf 12282388643) (lf 8634040091381441675308) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 9372026973210245202010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 936859785516154954) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537312389) (lf 1008892084880736284) (lf 10537312389) (lf 10537312389)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 1103473178237517846) (lf 15101304989) (lf 15101304989)) (lf 3326223)) (node (node (lf 121506572181645) (lf 1053936877918584872) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1103503968992739416) (lf 7449927719) (lf 7449927719)) (lf 3440973)) (node (node (lf 2751782949) (lf 1080990361923141672) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 9150548943038434689100) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 828753600833699860) (lf 69826572574823) (lf 69826572574823)) (lf 3506553))) (node (node (node (lf 81000833945388945089052676) (lf 1008922871206674443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 9371954890327439704108) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 1080992560946430052) (lf 66526963769417) (lf 66526963769417)) (lf 2007277)) (node (node (lf 10805764245) (lf 8855211860285916020764) (lf 10805764245) (lf 10805764245)) (node (lf 954875284611965122) (lf 1053962166686400564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101321431) (lf 1103489671851704356) (lf 15101321431) (lf 15101321431)) (lf 3211553)) (node (node (lf 1318945) (lf 139646432870440) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 8855355999663247949896) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121016421) (lf 999900281473581064) (lf 8121016421) (lf 8121016421)) (lf 3178841)) (node (node (lf 1417261) (lf 1080958476085526572) (lf 1417261) (lf 1417261)) (node (lf 1080987069898653896) (lf 963886875201421396) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943847) (lf 8191093047033168429088) (lf 16040943847) (lf 16040943847)) (lf 981870486713761803)))) (node (node (node (node (lf 1597573) (lf 954857684640038923) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 900814490185564204) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531270608053633044) (lf 8855419057754612645974) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974899) (lf 8191246171619522560036) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 123152013983755) (lf 3288473609) (lf 3288473609)) (node (lf 11946770586) (lf 1053942375476805684) (lf 11946770586) (lf 11946770586)) (node (lf 16711885013) (lf 134702523547656) (lf 16711885013) (lf 16711885013)) (lf 3187075)) (node (node (lf 972865490509791368) (lf 9150485866255372320796) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1035945575462789314) (lf 1117021358502264884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 1103486374122078256) (lf 123710025179345) (lf 123710025179345)) (lf 3391797)) (node (node (lf 15235113123) (lf 112156897542184) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 9150566955237920948296) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 119852807651339) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 8043735273822407524396) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151174) (lf 9372062999808240975958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 7674737338654227218470) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 1117021358502264843) (lf 12013723795) (lf 12013723795)) (node (lf 104465954111648) (lf 981896874993221684) (lf 104465954111648) (lf 104465954111648)) (node (lf 120410684874907) (lf 1103496267310956556) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899512329) (lf 954863183272247350) (lf 4899512329) (lf 4899512329)) (node (lf 7181459491) (lf 1103503967650562116) (lf 7181459491) (lf 7181459491)) (lf 3162439)) (node (node (lf 56628540153895) (lf 1080983764853276712) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712327) (lf 9371981927318366765128) (lf 1712327) (lf 1712327)) (node (lf 1071985919098699946) (lf 7674638245168773726220) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 1053952271081603083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557072917) (lf 8265123224305089069100) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 1117015860944076896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7969930296323065118788) (lf 17114783975) (lf 17114783975))) (node (node (lf 954848892909928580) (lf 1116978477548240924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 1144030862041055284) (lf 55531042021443) (lf 55531042021443)) (node (lf 8265136760400524181660) (lf 1103489670912180246) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277077)) (node (node (lf 990878240020267148) (lf 100059182432296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7969930299079227113608) (lf 1116992771199893558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407143526567) (lf 6051198663690790535176) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 26940786647049) (lf 1117024657037197352) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078755344) (lf 9150566957436944203852) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826438324271) (lf 8191264177221939052564) (lf 69826438324271) (lf 69826438324271)) (lf 3359103))) (node (node (node (lf 94568470126724) (lf 1117009263874179083) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015642742935) (lf 1116987273641754668) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449987481672) (lf 1144050653250650212) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2089087)) (node (node (lf 10805764233) (lf 918820090991247388) (lf 10805764233) (lf 10805764233)) (node (lf 954875284410613892) (lf 123152013983796) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699612375) (lf 1103500666968145956) (lf 140202699612375) (lf 140202699612375)) (lf 3227941)) (node (node (lf 1319069) (lf 100062269456424) (lf 1319069) (lf 1319069)) (node (lf 1053962173263995074) (lf 8265096218100487585864) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7584145481) (lf 5534689831825006821388) (lf 7584145481) (lf 7584145481)) (lf 3391835)) (node (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 981901273710936148) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 972878685319921696) (lf 1974385) (lf 1974385)) (lf 1053928081825431563))))) (node (node (node (node (node (lf 286725) (lf 3489988615) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 819749696892747820) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8634085149367948017748) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792661942320) (lf 7969741127546529169444) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253969) (lf 1035945568885194763) (lf 253969) (lf 253969)) (node (lf 9076653869361651826838) (lf 9371981911925203976236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 9150666053121420951658) (lf 123709622509769) (lf 123709622509769)) (lf 1720444884026638398)) (node (node (lf 14564139159) (lf 1053928081825628188) (lf 14564139159) (lf 14564139159)) (node (lf 12027736542807803314182) (lf 1144037459110920244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332690018385) (lf 1103489671985922086) (lf 53332690018385) (lf 53332690018385)) (lf 3309863)) (node (node (lf 2617548835) (lf 1144014369366392872) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 8043744296414825070664) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098341) (lf 6272559594774731063308) (lf 8121098341) (lf 8121098341)) (lf 3244383))) (node (node (node (lf 1089541) (lf 1035922479140667403) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 9371846803936382615596) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 8855446079352376918102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023669) (lf 8781650068370359042084) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1144037459110920203) (lf 1204243) (lf 1204243)) (node (lf 69823216672815) (lf 954873077803057204) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150593986187843240136) (lf 1103496267042521096) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3285391)) (node (node (lf 10404098780955983101962) (lf 8265105201110486532124) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 1103500667773452336) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567)) (node (node (lf 55528894308389) (lf 116554944118824) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724033677) (lf 8855446071655795523656) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545428901930) (lf 8781343810401557757964) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 131948911951883) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881943) (lf 1080983764853358682) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 909834889216999492) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1080976068271767604) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 134702523645972) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 1946329101) (lf 918828887084204072) (lf 1946329101) (lf 1946329101)) (node (lf 114912455614661) (lf 963870382527004726) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772442787) (lf 1103496271471706186) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 127005875298467) (lf 1080987063388209192) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958091) (lf 9372026963314640552008) (lf 1958091) (lf 1958091)) (node (lf 16175177901) (lf 7969876222341210996748) (lf 16175177901) (lf 16175177901)) (lf 3506547))) (node (node (node (lf 106507) (lf 981896874993221643) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150566939844758159404) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 9150639026026098540640) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 8781650087062056714310) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55531042021381) (lf 1053959967663112244) (lf 55531042021381) (lf 55531042021381)) (node (lf 69825498701855) (lf 1103475377931894816) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 6375612447) (lf 119852807651368) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 9371999931821271629878) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 6493992579054663139336) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391829)) (node (node (lf 10994466657705893576714) (lf 954857684640104492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15101206729) (lf 1117004865827799116) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090855) (lf 828750302701420570) (lf 132507192090855) (lf 132507192090855)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 123151745089547) (lf 548875) (lf 548875)) (node (lf 130303739125925) (lf 9150404810258172526636) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043744303020015894674) (lf 1080980466318475348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990160) (lf 882806693040783396) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 385031) (lf 1008926169741606923) (lf 385031) (lf 385031)) (node (lf 2039993) (lf 9372026947921477763116) (lf 2039993) (lf 2039993)) (node (lf 14564384969) (lf 1103463281693196296) (lf 14564384969) (lf 14564384969)) (lf 140203773386943)) (node (node (lf 12416360585) (lf 8043600157037493141532) (lf 12416360585) (lf 12416360585)) (node (lf 127007083520195) (lf 136347495727156) (lf 127007083520195) (lf 127007083520195)) (node (lf 1585320401457315920) (lf 1103503965637296166) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309867)) (node (node (lf 11476967587) (lf 1008916274136809512) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 8855401035659521736776) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8120999977) (lf 7231790286609372577804) (lf 8120999977) (lf 8120999977)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1080981565830103126) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 136347495727115) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 109957874253876) (lf 1564855) (lf 1564855)) (node (lf 1558297154224275482) (lf 1103472078054785036) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3449251)) (node (node (lf 120407060603027) (lf 9150566931048665137180) (lf 120407060603027) (lf 120407060603027)) (node (lf 5973286983) (lf 8855337975369133785142) (lf 5973286983) (lf 5973286983)) (node (lf 1013430876934635680) (lf 134703463465030) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3350935)) (node (node (lf 94569074278532) (lf 1008923970718318632) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132676) (lf 1053952271081832520) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900137643) (lf 828752500785184780) (lf 130307900137643) (lf 130307900137643)) (lf 3539307))) (node (node (node (lf 7231862348606289805445) (lf 981884780365135883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187619) (lf 8265105209906579554348) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068487) (lf 9371981937213971415130) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 972886383511928902) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 954848888546983964) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 1103500665894404116) (lf 14832853149) (lf 14832853149)) (lf 3244303)) (node (node (lf 86322065875085) (lf 1008900880973791272) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912455614601) (lf 981884781036519478) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927779) (lf 1103500669920936016) (lf 7449927779) (lf 7449927779)) (lf 3342667)) (node (node (lf 126456052375714) (lf 131948912345128) (lf 126456052375714) (lf 126456052375714)) (node (lf 1712209) (lf 8855392030659290234956) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 6125057704176870785044) (lf 62129856929895) (lf 62129856929895)) (lf 3408249))) (node (node (node (lf 1155085) (lf 1117004865827602443) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 8634085127377715462188) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1080990361923141732) (lf 53332287332425) (lf 53332287332425)) (lf 136905708437688)) (node (node (lf 14429642899) (lf 774704904525938716) (lf 14429642899) (lf 14429642899)) (node (lf 117111478853827) (lf 1008926169741606964) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195735) (lf 1103473179177041956) (lf 123710025195735) (lf 123710025195735)) (lf 3277083)) (node (node (lf 4228112407) (lf 128649974415400) (lf 4228112407) (lf 4228112407)) (node (lf 12175328519691929477130) (lf 918844281857867848) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359063)) (node (node (lf 15772000427) (lf 94564711301164) (lf 15772000427) (lf 15772000427)) (node (lf 132505178579145) (lf 9372062994310682837068) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 936849887898239002) (lf 16175194343) (lf 16175194343)) (lf 918820090991050763)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561490010123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 7896107278036934131756) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506990543024) (lf 7674701308757696561188) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3288473613) (lf 1080983764853276683) (lf 3288473613) (lf 3288473613)) (node (lf 12752142506) (lf 981884780365135924) (lf 12752142506) (lf 12752142506)) (node (lf 15101272277) (lf 1103473177297993736) (lf 15101272277) (lf 15101272277)) (lf 140203706269886)) (node (node (lf 14563942537) (lf 900805694092541980) (lf 14563942537) (lf 14563942537)) (node (lf 15503777987) (lf 1117019159478976564) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401054597152) (lf 1103500667370799146) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244337)) (node (node (lf 12013854883) (lf 1117002666804314152) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 981894676641169480) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583899689) (lf 7969660049559096819724) (lf 7583899689) (lf 7583899689)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 116553870114827) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 9150639020528540401750) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 972878685722574886) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1117019159478976523) (lf 10403094675) (lf 10403094675)) (node (lf 12819308721) (lf 1117002666804314164) (lf 12819308721) (lf 12819308721)) (node (lf 122610379350171) (lf 1103486371706159116) (lf 122610379350171) (lf 122610379350171)) (lf 3211529)) (node (node (lf 1286173) (lf 1080949679992897564) (lf 1286173) (lf 1286173)) (node (lf 5436416069) (lf 9150503894947532996662) (lf 5436416069) (lf 5436416069)) (node (lf 6778806339) (lf 134706147819630) (lf 6778806339) (lf 6778806339)) (lf 3227973)) (node (node (lf 94569074278532) (lf 1117010363385823272) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854107422429315212) (lf 8634112164368642523208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690218) (lf 8191093036038052151308) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3309935))) (node (node (node (lf 581639) (lf 1008916274136809483) (lf 581639) (lf 581639)) (node (lf 12282388627) (lf 8855401020266358947884) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 9372063002007264231514) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 999913478834339920) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 85768618180636) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 1053958868151468084) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 1103475377260806166) (lf 14832804045) (lf 14832804045)) (lf 3178773)) (node (node (lf 720662262378037388) (lf 1080958476085461032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502109321) (lf 9371954895824997842998) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1103512765085892696) (lf 6912794663) (lf 6912794663)) (lf 3457357)) (node (node (lf 26940786663433) (lf 1117019159478976552) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 8265123241897275113548) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897071) (lf 8191120062033862934548) (lf 62129856897071) (lf 62129856897071)) (lf 3187075))) (node (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 1035922479141126188) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 1117021358502264932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2007261)) (node (node (lf 10134659209) (lf 9150359765465805717532) (lf 10134659209) (lf 10134659209)) (node (lf 7822338331541218279556) (lf 1080983764853276724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202833862871) (lf 1103490771363348516) (lf 140202833862871) (lf 140202833862871)) (lf 3244321)) (node (node (lf 1297054836638056464) (lf 954863182198259752) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14698504387) (lf 9150503904843137646664) (lf 14698504387) (lf 14698504387)) (node (lf 6913040457) (lf 7674737322161552801800) (lf 6913040457) (lf 6913040457)) (lf 3227993)) (node (node (lf 26941055131685) (lf 1116987273641361452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8634040113371674230868) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 8781388857392947822624) (lf 17114718443) (lf 17114718443)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335443) (lf 963864884028997643) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 8486403088396713525292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522401300) (lf 9150566962934502342742) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811091) (lf 7969903257133114802212) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 434221) (lf 1080963973643681844) (lf 434221) (lf 434221)) (node (lf 136904298930377) (lf 1103486371437723656) (lf 136904298930377) (lf 136904298930377)) (lf 3195139)) (node (node (lf 972878684649324680) (lf 7896161312436369653788) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1646665) (lf 1144042956669141044) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 1103489672657010736) (lf 123710025113761) (lf 123710025113761)) (lf 3473717)) (node (node (lf 29139809902627) (lf 1080976068271767592) (lf 29139809902627) (lf 29139809902627)) (node (lf 121509793849485) (lf 9371927884122838220872) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 123151745187851) (lf 11074084997) (lf 11074084997)) (node (lf 11215841098488869093392) (lf 8265096202707324796972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1008926170010091610) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007253) (lf 8781587019075087368230) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1144042956669141003) (lf 14161207443) (lf 14161207443)) (node (lf 12752191664) (lf 1008918473160097844) (lf 12752191664) (lf 12752191664)) (node (lf 999920078253867210) (lf 1103472078591655956) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326217)) (node (node (lf 1946378261) (lf 9150666010240467468316) (lf 1946378261) (lf 1946378261)) (node (lf 5973352521) (lf 8634031089679745056822) (lf 5973352521) (lf 5973352521)) (node (lf 15772475619) (lf 1103492972668338246) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 88858040197222780681601030) (lf 1117012562409111592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1827025) (lf 8855491107652069310536) (lf 1827025) (lf 1827025)) (node (lf 16175177963) (lf 882806691430170636) (lf 16175177963) (lf 16175177963)) (lf 3506545))) (node (node (node (lf 79791760605864921497911300) (lf 1080973869248479243) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387137825643986964) (lf 981879283478380588) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 1144037459110953056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 8191291225207982391364) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 1144000075715117084) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 981902372551442484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1103500666028621846) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 990879889489035404) (lf 109955995041832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 936859236700815496) (lf 1144014369366769718) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 6124985639985762959368) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 3288670245) (lf 1144046255204073512) (lf 3288670245) (lf 3288670245)) (node (lf 12396716473473078722576) (lf 1008918473428697164) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503521126143666995246) (lf 828747003898052630) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3383707))) (node (node (node (lf 112160656171140) (lf 1144030862041055243) (lf 112160656171140) (lf 112160656171140)) (node (lf 135802505322647) (lf 1144008871808630828) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 9150639029324633423974) (lf 123709622509781) (lf 123709622509781)) (lf 69826438225983)) (node (node (lf 12416458903) (lf 954848888547082268) (lf 12416458903) (lf 12416458903)) (node (lf 954875284611965060) (lf 1035951066443415604) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587355) (lf 1103503965503078436) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 15100813469) (lf 1035927976698888232) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 954873078876897352) (lf 1679437) (lf 1679437)) (node (lf 7584145449) (lf 5682263784414951669772) (lf 7584145449) (lf 7584145449)) (lf 3440987)) (node (node (lf 3020251149) (lf 7822239236948668891180) (lf 3020251149) (lf 3020251149)) (node (lf 5839151123) (lf 8855419056655101018196) (lf 5839151123) (lf 5839151123)) (node (lf 7584211025) (lf 999900283084193824) (lf 7584211025) (lf 7584211025)) (lf 1080949679992307723))))) (node (node (node (node (node (lf 548869) (lf 3489988619) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 8486322023603420708908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 8855446078252865290324) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 8191102056431446442020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 1053959967663112203) (lf 385041) (lf 385041)) (node (lf 9076653868811560468630) (lf 9150638997438796218412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 9372063010803357253738) (lf 136904298930391) (lf 136904298930391)) (lf 140204310388959)) (node (node (lf 10805747849) (lf 1080949679992504348) (lf 10805747849) (lf 10805747849)) (node (lf 12027736550504451858438) (lf 126450683117620) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690018337) (lf 1103490771497566246) (lf 53332690018337) (lf 53332690018337)) (lf 3326247)) (node (node (lf 2885984291) (lf 918844280247222312) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920104516) (lf 8265105225299742343240) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584129097) (lf 6493920523659648335884) (lf 7584129097) (lf 7584129097)) (lf 3277151))) (node (node (node (lf 872488965) (lf 1053936877918584839) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 9150593984532266614870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 126450683117579) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672799) (lf 963880277192015924) (lf 69823216672799) (lf 69823216672799)) (node (lf 1794139) (lf 1103500665089097736) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 9150548916650155622428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933703852103) (lf 900819987743703094) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764448) (lf 1103503966308384816) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871)) (node (node (lf 55528894341157) (lf 1035944469373550632) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 9150593976835685220424) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630361895557480490) (lf 828750301761896460) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 136347495333895) (lf 11074183301) (lf 11074183301)) (node (lf 16107577516) (lf 9150539918246993887276) (lf 16107577516) (lf 16107577516)) (node (lf 119311441649815) (lf 1117012562409193562) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 936856486981271620) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122323) (lf 85765396955164) (lf 46732801122323) (lf 46732801122323)) (node (lf 4765294659) (lf 1117004865827602484) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 1103489670777962516) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 88521223397525) (lf 954857684640038952) (lf 88521223397525) (lf 88521223397525)) (node (lf 119310502125765) (lf 8634040096878999814198) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1103500669518282826) (lf 6778560549) (lf 6778560549)) (lf 3162443)) (node (node (lf 12215181474) (lf 1117015860944044072) (lf 12215181474) (lf 12215181474)) (node (lf 1827015) (lf 9372062992111659581512) (lf 1827015) (lf 1827015)) (node (lf 15906480301) (lf 7969903243938975268876) (lf 15906480301) (lf 15906480301)) (lf 3539315))) (node (node (node (lf 221195) (lf 112156897542155) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 9371927868729675431980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 9150666047623862812768) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 8781650092559614853200) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044239291965446) (lf 7822194192156302082076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97926090784102505085681668) (lf 1080981565829988404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364451415) (lf 1103478676466827296) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 2080595991) (lf 123151745187880) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 828752500516749320) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424597)) (node (node (lf 90068884478223274941366282) (lf 963864884029063212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948553) (lf 9150621000632472748108) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 828753601236353050) (lf 140203907735787) (lf 140203907735787)) (lf 774704900767711243)))) (node (node (node (node (lf 286739) (lf 6711214091) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 9371765739143089799212) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1117009263874310228) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 936849888569327652) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9961448981879765155846) (lf 119853479051275) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 12819259563) (lf 9372062976718496792620) (lf 12819259563) (lf 12819259563)) (node (lf 16711885015) (lf 1103464381204840456) (lf 16711885015) (lf 16711885015)) (lf 140204243271902)) (node (node (lf 14563844233) (lf 8633895967397272535068) (lf 14563844233) (lf 14563844233)) (node (lf 14430052551) (lf 139646433263668) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315872) (lf 1103478677137915946) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522861)) (node (node (lf 12013838499) (lf 109957874253864) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920055308) (lf 9150548940839411433544) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 6778593321) (lf 7305577262904345001996) (lf 6778593321) (lf 6778593321)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 1144008871808172043) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 918828888695078956) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1117010363385938006) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 139646433263627) (lf 1812127763) (lf 1812127763)) (node (lf 2089151) (lf 1035937872303685684) (lf 2089151) (lf 2089151)) (node (lf 1558297154224209946) (lf 1103473177566429196) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 14698127515) (lf 8486511165991677591580) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 9150485880549023481910) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859683) (lf 134704134553680) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 11544076450) (lf 117654455762984) (lf 11544076450) (lf 11544076450)) (node (lf 8117504253868195217548) (lf 1080973869248708680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411765419) (lf 7231862344203410636812) (lf 131407411765419) (lf 131407411765419)) (lf 3162479))) (node (node (node (lf 73735) (lf 1116992771199516683) (lf 73735) (lf 73735)) (node (lf 3691405347) (lf 963864884968865836) (lf 3691405347) (lf 3691405347)) (node (lf 122609976533143) (lf 9150639022727563657306) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 999907981276201030) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 963856087935942684) (lf 14295408787) (lf 14295408787)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 1103512760522489876) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 88521223348365) (lf 94564711235624) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125705) (lf 8634058111277509328950) (lf 119310502125705) (lf 119310502125705)) (node (lf 6913024071) (lf 1103503968455868496) (lf 6913024071) (lf 6913024071)) (lf 3375437)) (node (node (lf 26940786663461) (lf 136347495727144) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 6493992585651732906004) (lf 69826572574827) (lf 69826572574827)) (lf 3424633))) (node (node (node (lf 42334217805837) (lf 963886874261880843) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 8855446056262632734764) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1117019159478976612) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521802424)) (node (node (lf 14429905047) (lf 8486276978811053899804) (lf 14429905047) (lf 14429905047)) (node (lf 117111747322053) (lf 119853479051316) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321435) (lf 1103478676735262756) (lf 15101321435) (lf 15101321435)) (lf 3326235)) (node (node (lf 6375596055) (lf 131948911951912) (lf 6375596055) (lf 6375596055)) (node (lf 12175328519691862294538) (lf 8486421118188385828936) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9076870067985174806694) (lf 909828288926007304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 15771984035) (lf 1035922479140732972) (lf 15771984035) (lf 15771984035)) (node (lf 132506252353741) (lf 8043744303011894837332) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 999900282681540634) (lf 17114734831) (lf 17114734831)) (lf 954848888546885643)))) (node (node (node (node (lf 1204357) (lf 819749693805658123) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 8043681230626878980140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522516036) (lf 9372062998708729348180) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974947) (lf 8191210142822503530532) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1117012562409111563) (lf 5435957261) (lf 5435957261)) (node (lf 12752142490) (lf 1008906378532012084) (lf 12752142490) (lf 12752142490)) (node (lf 136903762026697) (lf 1103475376321282056) (lf 136903762026697) (lf 136903762026697)) (lf 1148553160883421374)) (node (node (lf 14564139169) (lf 8486403079600620503068) (lf 14564139169) (lf 14564139169)) (node (lf 127008023044291) (lf 1144040757645852724) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212113) (lf 1103503965905731626) (lf 123710025212113) (lf 123710025212113)) (lf 3309873)) (node (node (lf 15235080355) (lf 1144024264971190312) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 8486484168583169130568) (lf 121509793849541) (lf 121509793849541)) (node (lf 8120770601) (lf 8191020978444014092300) (lf 8120770601) (lf 8120770601)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 117653515960331) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1144040757645852683) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 1144024264971190324) (lf 12819243169) (lf 12819243169)) (node (lf 122610245066907) (lf 1103490769752735756) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 18143888236565) (lf 1116978477548732444) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 8043735279319965663286) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778806307) (lf 1103490773510832196) (lf 6778806307) (lf 6778806307)) (lf 3260741)) (node (node (lf 11544076420) (lf 119853479051304) (lf 11544076420) (lf 11544076420)) (node (lf 8707854109071898083468) (lf 8855473093253559795784) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 828753600296828940) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3342703))) (node (node (node (lf 1122313) (lf 109957874253835) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 1035951066443448416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1071978769453793374) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 1035913683047612444) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 1080980466318344244) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 1103478675795738646) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 990879889489084564) (lf 1116987273641295912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119311039013001) (lf 1053942375477182518) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639)) (lf 3490125)) (node (node (lf 3288670247) (lf 1080992560946429992) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632368042000) (lf 981896875664425036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438324327) (lf 999900282278887444) (lf 69826438324327) (lf 69826438324327)) (lf 3219847))) (node (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841239) (lf 1053936877919043628) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495457864) (lf 1117024657037197412) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1941725)) (node (node (lf 12416376981) (lf 9371720694350722990108) (lf 12416376981) (lf 12416376981)) (node (lf 918844288368394372) (lf 1117012562409111604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114603743) (lf 1103492970386636836) (lf 17114603743) (lf 17114603743)) (lf 3277089)) (node (node (lf 10625756950164884652048) (lf 963870381587218472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15772377291) (lf 9371864833728054919240) (lf 15772377291) (lf 15772377291)) (node (lf 6913040425) (lf 7969885227341442498568) (lf 6913040425) (lf 6913040425)) (lf 3277145)) (node (node (lf 26941055131661) (lf 1144008871808237612) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8855401042256591503444) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 828753601639006240) (lf 17114718439) (lf 17114718439)) (lf 85768618082315)))) (node (node (node (node (lf 1597587) (lf 981879282806915083) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 8633977040986658373676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 1008923970986836054) (lf 119311307530437) (lf 119311307530437)) (node (lf 811059) (lf 8191264186018032074788) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1053965465221333003) (lf 3288604689) (lf 3288604689)) (node (lf 434205) (lf 1116992771199516724) (lf 434205) (lf 434205)) (node (lf 15101272265) (lf 1103489669972656136) (lf 15101272265) (lf 15101272265)) (lf 3227907)) (node (node (lf 972878685320429704) (lf 8265096193911231774748) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 44535120453701) (lf 1117024657037197364) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709890961617) (lf 1103490772168654896) (lf 123709890961617) (lf 123709890961617)) (lf 3506485)) (node (node (lf 55528894275619) (lf 1117004865827602472) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886871693) (lf 1008916274405441608) (lf 130305886871693) (lf 130305886871693)) (node (lf 58830516477995) (lf 828747003226963980) (lf 58830516477995) (lf 58830516477995)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 6711312395) (lf 13221568645) (lf 13221568645)) (node (lf 91882494582086001678942224) (lf 954857685714108460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 8855446081551400173658) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 7969876238833885413418) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1117024657037197323) (lf 12013756563) (lf 12013756563)) (node (lf 12752191648) (lf 112156897542196) (lf 12752191648) (lf 12752191648)) (node (lf 999920078253867162) (lf 1103473178103300116) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178765)) (node (node (lf 18143888187405) (lf 94561490010152) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852041) (lf 9150539923744552026166) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007363) (lf 1103496271203270726) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 88859811084653856798556166) (lf 1144034160575987752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1958097) (lf 9150639012831959007304) (lf 1958097) (lf 1958097)) (node (lf 15906726093) (lf 909828289194442764) (lf 15906726093) (lf 15906726093)) (lf 3359091))) (node (node (node (lf 9740205152082650513412) (lf 1117002666804314123) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 8486484153190006341676) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 8781587035567761784900) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832446984211) (lf 774704901304713244) (lf 47832446984211) (lf 47832446984211)) (node (lf 55530505183301) (lf 1008923970718318644) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 1103503964563554326) (lf 53332690034775) (lf 53332690034775)) (lf 3211543)) (node (node (lf 2214846491) (lf 112155286732840) (lf 2214846491) (lf 2214846491)) (node (lf 972888033719779464) (lf 8634112154473037873206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941351) (lf 6493920521460625080328) (lf 135805726941351) (lf 135805726941351)) (lf 3260753)) (node (node (lf 2751766537) (lf 819749693805723692) (lf 2751766537) (lf 2751766537)) (node (lf 14027432137) (lf 9150593979034708475980) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541573166) (lf 828753600967917590) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408255))) (node (node (node (lf 112161729912964) (lf 981902372551442443) (lf 112161729912964) (lf 112161729912964)) (node (lf 7010591510958326464662) (lf 8634112148975479734316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 9150666050922397696102) (lf 119311441764553) (lf 119311441764553)) (lf 1720444884563640414)) (node (node (lf 14563942551) (lf 981870486713958428) (lf 14563942551) (lf 14563942551)) (node (lf 1630279) (lf 1053965465221333044) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1103475378334548006) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 15100813469) (lf 1053942375476805672) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921925) (lf 8486457146985404858440) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121016393) (lf 5903624713299868942348) (lf 8121016393) (lf 8121016393)) (lf 3473755)) (node (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 9150566961834990714964) (lf 14430150867) (lf 14430150867)) (node (lf 7584210993) (lf 7969930276531855818784) (lf 7584210993) (lf 7584210993)) (lf 1116978477548142603))))))
set_option maxRecDepth 524288 in
private def p28628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cda338c63b0ce10176027805c80b3013c02c405f809e017a02dc04f00b501860278060824b019c09241bd80a606f203ac06500e9079e03481e6824f019c093412980ce04a2182c055060901c6032807086d701ac1b5430380aa0c0a184c05506110c1e02a83068387014c0e141bf80a606fa0e0c053038103a602880e881cb014407240e780a2039a071c05101c50da6035836886db01ac1b6407380ca01ca3d9c3d3070d0dbe035836e891718ec24547af8fa21f0a3b7c7d10edd1c963e887248f3b1f443ce47518fb21d4234fc7c90d3d1dd63e487748df71f2437d46d98f921b623cbc7d51e511a663ea86988e8f1f543d7472f8faa1d1a387c72f0e1d1e563cb87948f031e5c3c047718f2e1dc23b5c7970ed51d5e3cb87568f531eec3d447558f761d523cfc7bb0f3d1aa63ee86a88f471f743d1472d8e5a1eda3c5c72d0f151d8639687608e731cb439c47898f121ed237ec7890df91e1e3d987868eef1ecc3bb46f78f661bda34ec7d70d391cce3eb87328c471f1c31147bf8f8a188a354c7bf0c45005635480148d471a8c00a469f8d3e005234ec69d00291a6634c80149dcb02bc0288ee49d8319547604ec38cae3b0a213c63d084d10ae31e842a884b18f421244298c7a10a2336c63b0cd919be31d866e8cd7195474f45438a86008a245c48b0cae19aa7adc5c707591ca637087289eb3101c2614f578b8208727aac5e70d293d4e2718a4a8e9b1cb43a646e78faa1b9a7a8c065012a07fc01880709e9f029c0714f4d803e0bea7a5c18b03653d2618984588d9f00f4031408f8d9e023a7a3c4890a593d1624f852c9ddb3bb403a46db8f661b6a7a1c3f10c293d0639d86b29e7f1ba439e4f3d8e7a1d263eb87488d93013c04786c90faa1acc02e8005036d3cee0278f3a9ddf023c77780e49e77016c00383029e730cdc1eb4f37804e01d2350c09b0d413cce02782cb1e653cd60278f3386560c12366c6cd011d3cc63ac83d88d9b1b3435b805c8da71b4c0474f2f809e0392796c25f038d3cae35b875c8d430784198804f0d413ca6364808e836f06dc0df47c18fb21f043114f278d6e1c52792c04f005a0cec02d4f238a120f72155c67d05551cae3d9872a9e431b84375470d8f121c3239ac7c90e693c7e0c6821c8e8b1cb43a24eed9dda023a78ec043041606b60c681ac8d971b2c047445b811e0f7422d86c89dcf062c7734f1b809e0244038805b1e331adc3614f1787f6137c2564f1587f2105a0f2c06903c93c4e37086f49e230a241414f0f8ec21cb43634efd84223bf2786c17b02ad3c2e0c0852c8d4f1a9c3b04f098ef612b23c8c7910a1d3c1e3ef877b8fb21dea3e7c7d10f9d1b46368808e8ecb1f643b24f0582fe0b02781c64909c61a0a3edc7dd0fb63afa780c1890ab2070a380c7c90e013bfe37a86b78f921ada389c051011e3bbc07447098e121c4c11f46c18fae1b02768ced1047d3b5e3118ed70f313bf6021807a9df71f5c3844ef982fe0b0a779c0531de53bb636487d50d7d1c1601c807a8dff00e401d815a8d571d14353c08f0d561b4a34dc6ff0e0a1a6c35386b30e863bb239fc6cd011d1a8604786c90d9a1a6c35086b30e7e3bb6776805c9def1f2439f4ef58e0a1e243a14ef3831206fa778c2cb086e0c22389c7d70e251a96352808e8dc31f243704eef8dc21f2436646a58d4a1b3a38bc6a70e2d3bb600383049dd7175c4f74ee9829e3b3236ec7d50db93b3e02c808f1d9e1aca773c26f038d1bb63d986ec8dc71cec37846a58d4a1b8c0714edb9db61bfa772c16701c53b8e3ea86fe8dd31f5c374473b8faa1cea770c6f102ed3b7e0ba808f1d9e1bc2381c6e30f661c0a76ec6dd1db71f543594ed98de61b5e3eb86d69daf1f743df4ed58d4e1c12769c7df0f4b1f643d241b78e0a023c35386d0835f06bc00c81b69da3023c3888ecf8faa1b22766c04100f53b2e0c581c69d93062c0e44e7b807e39ea763c64108be19a2762c5eb0d211c9e31e82ef09aa1092357c6af0e4d3b0e31e84810cdd065e0ca81970c713b0631d84970cd51ac635887da9d7f1904341471b8fb21c6a358c6b10f9619a275ec64d060210ea75dc6590c760a2c3374eb98c8219a20d8c04303613ade32586828e431f743904eb58a1a1d943ec878e9d6703540ab4eb187f612b2757c63d07fe120c26b80d5084d3ab61e6860c9d570a7c4764ea987f21062753c657091e3a7a3e1c7c30c451d9e3e887669d4b194c3484ea3808e06c2750c7630ef31f743bc4e9f8c7619aa356c17f0a5909a6356872504d13a76311877d0fa21f0a74dc43b0ec61db63ee876c9d330a5c14c825703e13a5e28687918f9e1f443c84e9588c63a4e1fb84169d23005c00f82f4831f063c0c6829a9d1f0a6c6bcc18d03e135de15782969aeb35d46bc83291aed35d619e832d1ae90006003800300020c9c219830301ca3a363a08e8b8f661b8a744c18f032218e2743c3cb0c191e0e3ea87829d0b13441db4671893a19c2741c5c70cf13a0631d86709cff18ec329866e88b71f543ac445588b618bc22a4e7d8a2e19e273dc35300c539e626c86788f371f643cd4e778b8e134433c4e7586ce12c2739c7dd0fb539c606081329cdf18cc31781c70ad539b67368c0708ca3092736c46908de2fda202c6450cd1100e2018405004539ae26f83fb095539a61e883d517bd) (q (ReplayFast.packedGroup 6 0xe343a987671d2a22142768fa5201b0ee42924ff1a07a21d4820877d0ece204445a8e95110a3f9632b8e9e8ff3403444e8ff109a2131c269877d10d222443fc876705ba0fe47f2841aa01b019c035806508da410c7ed900d11221fe42658869079e0b741c487530ece3f9420e504380d601943bf8755208622442658869079e0b741c450438efa1d9c23683f9082e410617088a6a07b13d445b806700d6019481d8891207a13542678869113a40fe1e790010efe1d541c5503d884e18bc4088e9f116940ee2648401084d40e63e68eb890232044453503785c60e32259c4e7096540d61fb8765082d40ce2008428a0631994141502fa0324082816ce870a4940ae1f8852ca0531ea42d3502787fe109a408c58d1021409633280ef0505408e0f6829aa043173c2d2501f8c5619e280ec17f057d406e2658373097940663d1874ea02b1d94271900f8f1e1432801c04100f9400627084ae8b57019c03583f5080216aa7fec7cd0cd13ca62668841825e12fa27ac4f50efe1ea44208f29201e400a794c4f50efe1ea47fe48419082227426990088b5712c444844f58b56210444e84f51e5218bc7c94f298b56210444e84f50bde1a3c31285ab1082227427a8ff10cf240542e28891104a12fc150812f0ff11d4606a842689eb019c03584dd09e213d4448888507f612ca2d5c8b3108222747f8806b00ca01a480a889109e23ca443485ab097a18bc34785cb0bea22c42d283bf0f5614943ab838b07a2127c42c45ab9e5221a480c88751082227427890010ea21a3c2d5900e8ea301ac032863f0cba194c44288b508ca19a43e68751071a0b8c453500191620f14347863f0cba194c44288b508ca19a43e687a520013ca6420889d09e23ca41b884bc9e530dc4420889d09e218bc34785cb07ea406443a806b00d23ca445885a5077e1e9c292876708be105c16c8ff707593ca63148f28a03322cc80c8653116a16144535019908222742788401097a0f143475015908222747f8806700d63f6c25784b110ea13741fa83fb110a197423e8453077614927f8c06700d6131c2678ff0a01b019c03584d7099a3fc64488fdb10e93f9e12282c09fc307b42da48419fe2019c035900d11623f8433c863d0c56210443a88a7053e3fe43fc87ab1aee1e040978fdb11213f867f88fe700ce01ac7f087ab0eae1e0480a8891095e137480bc2af0d2540560358065099a132c3fc886905423ffc1c5882511660f34809c2450c293f8680688b11fce01ac03485a50b963f82808c11102ad40368068ff1201f0abc33c862b10820a7441281ed052940367f382af0d22179c459900d201340243fc500d80ce01ac26b84cd09b221d444888691fb63ffc805c7550efd402614f88409fe33fc445990078b8a3fd27f8cff11ff940162df9003916240067fc88a69fff01ac0328fee9ffb229c7fc8ffb916217047fa4ff980d601a47ee4ff180d601943d587571fe23fde2e38ff5904a3fce14e88409fdb068c4084fe79fce19744428653116a11a431f863100ce01ac0328d771fda224409787f90cd21f343a887a51fbe22cc15088250b8e3fc64348fef87a60e2a7f6c4691fd51a2e34582969fcf19744428653116a11a431f86250c62019c7f388911fd73c5c7f4cfe30ef93f9e4428d770cf204bc26487f910ea0fdc33487cd0eca10647f2c0c910813f8e3e786689fc30abc3484fdf80d601a42de88a711623f7629985a69fb70fe42584fd980a61d0c77b8ed50e7e002c0df4fd780d61e5a7eac4cb09853dde0ba8f7700e13f4e022807c9fa3011c0d94fcf8d821cf26ddc09d0122026c6dd4fcd83c23f2e16583311f930c147a0805c9f8f014421b8ef11d1a03a27e2c6dd0d7d3f0e09f80709f83089c1544fbf805a026c0f0833b00b93ef629e85b29f7702541c1803300e93ee6269815c9f6f00b419283051f6b3d0402d4fb3898e1344099801700f93ec601c807c9f5f171c1da4fad8bfa15442ee4fab893e14aa7d4cf83048d3e9e0388f7702ed3e9620384c709da12f27d1c09700660e1403a470983ea061c384451f8a3e19e27d0c02b00b93e7e013813900e5150e2a285429f3b13547cdc63d0cf13e6626b86789e5f08547974f978f5e3e563be84aa9f2717bc3474f91853a032a7c7c65d09ea1a4a7c6c027066e0e147c5c05b1f133c640394f878b7e16e2305c60b0cf13e16117873e9f07170c33c4f8188fe0ffc3934f7f8a160f5a7bec2c706053dee05980f09ef305dc0398f778d821bca7bac1bf00260c127b9c6d90d853dc619f850b00c23bfc0bb4f6d8db21b047b64f6f870a01ca7b6c0cb053a01c27b5c02103653da628581768e07039438181c29ecf039474586a29ecb0b3417a4f638c7619e2789c507086205dc78980e49ec310dc0744ee18f2e3b82798c7971e613d7e2a381aa9ebb105406646db8db61a8a7a7c2170cf13ce635b805c9e6f0b1c1824f2f874e01fa384c2230e12079a794c5bf0cf11f5e3b887be8d5f01c43eb86c28c471abc3114f1b874a01fa780c2cd05f13bd60a886789ddb0b4c16886388fbb010c10b83ab00fd1f6632e84f50d1d1f5e35b80588fab1e54286428581f609fe13f863105091f4677a83048f93019477641b780a606da350c06b0d411a6e02a869a8f8f027479c47c580aa3c023e1c0651e351eee0b08f4e8f6f058479747b580ca) (ReplayFast.packedGroup 6 0x24c7b950f183fe01d2877c3a907551a9e35383daa1db190c33450eb8d660162874c189036d3bce1158ef2a1cf171433c50b3839e42ca872c16102f1438e2f88690a1c304bc8584e6186820d0c73044878cae121c74f50df8e823bdc745873f001203922b6c6330c5a11622b4c56d0c5a15a27b9c13f1ee50eae1d586788c37188430d843aa1bb190433f50db86e616ca86cc2cb06d1414e0b39052a1af132433c4f7380e63dcc0664fc9802600147e450d58ca619b2869c2e90e661ad2868c3f71d79433e12282c29f9f3f3c03950cd8cb20a2c3364fb7858e3eda793cf27047d432e39982e6a193194c74f50c78d0643163ea87e4a18713340978156a1830abc16050bf899a19e285ecd5f03b2374285dc1d503a2382a85cc64d0fae3af285bc019038d3cee35c874106563cea85ac5af0b6215927e0c1631f8142ce11281b68d371a6c0df50b184a20a5a857c2c706420c0a856c233037d42ae1eb8f399e721d72854c5f30a7a1592853c193041207c42de8246a14b197c34850a3832e071a094c4a902514286028816f0da1427e11581c2a13b064c0f85099a132426e1578f8ea133190c3228b49056618fc27b8692a12f1ea43bf509585120afa849c5eb0cb61a3a848c4d30a51423e270908f0c3a18642d08ed30cfd423e2708e1d210d104e30e84130a91423633b908b82b2055c020807ea1131d5c3d0508789c212aa7a6c0171e9942166b58e2d064a38ba841ce271c62167471c5081893619ba83fc181057d3b1632d8ec4a0fb1954336507b87d614b283cc2e320ef1efc83ac76b082d41ce3b587bea0e30d9c735506f89b20eca6e5c48d08ad37266e58dc90272362223ec4cf08fa409a836c5e10f121b42835c367095541a61b385a6a0cf1374256426984d21f82832c4e109591ed6013805b1e321ed2831c17b057d418632b866ea0bf1ebc3f0505d846e181282dc19303914166022807e933326944cc82df131106660cc819b0c71415e03482230da141562ac8306a0a702bc7775051840e01fa827c6470d0141360f882470b7a16ca3edc7db0f95412e1fc84ac9083101c42050498a661522823c38106fe3632822cfb50605410e78384ac8e1316743845041804e40fe1c08072a07b12a41b4503782ce40660578124a0133c640384f5d806a3d72803c41508e9401634e86b49ddf01447774f2182ce049479080e49ff7012c0114ff58a7e198c31c4ff38aa20c127f8c1c90032018a7f6c60104853f7e05c80f09cb3168c71fc2a303c60a5270ec7810fca1dfc3d485cf0b42185e30b867e9b8f0ab41288294916f136403c815c916b22c4459c8b312e2162458648b38b2616144b448b1963e25bc2c68b0a914f00e403f4885851a221244ec28d09363a02448c3bd0a5922162508e8090eb0fdc23084188ff30fdc3fc486988c221662718f030a1e20463ca87e48ff3118478184190e4f1d9c3f045ab8942134c29344f5899e109217ec2fd2011108e2e7868085fb221417e87ab08463f7c459442385fa1eac44284f5116e01ac03487f885fb204444e84d310b20bf4211889100ce01ac03287570f023f6c43a85ab0e4e109443482d907192216408889d09a6410a408c8a708462244035806709ea22dc800877f0eaa1ea4442881110ea019482184d9206e21a2442cfdf200a22cc7ff8868902301ac03384f5116e108c44890010efe1ea440888b50c76135c6e348598846224440888b510b2128444e485989ea22dc22f8811116a019c03584e120021df43bd87670ede1e3c286849b0946123c43a8859110a0fe474a8649063e10ea211c811116a133431d8679114e108c45984cd09ea22dc03580691fea17042e388b110d240843d58757102222d403580651ffe0e2c1c6889d07a20b64171885910ea1274412c4010849108e26684228ff340847fd4423902222d431d90070cf10e262de867885fb216427a88b700ce01ac0328389113a0bf43fc887509aa1324434903f11210bf617e8811116a108c43a84250c5e3a7a211c389113a3fcc41282fd10b2204445a863b08da19e42e385c510d20fcc45388b305be0f4472d438987123fd21ccc52d077a149a1c4c8a710b20e6440888b50c7601ac03286790b8e17142e08869116622c416f83888733133c3fc887485fb0e6470e887505fa108c7f988250b8e410a70ec3991fe620942e3904510b10e261e8838887330bf4434839908460b6440888b50c7601ac032838d0e9e1e8c6e3c8a71ff222c47f988250b8219e26e2c04905ed0e6643482fd00920b64062885900d6019443a82f5059e0e34033806b0ea61d3c3b387791d2a10747ed888508da22447d2889c85fb216481e83991b8a411c2e382f385e6006c17e4dc590b240f443a904110b240f443a8ff1113a0e6423687f9102222d431d806500d2371471f820f0cf10e6642c903d10ea3fc444e846d0ff2204445a863b00d6019403488a705c20e6472c8dc51c7e19e40358065073e16b443488b1079e0e261c490191ff10e6642c903d10ea3fc444e846d00d6019470e904700960bf41cc83ab1b8d38764538859207a21d47f8889d104a11b47f6806b00ca36cc7fb8e1ca08f216481e8875208b1fe4821c8111ec622d27fbc04507360b3c17a4ff190b240f443a87f9102222d431d867910b240f443a87f900d6019c7f88fdb112201947fb886905ba))) (q (q (ReplayFast.packedGroup 6 0x1f445087931017205444a84e1078a2304401c2af0d29145614e85148ff7006c020903306f51fde33b883c8fd313d410184dd0f251f9e40781a710051ef62ac856f05f91e4e14f829d0a2a1e4c3fe85c50fcd1e4e387867700ce01ac03287bd10463fe43d587570f020e3425782d905c6207c3c9881a8f7b1c3c33b806700d601942e288ab1ff21eac3ab8781071a12bc16c82e3112a21e43c9c4010b4b035421445159172171441444f584061c3c33b806700d601a42d2851509ba13d43fb84af11261ef43a787551ce61e4c14e87fb105204bc40587e907a614440b98159041e0f0c6f4480b89ba19dc27884ed02fe22f444381590c92085434182a31e0920261e9850c8f7b1694035870f0cee01943de47f78b4a1c3c33b806b00ca1dfc3aa87bd9ffe0e2c3f483cd0f7a14b40bf87fa89eb145410185c109ba169433b806700d60a743fd84f50e9e1d5473987790f2612bc40f812f0fee206c20084c30b5a371c14c881705460abc75b882e8fef1694415870f06fa20843fb87e907a61434230846f103a3f9441647f782fe423227ac5a510561704387806b00ca0e3427a82e3103513d603580650e1e0e2c1e6838d05b216947ff87e90b8219dc0338069101614b421584f51dd210047388da30b5a36723dec5a50e1e202c42288768a2b080c2d2870f101a1fa47ff87530e9e1d9c739877910b614543de87f710a20abc349829d10111fde33b812f108212fc26086371aee0a5c14d82a30b5a221c78188bc8f7b19dc033806b0b821fdc43b82e31fb6224c0978841097e221c1fa8461082d14562d2870f1ffe1d5442d87570f7a1e4c3a7877907a619dc033806b0a2a205442885c1117a40044494851853a019c035882f2002207a28ac677055e214434981730c5e18c428a8d7708be051c213485b8b4a1fea42bc6310529214615786950582172c82e47fb853e0a743fd85c10fcd210e14f8842901b080c33b880d0302149a421c29d0fcd20362d2870f101620344108842908b211424f885a908b01ac03283d105ba0e2c3a987671d2a1224443484380d6019424f885707a20b741c587530ece3a54244888290571fdc411482188be1c3c035806505c60e343a9879d0ece107420b825b0825203643b85c1053a206a405c4910926202c2c3858510bd202e42b859111591fde2e088a88fd3227c2e0829d10411696387867700ce01ac032829f0b4a20343d587570f023ffc1c6838b05b20f343f483d10fee0b8c4058873105610941fa840109622232415c82b0b0a228a41ec4910a491fa62d287e9101b01ac0348ff9204222ba3f4c4dd0e1e0a7c2d2806700d601943d587a90eae1e043f18fff071a0e2c25783cd07a21fa42e7883d11491fa63f4889b0b1220323f4c4dd0cee20f433f90dd0c961924421882b1d7614b40bf87e8908722242768896907b19dc457880110c20b8c0bf887d092214b2404c65b0ca60bf42bc882c8b4b0a7c387806700d6019403485a50b4e1eac3ab87811ffe0e341c583cd07a220243fb880b107a12c415783fb0d26197444047f78fee226c41fc17f212120f633b82e310161fd44468873102b04bc885480b8cee14a4292881502fe16143ff480980ce01ac26e84af1012162440684f110151696033806b00d2187429c853305fa196c15786910d26172c2d287ab0eae1e047ff84b11013202444d482b902a226c42a82e3092e21ca40ac49d0926215c17188508e1f1c3c43385c7053a208a404c4f1111d1c3e3878809102a170c40cc29d10552056404829d103120262e285c710d51c3e14e870f0b8e1624404470f8b12200a11dc2510501080e38788450406205441985c70475205640a883f0e1e2114101806b00ca0e2c3a787a31ff2210c2e0823a902b080c3878603108908ee40a823b100d1eb67f48e6a8e1f19dc033806b00ca16f42e18843106620fc7fc87ab0eae1e041c682d905be0b8c4188835224e20f4387883b096239ac1fa883708fe1092387c6770b7a210c41f8ff90f561d5c03580650b8620cc1c682df10620b8c41a82d90f4e1f3c200842508be125c23f884921da20da101c06500d2449442285c50b7a2054421883f1ff21eb438782030346201a893c06700d60b641718835092210941fa8401096220ea892c8070b1220fa852c2b12149448e2468454a243007400b81b28a2705cc2894fc99ef6048234dcfc90d35427e0c4909ea23f011c06d511d85c6412288dc29f054227d2887c587221d44662c3857b0b2231ba88bcbb5177617345e04bb58ba6173c5da4e619cc215e42c989909cc326542be8bb89aeb39846ba4e8f853608147475115955a2df406489149cc30cc47305113a21e2ec4888c593131d443e2ca8591139d443617182e1130d1abe01386aea217100425f47c9812e1f222a0c54100454426164837f06d11abe04886ae9ce3051c7385107806e0cd42a382e891bf441c88488df034a23b2884c1a103462402883c8c511aa069c463510589a6439a881c18b0399116e0f6821a844f089c051860308b501ee022807aa15b1564856510189b2057222ec6290c4a117287fc14900f943f60a48132a1671ac433f4f79805e3de282bc185216512e625c81328e1b079438690569eef024c7bb50fb82de10dc07250f9881e0bd287bc13f012601ca87ac4d7204d3de609f8f78a1e70e0c0394f73805e) (ReplayFast.packedGroup 6 0x17142e1880f02621ff42e287aa8ffb0a7c3f1d1450b8a170c40781310977279415088fc826321ac098448b83c63f721c6c3f11f5504c68a285c30b8a203c098914f0b8a4562098c48b053a122c8a285c50b86203c3f187fd11ca23ec47b91450b8a04c477588f4826345142e286730cee04c425d88e10c96092c17185330782104c1c687990f421aa43b583f507ee1074474845f1ffd0e368a285c50719104e171853304b6104c88e84111dad23ee14f848a91cb45142e285c3101e239424547fda28a17142e1880f1d56122a3f1c5c506ca1f8c47d829f11de1ff447b428b84a2371c15686590516427414048fb8b861714472c29f11c91f8e2e28eaa891745142e285c3101e0d9424589010fc60b8c1008fdd03fa07e4844420185c608023fed1550f4e1e741c647e38b860a8447d44bb8cc63ecc6e384bb0ffa06648998022891745142e2836513ee277c325848b0fc627d4775c6551ee11f8e8a285c52291122e2e289ed0a6627dc77589ef0b421ea43f185750ae627844fa88a9091627ac4f3915189c619fa407c67722a2203a481c2a1120524061508900915319dc45449df8b8a277c8b883c5078217142b4909d1b8d45c62e289ed13de15dc49f4ebb8496193c35447718f2a1dc43b5864907ee138c75d516f950e45b614e8b1aa2d719940778456a2d32c8c2eb8b14a2cf19841898452a2cb163c4b5516387da1832775ceeb13ed458624e8e9ea2bf3a4c572515d94860a7456a515b853a23d2406c4cd1019456614f914c91530fc4454515788ca11bc60f51558a72175c2d051538b9618328a8c203025e05ec0ac48e7853a290a3d5c29d11cd1d5e15089e4871b237c88e42018f4e1eac3ce8757223a08041c6514f920a0a7447848ed853a23b28a6c2a113e1452e150914993da163449f5147808601f2756c5cb1d59422688e9089071945161e2914387721832098c40b026212fa209c6690f9a1e6c3b28413082d45063188d76a27f0ee430a513d8566197c349513b98b6118461751398c623a7a89bc2e31d2544d63308564a26709447fa5131961216344b6512f8c6e0a5a450c4cd025e228242bc8570d2524962328924a25b3a747744c2388ca308a895c3c50c1944a60798454a24f19542b751258b2e15fc4e451238cc215ba885c403084a109c16790f781a2008a732c5d71cc943c627384aa9833138c60c4fe38c823f8a807c77b201d42ae0bd82c0a11f31442c489bca0530fe4814508181de448a82ec58515e92ed65868b23176a2c0a819c58d12c940a633487cd0eca1dec20c8fdb018a048c0ad50218fca19fa7ffc66108a53fe632b84529fcb1dac3d04fc98c8211bc7f48ee89f8f0a0c7e1c0b902653a867358ea110e921ae157886a9f670ab48584fa7853e24ea7c9c58515dd2ed65da8ee89f1b2c242c28b189ef30a8c09182969ee30a343364e6589ce39927b7c6470ba619fa7a7c571162d3cee32a85649ccb0c047324f238b9e175c5db4f2189460d62789c5cf0bae317a778c5cf0bae2c4a5bcc46908e62de2774c3f9210d3aee20b843b063e1432738c6531f2537a61fc8de91fb538265798aff16362c741fc846f210e37a675084169b7331942708c4e9b6318c414b4933926e23542c089329b5724046d1c58d118d36863bc878c9b37006c0d94bb58a6640a43bf48c188de107245ecfc9023d1f6e3ed86688b5314e42eb85a89173032443a48af85c23a52455cbb5177922a624e8524914312fc44fc6290cf122563588f02912740842e7888f8f521f8c3404887927a032460a48838f5e1e9a43ec1810a5121e62e9904e90ef162c58d487388da11bc5d8486b878a1a52433c76b10e9217e05a80da90bb11b42378461171d216e237846115d12146236846f1569211604e90aa9087024c7d3484182ca3c4a41ec09d1ee120be0498f789057027479d482381463fb2410c09902ed207e0b78fc688b7170422d4031806243c240ec5cf211d04a60b581288b5705f42d5481b812e3dba40cc0af1e41205e2698fb2902b00bc7e144b387f612ca405c0971f191fee0508f228f8b08bc3e247e980aa3bc23e1c0270f851f9e266882a8f7b132440a47bb805e43da387c28d21011456266884089eb01443dd438b8072018a106c5c50b7a170c40b42038ffa01fa0cdc20309ea066c2de85c11031066e27a82030a2a1fec0cd838b10320194034806b1b721c3c10688ab103a36c21c5c7fb0336019403585c504060e2c0d78db0871717143f3419b840613d43f4838b0ff61c3c1be867700ca01a440d880b00ce019484e83c5078207c4010819b06f604bc25f8d9b1b4a368431787bc9037080c27a87e90716210a405c1af0fce36aa3fec01903e11e4e2ac869a87171454387867700d601942e288ab1ff21eac3ab838d07160b8c16f83cd10f221743fb88a1053e1e4c40587fc8ff7080c27a87e90ff61454410870f06fa01fc020808120b219dc033806b053a208c4158ff9103e1eac3c084b11fb60fd4214881a905704bc26048218e1e19dc339806b00ca01a42e28f4f041e22ac704881d9ff21eac3ab854707191fee10184f50fd21c3c1be87fb102f020403f801900360dec0f8880f8cee203609784bf0c6e0a6a3f3c7e7034a068441147fb8a2a1c3c1be867700d601942e288ab1ff21eac3ab838d07160b6417182df079a21e442e87fb0fee)) (q (ReplayFast.packedGroup 6 0x1c2c570471b89023fe2385c4e3162d02c60988ad3078a200c4768e6706f60b5c16a8021078a02c41e081310c7a0d943858af716062c8c2708b17162a44cc6d78b0d153e18c43308ae91cd61dfc3c087a90fca3f7471f8eb68e170f141dc85a911da399c098870b0b4b0dec16a82cf0b491c2e0588daa8bb7069c0d2895683cb139c2708c2681630f1440188ed1cce0dec16782d5016204c42d2837b00420f141dc85a903e2371c16b801f07820d940998e9903ca0a8c2ed8a41120627ba2edc9f70542242a2d2c4d70b490e4e84e829483cb3ffc0cfc1f1053502c647681310772067c43580b0833f133c43e40b19cbe0dec01083b9078a16a40f88dc7059e0b5c16a82c500360f0431e83651266135c88584290cf2117c062819b0b5229d429985a9053a2cdc32085730cd216343e687cb0f9e1c6c3d287211fba16842ed839304961f0412e819f0352079438587011de609ac02880b10d3d0e4e5038a01140636bc3188392966f16a459b4a759d561904334829d0f9a1f3c52e8a690f4a0e4c8aa86311b5e29d2499ce5f07720f142d4837b004207c416b801f078204cc7d9829b0c6236bc1dc83c50b5224ca5a0c6770c1924ce499829f168124ce14f89329ae338cc0ea8d709e43069c4a54ee98b863e6a733c1311cbf170c7ce4e2185460a62569c4cf15a5371631a829491db04c431e84c90f7a19e42e288ed1b8a386688d89089b8b23b409884c90c7a19e42e287bd1b570a7c8ad48ed82621ef44768dab11da04c4264863d0cf217148a548ed826218f426486790b8a1ef414f88ed053a16344624b418ae60a744774b3b8b1a250259bc58d12b12cc62648401084a40ec1678dc48fef0fc43fb4ad38772125429248fd8932109a1c9c4e10efa1f8480081fd9ef23afa098c1fd026245740dcc3c5077216a2098c1310372170c1c94131837207f409883c106f60ee41e282d7059e3cec79088fd07820dec16783c505ae3cec1dc8f210b522b4c60589a70b1e2dfa569c29d147e15d45094a418bae4554769904e91fb2b44569857515491d5e31d82510cb218e20dcc1b9078a0ee42e1860c837321ac0fe813107820d941bd83b9078a008400f801b05ae0b3c2d481f11b8e1d5c0dc85a90e470a7452341b987720f142d483651b8e1d5c0dc883f02660a6c3188daf11f906e61b283b9078a371c3ab85a900fe06d4520864504960ee41e285a91b8e0d945988daf0c62198414a829b0546048c0dc877b166e12c414e83fb147106e63918267037215a259bc29d14752cc62d488fc94832cec5a08b31166e2ce44fe81a709c2388470c83851b6923f614e8a3f0ae629023abc5a9159a2b6456d86410eae23f441f8acf09c22c5c5698daf0cc22b2c3d6c4690f5938262c68960962f4554769917c83fb21ac0fe47a1a0ea1e824f2c3f7183923c614f88ec8b531714306420d853a0a7c47841fda28a19dc0fe83b910f907f68a285c50262170c1bd82cf05ae0f141dc83c103fa3cec10685a913ca0a7453f85751e42287a4f2c29d14ed16a67909186841b04c48a285c306f60b5c1e283c103fa3cec2e2802103e20b3c1dc8365041a279458b853305163c8414e8e0907f216a45038a6b0496192c8964e0994be15d450b4b179cce3c8472f85a9144b0a7453a49e59e422c5c46085a922ca2aba460caf10aea2aa2106c5c306f60b5c1e283c11e76171416783b911820832475c17b02b923061bd82d7078a0f0479d82cf07723aac7908681853a1a02106cf2111ed07f609891450b8617141b281fd225646045128b091c120b8c56141fd86ca04c48a285c5041a170c1bd82cf003600840da81f10cee23ac0fe89e51b8e45ec32088c107f23ba414e90298a6628b450182e304961aa42098763083523068b8829d08de19045158a0105c6092c33484130f9a1d944604fff8c6236be0e3856e93cb45648bb41fd93ca07f45818ac713ea2bdc5da84e105c607e470c41fd9ffe40cc7748abd05c608047ee81f903fa36ba7ffc9eb1dd227a24f2d149161923ae1b2918b06f600840f891891b8e27947ff908911d611bc14e8a0f0c8a40a28c5cb2315922c3c58289f715f20b8c23783f9082e08043b48fdd0f3e07e488e5189853e0a844fb4e5d879e39728c3cb09162215d45585185962216044b64ead8cfe3ab42864a25944a460e14e8a6ca303298414e8af2a2572c7414e8a88944b3f244efc29d150d0e4e89583931ec51a065128575150916a61fc85390bae191c8aa85a90f4e1f7c3d789df0d01397e61e8b951cbe310a733cbd717ba2f8427086470b521f7c8be4b1795f62afc5778aad160e13841e785d71ccd23de5878b170aea2ada475c29d11ed1ff614e88ea8b5314e41fc877b0f4a1f047ed87fd0b5145fe3f2917d8bae191c33f4e5f8bae0b741e78e5ea2f745e41fc917b053a23828bdc5330efe1e043d48fdd053a078c6e38a0d0496192c3df5179853a29928bbc29d14f545d612591738f823ff28b8c29d14b545668a78fc9053a29a28a7c29d14b93ba61fc85330c823ba4270877d0efe1e043d787a90fca09247ee8e3f1d7d45265778fc915f5422614e8a8e9fff0a745394eab853a29f24f2c29d14cd277e1518249052923ee2c6896691d316344b947fd83c61ff2472c123053123865328ee914e1203e31286270ac91ff609187e384920a6a098c7e3228a) (ReplayFast.packedGroup 6 0x1dec3d28199143a279c83889e2943b068c0fc895f06ce3f720ccc4e1051a066409881af0cda387c32a8367158215dc4af4721a25614cc390829d14b228dc50783fb06ce092c3288e9d1cd51c862998aeb13ee2b241b38e6b0efa1dfc3ce87a90b4e07e4824911d05b21c8456d4a078c761364146817b1f520b0a3cdcae51e2e048c7598a8c83330a340bd82bf05461384299828b03320a743cd8a551416281c32483fb0496417a3cdc28d0ae2161c8c5866d0caa28720ccc28d02f60afc15184e1051646b434187df0fca1e6c3bd879520920b64390918b0cda3a04318845f03321434091833520962a92760d05f22f52be6387862f23552aa60d78e1095033c0c75b8b46940f3c0c75b8b4891073de443c828b11062be48c085331502281c778913709ae2aa414e8a4b140219241258ec114be45f43ef87c107ea46aa760cec1142e163c4a54aa995522bc42bb896495533b0455491b38b1e259289bc88315f20a340bd82bf05462d0c3ef879b0eca3d4c14e8a2b1476252c0d2911c9ea72b745668abb1e9f118489b4b439e063adc5a14ef189b21a02732c28d20c5281e5038af49503161c1468571231619b432a8b96833318ec0cc829b0caa078c5404af99ea60a74732488394ce0a7457c48799ef218ec09784cd234a19e41fa86330c6e100414d829723320a8c84e81e3025e1334145868106e21f9c26e83cb078e449c4418a81151a0a745298a0910f229fc324824b0fbe14c43e04a8d95ca2b5438dc8690e361fe2540ca850b9e175c778829d15012a168d48ed30d09220e542888322552a16590829d1519220e2998f4f053a2a14507864f0b9a092c44191a88c2f185c2d1461989c214cc2e786850c3219fa8d8c4e109c6306a8d7c6490c962d127a9c4e11ea546b6324864b152546ae06a849b084d223e44791a98a66168a43ccf0314aa21e452851a789f214528d2c4cd025e39c479451a3873e05628d0c2e11e29467e1778b16837306e421e440d804210328cec29d143546368c6904a8ed30d9c1c3448b86ce0b8c78a8de90ed2048c3d4848b053506660cf829b003a00842068198a3370fdc83b50c9894643228ccc17b2119465e54787f914ad46563218fea9d5b1e3c3ef8eaca3270b641d650158dae1cf274ac46d202a3a528c8c2dd079e11b48c7ceb51e2946363be87671e293ab632484e31d59462e2518b30a313138c7b75187808a056a8bfc78122fd404608b901098c71734631517b8b9e192c33f5165818a055a8adc4dd0a29456626e850c8db7093c36d80caa28319848a0514d8bda18328a5d13522930f2c2295025851240928a2c31322691f8e0f187e2a12b0ab484a5141862615aa899c4dd1b5f197480b44b1895636bc2584a91880a2a42351c7550ed1049609286ed0d453a5e74b8668a017402c1c3512d80fe056a88dc3f91ce943c66e3909d0cbe24ca832c3f920c941d62cb89a6a09f1c8c56c4bf1853a288a5bdc25705292de65bc8ab5160611b456c4b7996f221442398aa496f32aac2388ace90bb3c0c75b8b4a88d711ac42e8b79209d11ae23590f120e911ae5f88c0908d62dea885c29d1cb143c62328471170d41d65d38463184d413e5fc84671705403e24d90c8a01b0f4c1ea8aa29fff135c06a905902b53fe67fc847308ce2ba27fccab508d22a9a7bcc653055e405c1e58ea49e773c5c26f900e9b5f048c6d74ee98a7217342d14eab8c8a190c5494da18a1a36842574e718786130a733ce6515f2137c5754e6589c6138456e48c186ce23026d7c4dd1b5d397661e90169cb3299478b8a569c43095c12c80229b6b091c1604dafa282405a62ec01900fd31261578e98850f0944159865f07260a1a61ec3cb0d2130c60668ed902ed306620087bd89ae04bc26183c30f792d761b3881c966f0a745384b31851a3a02390c4d70e411c2e26b845f0e15239629c85d71cb2413a30cc6190546168c25681e311c92c5e26b80d5093210aa569c04300fd29d66e38663213a24ca475c0d511d5281e14e8a6292670ab4144823a91ef15ac1e4856691db078c71048c187f6139c70e84aa90fb048c258475787f643c2390c49b0e151c6e06285a582e6055a16bc25105660a5a16ac25105660a52106c4e30a1906e63b7877c836b19043228b64826304c456983c5077216a40dc80b105ae399c1bd8b090042006c0da807f13e22bfc5798ac3059e0b54098886b163a1384106867708520a8406a8904841b18f433c84d7120a25b403781a31b6906e60dc8e6701620b5c09885a504191c2e06a842a8d03170c7b142d7826213243de80b10c7a19e42e282d7229a241216bc63d099219e42e287bd041902c609880b105ae133c249900c85af0b5c33b914485af1c8409880b11cbe0dec16a82cf084a125c1dc83c50c7a19e42e2845f05ae0f0479d87570e3639c41b2870b0d0223dc43e88c109c22c5c5608a07155d1a0634088ed126627bc270829d14622874503c2df1cb927be14e8a5e92672c5c27084e312170a7452548ed91da240e14e8a6a91db0a74476470b8e16240c4858803162e2892485cb9f183e315c7328c3c920731246188c7117662d7462e84df07f614e412590b89007138460c4721826202c439083c10772200c24d8b3091db15d450c487d955615d457e4803892e40ec740810d06c11c8609884c91dd11c2e5878afb160e)))) (q (q (ReplayFast.packedGroup 6 0x1e0488548478fca0a74543917d15051b6e2708b1b15d22c548bf8f168b4f299c06f8199108e217409186db09c22ba45038f1705461dfc14a87a903c6169a42ec4e1052e0a6c15181e310ba1f7c3f087a50b4e0a745438a0d14ae14cc1fd88508b4f2c6c54f85330b4e28141b38a81163d211e53380df033229f40918af902461b6e42384a707f61b6a57ccb1b15d22c8c2998f17055e1dfc14a87a902f6078c2d383671b6a2a0672f8ac694fb35dc53ad0891645299e06f81991832283e5408a6493ef11a48ca4973a0920d9c3cc8779095d256623f902691cb0b6458b48e181be0054101461994ce0fe42d2c9f711ce283a101c58d12e60a744ac40df95da066441c819914fa005406f8a8f13ea2a1c29982030c6e18ac1288a0d234a29941fc88510efa1e9c3f088e10c320d9c5458a551469080e0cc8a87151e080c53283f909c2169409190650efa1dfc3c087a90fca2394541885114ea2832428c24b0c961eba2d2cfb3052e2834151824b0c96417c75b4203833204bc26682970546469c547919714ae03142d2886881bf29f400a80df04a218ac124863703322be414e819916362a7c299864b234a2bdc1fc84e10f5e1df43d387e1095618641b38b1f14aa2b1a06fca7d0332005410180df22d9098e1518eb681bf066457c853301be371c84e829d1f66048c6e381e315ee41943bf87a90b4645a4130c6631265037e0cc8af9053a14cc0cc8135153e2bdc32583f909c22144091906501be29743be877f0f020a8c3d787a90fca0a54130826311ca45ec33f81e3213a2c5458f85cb176a0d9c5638a550c4e334c686844f224521462708533052e0a6c15181e31d6e2ed45028a850fbe0d9c58f85cb0eca2b1c2e1916310a2468455a420395f245b4299829d025e0a6c2668b0502f6080c0ac4b05825e3ecc54f829b03c613341b884c30fce18a426e8a55140a2c7a57cc29d16452a6631b91a494bb13848328f071d6d28162e7917b1da6168a00ac0150e1e2be400a8c49024604bc58290f108de2a6452e8a050c8a3fac6149133149d2a662378b450cba405c26e8c290c8a0a7454c4c2988de29143904b4598522d348ca8b44985319143908feb16ab0a745704b05802a2c0651f829d15a12be600a8aed83322b0653d829d161900564858014957b3c3c1eb4aa98b0a298a548c58513e5242e32e890a95030a7457b4a7f8bd6424c1de860c94d31cbc35f4a459fd2412a485c4ff202d1f3e2c28a448e1b088c38642018ae616344e14015802a080487880150f9e242c23283f714d229fc14e8a0294ff239c299918294d3005447d890b833220e6538829d16051f3e00a8a3d050f0a745674015a1e2312409782870f9e11bc00a883912160a74529490b8a66242c1fc88e7053a27fa473c64522e920e62378c49025e048c3218feb23020fdc321853322ea0a74500401588de43c4624812f02460abc755801515ca2b7429983f91ffa1dec3d287c1095a092426e82950d2a0b6e0f185cb0b4500562378feb15e62a5429983f708de0abc41c883b080a1f343b287a50f8221d420b8249049e02ac17182db05ca0a5400a81e30e9a0da42d347cf850e43c4624812f0246066409a80df0f9e211e14e8a568f9f0fdc36dc6db0a66277a36dc29d1cb21f3c50640df95d22bdc424884716362a7c42d83f709be3c5c2998651231a06e43be82db05ca037c3b387af0db621d2143d0f1189204bc0918a7d11ce0a1a4fec2890515239e53488e70a660a7451d89fd07f63c5c3e7c79b0ef90a1e5668acb07f6137c32184691e2e06e43be80dd0f9e0a1c5484a7d8332413a536c5ef0d2129a614e8a388f5b0d9c3d64a558b8639e2519ced72239287617182e116e527ae7f2911c91070fec0dcc1b909591e867f2904883f31e8488e4199833207e4387ca69053a2bea0fcc19903f21a06536829d15fd0e4e1518a0683f33a9c0fc428b84a20e4c11d41f9910606647bc8681143a28cc0fc8201949a0a7456f41f9851614cc1fd84e7040221e40fc420187f60a745168a0306ce1e6c7ca41f993d62af4567836705c612ac100877d1fba1e740fc90488d03220c7bc828b033213643408a1d0a6628cc52a829d149a280c3878a6e94ab2c042c48966946745c45764a1d94e60a745824a078c920fec27390430d051c3e32483fb09ce1c3a441d1a7099a04bc29981990c760a2c6248679110646942e483f50c6618dc14b829b0546078c84e83710fce13741e583c7224e281c54291a916aa30a4582879b0f4d281e7898c6318d1279e0d28f20910704bc31d84cd0cf23bc48cc487989ae2be23cdc24b0ca21eba0cccea703311c3e1258ec083330a2c7bc8199035246bc38788030e420a340bd82c3057e0a8c34187df0eca1dec3cd829d14ee293c7358367145e136434082468f372b845848f171cd6048c1b38abf09b2055c06280d510ea2b42390d14f15dd1c3e8d2862f1ee106a653e829d161d06661458f7910f214044418a070e4213840cc828d02f60afc1518a810fbe1d943bd879b053a28cc5298a090c920fec12587c10a6229fc32a870f0cde290c22f81a88f372b94561879b09ae2b5423081a985c63c520ccc28b0e42138409a828d02f6066414e89e70352096c6fe8dd701a63dec6f181611eee01fc6e149e7851a13845544199851a05ec15f82a309c20a2c8d686830fbe) (q (ReplayFast.packedGroup 6 0x1c8418b86430fb6137c1fd870b03510c5e5aa8a4e85cb0b948d3801501be031c0d482a70e421384320861b16010b9606382e501be005412c81a910061c8418b864115a22b841fb870a862f190414e8669147e293c1fb81fc85cb031c06f8259002a04bc2668297054606a432082e5053a225452742e595a21c6c57042a788de2c0212cd157037311a45f9419980da057206fcaed018f031c06f868082d30abc53640df837218dc06f84d7036a0a9c209819901be135c29980c70372094431b8169053a280c52d8a730c8a239c33483fb0f9a29343d2858514de397c51683670b1645542d08a1914d6172c23f8259084d05a6153841302d20662153c2a703330664063883881bf0b9406f80c70372094431584af053a28f45018a5b0c8a0fe48148a550b0a29ba172c0df054f031c47d4169818e06e41288637025e133479484c309ba0d9414e8a0314e619142d240c7837218dc06384d702d206d622f875082d306e418b80c702d20b941bd8251026a104c0da829d14c22a2441488271412138433487cb0fa639cc3ca8ebf0a1e143415282a701423b7a209c1b90c62256a1bdc6370f790b960b483170332277a0b4c317033204968988b1a818f0c5c06f80c708de4572063c1b904a2037c18b8015036a04d41bd84af053a29845448829104e290c50483f909c2239c33485350a6e1f343e587650ef639cc78a841920ca3afc17280c702d204921bdc3172262037a18bc37b1d5e1ac418b841308de0a7436dc58d128d104e00a86b10db60c5c29981b904a218ac124829d0c322cec29986410b1a239c2c2894707f228ec531841314aa28aa358c37b1d5e0c5c35880150db60c5c0dc82490a6623a4320858d12ca25841fc87c120711b6e8d3837a8b4b169433446b188de38222d2c7cd0f961e947398fdd11da3afa1bdc3170372094431882490c6e46944ad87ad0d620a74423837b0a66169432085850b1a1b6c50589ff1cbe0fec4fd87af06ce1df473546db91ce0fec4a445a594b20fec2d246b18f5a06e418b853304a20a7436d858d1282252435889468c33186452447ad837218dc8d2863112b6217412883170a660924819858d10d2161426b80d502f6055c09187ac90d3135c755894b15d521760dc8637234a0c5c128862b0492066451c8eab0a6625342c2886909b2295442e48699d5614cc434886787f245ca42eceab10ba2b5c573812307f205ec0ab87bf018a219a4a6c533159a2b742c283f715ea1efc52a876b1ea50dee234837b14b112be54c81b8883b168484b84ae862f107475780de84b3096412b86350c62036401183170ac9107606f84d70a6606e412882490c6e06648d2894d141a295c532865107f61ebc3be841d1cb125360cc81b90492094429980df0c6e469414e894c92b70abc72e494d89ae2a7c574865115ee252e1fd87af0efa3c5c20ec12301aa3c320dcc94b083a06e40cc8b368a8314fc2a0494b883a06e42c68933853a2532470c12f052d169e1e58564883b10740dc88fa883b06e40cc8b028373169c0dc894b08d211bc20e829d14a63abc521441d8b4e252c23781b9083a23842c6829d06f63abc4a3437b89c219ec2398469094e1b6c2808a15162e03548cf82d91ffe0bb4514837b02460d9c4b9825b1bb523862d3894b08e611a40dc88e1053a3abc26b8a1512662c5a4a5c1b90b4e252c14e858d12a5252e0dc841d0b4e14cc2c6894b053a3abc4a383f911ce2504156866513f9252e299858d02f60a744a483fb11ce42544a0470b83fa19a20dcc5a7037211bc0cc870b1d5e3822385ca391ff21c2c26b893382f603548cf82f100fe0572403c3f903fb1f343e5877b1ce607f425641b98b4e06e489847db8c86201a0dcc41d0b4e1f6c26b80d51d5e05ec0ab8123037216142c687ad8c821eb442ec9f715cd06e626b817b01aa055c0918eaf094e21741568dc7051243c4145909d1cce2bac31f827f07f603740dc485d9d56163442e87ad9cbe257c3d6896290bb21741578db490bb27dc575480790ba35da402c1e30f4a46a23edc41d0b4e238432084e10b1a1f6c402895a8fb73ecc3ed8960900b13842c286410b1a25844038805091619a43e687cb0fa61dec73987950b16419475f850f0a1a057c15280a11e6121a656587ad157121760918fea8c37186c15182970fb7048c522461b8c821f6a20ec5a70c3621748d38846882719a43e6876505c6104c20e485da34e40ca30dc5a70c36306481988478b1a0a744a5461b8b4e0054470885d0a02186c4238dc7213a24cc331829d0ae6297a423d181108e14cc14e87f99476280452586b187ee239a30dce670c36371c84e89330cc615cc578461b95e6211c3208a950ff23f7c3588b4322f643748be82a315ea172c5788295213a186c52a8d0d04ca337a30dcaf30a662b3456e83f715763d4c171876320ee15a43b682ff0c351fe65668add052e0a8c4348b430ff205cc3ef80c50eca055c26c8f5290bb169c470812f052e0a6c42e8a67053a1b6a533d1a505460fd414e8a6714a629d67818fe30fc1299e0978fb30a66239c59d485d825e078c0cc885d147311a442d8aca90bb0a8c2668641151a19a43e687cb0f4a39cc7ee8ebf06ca1374260484788d211bc5f746db88d211bc51c45a781be3abc53384a70332169c8788dc71f66427409189330cc629d427086db108e) (ReplayFast.packedGroup 6 0x100c01180d1084d20a603c906e904f18dc140480582fa14aa3f0ce29217635b2392c7250fc1200e2e08f628d63190435847a18f4238a40ec8d6c8ff313647d747cf9cc2264c5db858117851efe4e381bb18c11eb620584be8f43075c0f08d6a8e432b141e78ab28e3716e41e285b48e1f1704385c4d30cf10f86058801509a6117c0bf83e08b9316142e446a78b1a26a2305c3c706c117262c6895489df05f429340b1802a134c058863d0cf213bc2e4817f0d4e182a277c6a7002a05fc27746db8ae6161458946a7892a0052322c12f098518660ff86ae8c170054269870e89df134c1f0448b8c021a9a1b8c4f70a490966166831a840714cc2d041fd8aea31fa0fcc58b0b1a16144c9416986ce2f4a058c0b103f21634898829d12a502c6299801502fe07e426980b10c6e0924315863104a219e40b4870b09de080c0fe86190c82219c38d41fd94aa191414e83f90a6607f41fc853315421c8456442038c161b6a0b4c01509a602c4315867904a2092431b853302fe07e42e4880502d21eb410186191552190443342038f9e0a741fc837d0a66200c0fec64122e505a6299909b04b21f342c290990f8205a45fe83fb17ed05a61fc83f7183502c6299801502fe07e4269837103fa05a43df82030c321b6c38d8b3b07f2122c299801509a6239c4f183ef0162101238dc53313d21fe43ed858b142d080e1b8860b0c8a080c2c6829d0916257c320801509a60fbc38d420382d2080a322c58d053a2592305c58d053a25820b4c60b0c4a05a20fec3710a6600540bf81f909a61e843df87ad03fa2aa424583f91522239c50589fb0b0e0a9c4fc41fd86e21efc3d680150f9e07f42c2829d153907f62458645053a200c2c28ac50cd20fe40fe84dd0b1620fc1f58ab2900705fc2698b211592161c1538ab68f9f0a7482e47ad8f5a1f3a3dfc0150f7b05fc84a47ad853a161456b47a1802a07e484d82af21e20a540f182590f9a1e948d485cb095d0dc609783710f79182e00a817f09a60abc160860b05c91c8632290788e3719a4058c5c307f21f340fe876509ba3c540589192862f05f43ed42598cd2190c3228585169107e600a84d303f218dc124862b0c62094418b825914aa19e40bf870b209e13bc38d89df02fe134c299917907f21e843ed84130e4241dc0d38a8f0c962832209c2e308251e861fc85330f421c8483b81a70d622a3a3d0c4d305c60b845ba8723893e40aa38dcac716362a7c57b8b2305c614cc1fc864b20ed0666062819889df13bc794470b855e0b04303869084b307e418b862b002a134c3d6801509a609640bf904f0e161c6c4ef80151006134c0bf870b0f411c6e58f858715691c2e242907a84b30944318862b049218dc00a84d302fe19e438d872304b220144ef801502fe134c299870b0d62423c06f86a90f7e1d8c3c08419018a44040ab83a70246419c41f4805825e468c261471b82fe134c58f8587054e2ad218bc015094244e20fcc1f9062e1c6c8b747db890a40aa38dc01503f21f6c18b88030e36283c2458a35053a2b1a3d6c5c90cf11c6e0fc8317002a1eb41f2871b1705200e27685148fb707e418b916f234e005482787db07de0fac3d0c7a110060b842c387211516069c58f480397861f9e2c489948fb700543d6c17f09a63d1a3d0cc510f5a0fac3d047ad82fe134c29684850f43161c5cd47218f423c5238dc58f1355166e1a08c92862f121c00a41f9862e166c39087db0f5a07e461a8be9190e313c1fb82e309ce105c3b18779095a048c3de41f9802a05fc26985330fce1c6c24582e314ca30740fc8af68e372f6c5e98ac701be139c324871b212a2cd23f3cc5509162fb23d6c0150b3605fc269812f0f591f6e2cd872117f2304c5e785330f7a048c0978bff01be0d9c73a877d0efe1ea47ee81e31b8e2cfc3cd8ad88f7b00540bf84d30f5b067c62e81588e4300542698f630b9205fc26984a10e1f0fa42964617893a40aa0fcc3f7034e07e22cdc3170c2e166c00a83ef0b86134c0bf8e870a51166e8b7870b0e1e166c52b829d15d11c6e3cd824b0efa1efc256876b0246459420c459b8c92166c2e78a8b053a2c7a387c371141d1c2e00a817f09a632242c382a7178d1ac6324864b16951a062c789ba8c3719548b04617802a05fc26984a107c30f8429645a5853a25522cfc29d154d166e27385370cfe048c3ef8805053514de32484e707f6410c33f453589423a7a1b8c01506e213bc3f3441385c22dd218bc01509a60c5c0bf82af05820a540f8801920a2057420986250cf2172430384af89ee1a52209c2af057e405c1de81110a590dee1fb9078862f00541f082e589ee20fa12cc25900290a9e1f58f4484b313dc80b41b589ee06a62fb868e81bf0fe41fd8bf8818f425c73a4015818e1c3c063801514ee0a745844015836a3abc172824901be031c00a81a904b20a9c3908b0109c20fe4209425981be031c15380c701be00540d481b50a2a13743208669025e1f2c739868305463a620dac2e50c62092431b80df018e469412c895b09ae06d439081a9062e1904401866907f61f343e5877b0f4a1f04739837b1cd5096606382e50c6e469406f863112b606a440182590e420924580831707ee104e32086691f921f343e587a50f8239cc1bdc59f0b36185a172c2e51d5e0b9460c80df018e0dec234831686f7))) (q (q (ReplayFast.packedGroup 6 0xc5e31d845f09e62654887841113b509ae22f831704d513ce3128627062615943149148862f15dc2c6858f0b1213cc31286730c520c5c311860d061e4522311c6270c4a18ec3148b2115190c5e2bb858d0b1e162427986250c7618a41f38a8d06260c5a279c63b17722f0c208c673229a0c643128629062f0ef4229426b88be269c06286750c7618f4135831d08e211b41a1910f161a316c63b80c9126e05f47dc852d07160fbc1798c9e84d7117c4d38411018a189c312863b0c5213cc5868bb1019224dc18b845908a6037407785a70c762c345ad824b18de072c0dd864f1a0e09ac2a78622862f18ec22f86750c4a18a41898a8d18de0c5c62d8a2908ae45ac0e58b5b0376340c68683bb01fa141c2828df89453113c0bd867302360d3474344f388be269c06286750c7a11bc2c0859309e628a42278b1f173e44540be815d0716046a58fc5810c7619cc1898a8d16563a1a514c45f0cea18ec31e8b1f062628a45958524963f19d431e8b9f09de4452279c45f0c4a18a42298b1f09e62e7a58fc6290c4a117c2298459077a2c7a595c63b0c7a28a41f88a8c963f19d4339836101f614b47438c58934f189c312863b0c7a18a44d38b2b181e16042cb8c0b163e452a595c6270c4a18ec31e86290aee16342c78c1116422e0a4d3c6270c4a18ec31e8629134a26ac2c585731312269c590c31322952c7e31e8b7d0626302a58bc63d17e616344d04a3b806a28ea20ec36708392c1631e8f98960307a414d4af98be21592576c26f21452b9e027809b0446023a56ec18b1fa12b5e31e90d6885712542154acd814e05846184a5b89ae296a564ce9315770fdc74d4a9b87f641aa2d1c5cf0b45034e29e80d295332aec54c8a9a8853135c2144ac58bca3ef255dc13f1535209e3178826956f00b4164838321a62aa6048805c954f2a9c0ee81d31c512a9e70581d71c052a8626a842a953b36346c18d8f030a0b1c190868c9537369c09b8d9e953304ec6f24a8d95222a344e789db0ae2275254ac9cf12e2069c4ab41a18342068c5864a9195222a544e6857913912a562b9858513a52a462c0858d0b2631b2546ca8d18ee15f46374a8d8aee162463f4a898b1e31da02cc02b00b12a1e0f08060950300ac02d41978396072413a819694fb02bc0724a77899e3e6a53ac4a7026529ce16982f680b3076c02c4a6f8dee05e2536c43308e9299e16583049403009c02d447d940205e2213c47d099e1254090811b084e0a2405e80f094cb01a40338d9c946f39ec2964a318e721b1a517c0a11ed128b60c981c69453315c605846f18dd289e1a680629423003400981b693f70c9c7bf49e386e63f52287c4df0a1d25163e590ec8cab28d432a89448a9b25142a68a350cab1634517454d851a3a042a6849b144d1536740854d094228b22a6c66d0cae28a41fb89e30cb227ec125865514623a0422f863f21aa28dc27184a3142242e43b8854d2041298e2348a7494c339c425f4683a0be1a0a52fc5bf1ec5296e201842494b344fc3d9c5e90b650aee144817b05751a8e23087b30d463a4a412c4651049294e12d841a84d3192c1348eb68d9b013c3664a4f86fe441a526c433215d292e165830294930ce41c18f8a948b141c0b28820948702e425c4a3f82de3d8251dc2c7064228e620a82e69457026c02e4a178a7a2052509c12f225d1a2e318862f025e1a2c794443d899a04bc80843fd814e0ff421e475189ae1d4247ec4d701aa23f2505c3f70875282604c817514033bfc02d480789c2201a4fece2f086e38da4bfd00500b9243e2e282450c1d209675c90350f99208e40a81ed1b8920562e08fe08ff308a441140d38b7a034a3ecc0790ff1191626686448063025401847d181262052096c4cd02591ede26488248d4b014435243b180a2437a1d7c3b10cee0eba346c5590fa242b22c8c161129514d619b802d00b512b6415832b1d161edc0088003208912ae189848d06c1105e255897f051a2d8c20b85971655105e255828d16c625fc20b83f10b262d82255c53516c6105c25583f11656162c5ab44ab8a6a2d8c5b0859312fd105e0c084ab0fb22d1c25685910a5214b427884950942127c5a78b3d16c62cac1fd8643082e3ff22c8c4d3140114d632984a10cdd0bd602482f4895b12ac3ec818108be14b426789fd095912ae25584ad96c6194c29a44ab8d1a3e3c5a381810b2214b429584c7099e134c26884dd169e2cf44fe890f16660fec50487650ef63c5420c84ad095604dc1bf8dfe9413190c7fe4591893e2cac2c88b610bd615fc5af441783021d9420b852909e22d3c78a82e116ad105e268841705ba2cca346c1810d1a3eac2958b2b09422d8c2bf859116be424c5b04a0195360a7c48749fd967a11945a349f989c23ada4f2c4a921b117b618c85ed226925ce3178631018525862af863892bf05fc7dc495387f2106a433c1e510ce3102069c5e50b690136069804c8f5b0f042b4412d825a1eb240dc033103505a660e8169186925364d181bb1805252e05380e4928f091411041e78b3a079a4a0c43720a5037e06f89e517fd094e33182530c7123ee014805a8fc31f846b390bb1c0523a650c846f1425094e12988e891db011478d485d944629c42368a468fc321743f048e984aa008a44ac3bf0c1d21a632090b290cf138c60e485d83b6073c6b5484789ae) (ReplayFast.packedGroup 6 0x3d8615a8d8a9ea705bc1e38d969e8f08d439f4f4183aa28aa79fcedf079a37641eb41e7845e079a1d8c3b106053ce60e986cf1b013cc63b083d69dbf02740508ede9e430c7c7be4f1b9bfe355a789cedd00c13c3604f809b1dbf35fc38a8d5680b3026c02c47f98ff2362a76dc6e50e8a0c1a76bc2471b0d3b4e21b83068bc300346c283090a96416a002c797000a43aa272c23303b20f1c1dd83c10bc2365c6c98d910682027412084e507b93b462288d569d83293c5164ebf8866038c6ca8161022e35fa527c2891b111c0e164836a82db0b24527400b82da014413280090e7e1c4c380800f03850026004800b0e053ae60b081631d5735ec13d8d8a9d3f3b6c02e4e67885a10dc73341bd82de05946bd8d7f01f606f46ab422d80d208b439f40fd81fa362274eceed1ff53a6e6c48e9984e635ea70fc3270d9108fe0818d948433155418241bd9c3e01546c380a303b600ac02e86b30e763b8c10c8d83044a06140db81bd1b32097c1e583c51b2e36447eb8a4b02de05ac2168d7b1fbe35f210cce1f1b0e028c0ed802b00ba1aec38b86b30e7608642a5823f1b320f2c1e28d971b22292c21b842f1af603fc6ca423f9b0e076c05182290c02416c11f81f51b0908667998d91078a089c6cc41958326062c10c81951ce30ad46c44e6781e235ea0cac193032a0a52730cd851b02361c10c81f503ba253a72fc09d00b93966051860307b9387e19583271aae04546ca4e0b84e63622704d0b700c5380602f81d903be360c7658d808ff309bc6c447938692334a38cc06921d1090e121831d0d9d090e121809f1afe1c560898d88848717fc11981d70e321c541214747877a365a38cc5591dee1c04182801321591b266ca8451823236220dbc0a3046607541958792833f17fc2a981d7033e01a40338d85052635f20cfc22500a606dc3688ed1030606243c481f31b0a17741498599051e067a120c06b0d91089e02a83290e321fe40f081d703ba355c6c48d831b02044c7738d7f1b16058c1208ff3001a0b2c1138d910a121142120c7190ff207746c081e11aae36240898d7f03ae360c7738d8b02c618040518229048207cc02a87431dee1e2439f8fad00d2166484e8d848e33154419482290c02028c38a87110e323bdc3a387611fe60c1c2f083dd0596138c3e2cd9108a30f0c6cb444b9b1204040828d57065e3652148ce0102be05940b18d7d1b2e362c7ef844b08a232ac14890a31b050a467ef844f052636146c781011aae04146ca832f085a0a44346c3cb1b310a461489055000e3ed2148c559031201a4119805319561a3418281d10e863bdc3a28d811daa1af43e2825f1c121cfc07e8fb700b635fc6c6802502be05940b18d7d1b2e362c05c8fdf08a2112c74482911dda008a704c0991c0303f46bf4dff820236226fec21111d937262e1908c95332a646e44de599f233cc1c28cac9bb337946ec83831b2537961c2837f1b21369e04e8f391acd334667d8cd119ea369c65e4ddb858e3fca6ebc03d1e95370e285832707b936d60a78d9e9b4f10cc10047b581221ed26cfc04101b52cee022863d167536763ad874906d535b60ec80609ad3012406d4b3b859e2cea6b3c37f07b12dde33e8b769acb11bc4e04bf7813a0cfc1ee8f2b00b52d8631d863d17ee2d84230846915b12d865fb863b1aca2d825fbc63b17ee2d842328c5b034a271a5fbc63b0c7a11842348bf69acb11945814d639e1e0f62279c04509e5343677783b11a0f00441814cdf99be07640e98d6699bf380c0ef8d6a98af42f462b81d71ab930ce6838c3319be341c6198d649a0f07740ef81d31ad1337e0eb8d628e4f1c9c78a4cd3807e018a631c4a1091e1402630c5bd0bd2183262ec4d302fa1c8a20cc3f708ca106262bc1d903c23742624c6310c6a1592620c51f0c2930ce0ec81e103be3802618cd810a8e3632614c13902ed1fa63f48f3f02512be632d853d15f130761e083bb0765306e2e28f629823171c73c4c0b840e1c125fecbfd15b12ffe053816f01c92ff61718ac697f3027404d8d2297ef303c0d289aa97e7012c7b582f897b708440d74bb78132016a5dac73b0ee52d8631e8c01134606945674b5f825e3eca5abc5a900292d567a08a4a969f07b46e34b49830a2d1e11281be968b1b043dd4b439e82017a59ec73b0e612cee1cd82fa966f0d7c1b08b33874a3f4a595c0c9158d2c8604b8a4b07023f3a58fc63b161a032449b4b1782da252a29ac09d0a6921ce607887318b5193e238864e94532e7c4398b7c934f19cc30686250c523a1c1e484528c9f11cc6004623807e3c02279c63d1e01104633983bd1d0d0c3e3128629061e114c18bc3bd06c109ae33983e70c1a0f241b0420188be18ec31e8201082a269c135420188be19d431d867304020c5c27989b5135e11c42378585131626b420889b289e718ec33984f3185e15dc2c7858918662e3c61b83e7229913ce22f86750ce611c423785930b1a307c5c48c2d08230fc481643178c7618f4135cb1717f1080622f89a704d60c5c238846f0402269c2088623019225a4279857312d5188e46a857309e6235a208c95d0192232a100c67508221ab44c689c109e60802208c4110c7613cc54683f104022702208c98f03f215cc2088990862f09ac22f863b139e0c5c54689d50aea265431286730c520c3c1f38e8708a5)) (q (ReplayFast.packedGroup 6 0xf046c883bb1b260c443678cd318620ebc823899a81c3089419485551cb21d7477b87011ee9030e0b083270866030c0068d0c81870c9c0b084330761030618f8f36817f08dc6cc83cb1b2e060c02a8edf0316064c6c08d8503ea06f4386408f9b0e180c78683c9078236646c881c90316064c6c08d8503ba1c22045c16f02e23aaa029c3c71b2e3b7c6558ec91b0200ac1e483c11b3236441a081df0bfa01746d386bd1b1a1d8416683dd0a0a36541a3831b0882065c6c4401f813203f2009cedf1b260eec6c780991afe35ec00984331b2a045c6c440139dbe364c3a38d7b1dbe364c1dd8d8f010a004c19887410e8a3a2c35e80e721f6097c0018e0080273b7c6c983bf1b320eec6c783b900160b2c6c8400b86623fca004c1651fad00160048d970d1a00246cb808b000a004c6bd801f014a002c6bf8161078636440358eee801700246cb80531b0e00140098d7b0182360c045801f01d2363c2ac800b056e362a029c0e91b1e03046c185590012365c0458005002635ec00f81d7011e05846bf8715077a355c0db8d92800b00246cb808b01d2363c0098d7b0182360c0048d97014a00140b080e11afe1c541e58d57078636646c8855905960ef46c98f350e823a2c75f8d88800b02fc0098d7b0182360c0618d890456362c0748d8f08663654028801f0e7e1adc116800504f6075402940058182360c0028d7d003e1c6411f422d83760c040308ed08457004c6bd80c11b060994061c0131af6007c05280bf0d49030600e8a4f038d02fe0048d9700d60f0c6c8408b9dbe0ef46c94009803a00246c18f2d0012360c04580131af605bc0748d8f086e00146be801f014a02fc3898069047d02fe00e80c0811700246c1801d011602fc060c2710a96072205fcd8b018203a46c780a5002635ec0458a3f0dca1d140048d8302de10dc0028d7d017e007c00e8713001a0c242a5822b039a366414190310cbe19f444540c181d2363c05280131af6022c51f86e50e8a1b840048d8302de10dc028801f01821c4c11685e0818300146be80c11956065c2a58270811700240458d828013004c6bd800904ca030c6c5400981d2363c2258d990ab2004c6bd816f086e007c052827100121c4a061c0c30ab9112e0098d7b02de03a46c78437003e02942ad822b1ddd030e0098d7b02de03a46c78437003e029478680c31aae1c546bf8eef00d236140028d7d01d2363c0098d7b014a0a4c6c58265147e1ca47e040c39e1a004c6bd816f01d2363c21b801f03aa023c2ac8d99018608ae03583c51b21030e0098d7b003e05bc0748d8f086e0294777408f9fb2284418440538232355a002c0051b32156c0028d99002635ec0b3806701d2363c028801f0da61d141e283cb077e36446cb8d93059610dc1158302800b03a46c7808f1b0615640098d7b014a001476f8d93077a0ee46cb87e91b2100160748d8f011e360c0098d7b02ce019c028801f0da23b540618d8703ae014c85680051aad030e0098d7b011e360c7b480c2852309947b0427181d2363c0098d7b014a3b7c6c983bd0772365c40f8d90811f007404781c88187004c6bd806702ce029400f86a4811f004c07481230186156c6bd816700ce363c028801f014a023c745808b147e0f2c6cb40c392e631242b286330185067e1dd8d9281d3004c6bd8f5304e2360c0098d7b01d209946c58d89033e09ee15a8d86833f0f2478680131af603a41328d8b033e3662138c08b01d108fe1498d8481d30f1c6cb80131af605bc1dd8d931dbe029400f83c11b2201ac352408b803a3cb2029cf0d0ab2415c1218d808027004c0458d83017202f476f855b1b260ef41dc84c500a635f476f8d93077236441de8d9709520eec6cc85691b063b7c6c983bb1b1e15644dc405383b23c6a009c27b1b16004c6c482710521004e13d8d8b0116360c02980b91afa019c00f808f0da21cfc3768ed51dee03a46cc844b07820ee46c78d930ab208fc00990ad03ae15767388d86847f0c1479a8327047e355a225c0b91afa019c00f808b1b06014c04786ed01d2366439f8ef7014a36440948d97078e363c2ac82cb08960c12074c0a507960f140748d968ab73b7c1df8d9284f702e415180bb052d022e705808a84ab15742b1863884630f246cc408b803a071a00fc08b003a007c0e340e98252364200fc08b003e366411a87f8811b08c4074401f8116029400e83bf07920f2c1e28d931b1e365c6c8801f039a097c115808d1af610dc51f82319d1a292a046c01d0116007c04681cc84570cac70f8d56811b095405c827b052d007e1e48d8f078a364416583cb1b2e0efc6c9808b014a007c00b8cab0a960ca4182873d0dd23884094808d018235f210cc81f1af502362ad89608117360c1198d99078a36441e48d8f05960f2c6cb872d1b2608ac6c282251b0e08c46c5808d0116029400f80171c420a4c6be84a902521bac3778ef70e9a0dbc2cc8e8f1b02061434f802b1aae387c10c472d84660efc6cc47078d1e18b42d9459d82e20a441388d8a81fb03f46bf44e5879a36446ec8f3f0b3a0b246ce43198aa608cc0ec81bf0e0e1d8439684e4838700740e18d7b063203c20e1cedf0a9601447a981c31b06064c6c28069045e17f436887890bba16747b541c39ea6070c0358f6b878236420e1c23300a23b7c0c1873f0e02070c7b4c2651b12) (ReplayFast.packedGroup 6 0x156e2ad8c7f0bae32122adc5cf0ba631f229fcc831912173464344e589aa1092262c4d30a59031e1b380c70b4111461ff9027084a012417b82cd01ee1162225c5bf1cf1110627d9016883f00cc1738a3100e5086602a821887630d541794319943a2e0416f8bcc862b05840bb428f8c0e19e20dac65b03690a16142828f13350c26556829195460b8c552428f93320a1416e898e850b44344cc42818b9e46a213dc28920c509e614482ad050a0afa13ac507085e0c0c5da847484e7196c34942718e7a0c0a136c33904ab291477f8bb6848728bc76c8f5c848305640208156847f011c021815a846702d40994231891a3d22116c86718d508ae11585710af6263a115c9910b0e2722113c5750b0627320fec7cf223207f42c5857f18d907f688c81fd18ed087e2df90da83fb44640fe42198d56376a102c5c51b9107d62e081ed043d079e2de8ac501a60f0485a41cd8cb219ba0e2c5e5142d070e2e2901283832a2c53883d3146906f626f8c38836f30fc8d88c528357091415e419f86ce402c54d41978b7a29cc2d9419588be1d420c9ca03053a2a5a0c4c3c30c8906162e081ed0b7103a61b98f86817f16fc2e38014811b171c414408b8c6a18b41404053813e06da01ec5f9078a16e200fca2d04a2416c3318f10800b0014786808b1b1e007c1e380531b2d007e01e8d57009e0014786801f1b0608940458d8f078236440ea8fd70e2202346c983c91fda3662047c02d066e397a046c08b0776363a045c01f1b06155401e8d57000a07541128f0d0329007e00f8d9307723644046808b1b1d023600f819e8117007c6c98747003e364c0028f0d007a355c1df8d990aa208a4350805380a6362200fc005046e00f46ab81e1068203a40478d8f044e366405f83cb078a07346cb8d9104be022c74d8437011a292c00187450d7a007a074c03d1aae0d04002860303c20f3411b80e91b1e15841888613132503a62a5803d1aae0d040028f0d044e36641e28d911e661d1435e8a86800b00146c340538b3a05bc6bd401f8656397a009c1d1030a00ac72f81ab0dfa1aea002c03d1aae0014009854b01d206246c18ec9003e360401580531b1e15441988d9900ba0f141e586b31b22365c39d8a4b1b1210dc74c8e6680a700f40298d568313004c2a985551b320f246c740fd80563a7a009c03d1aae001465580fd031207640ef80e91b0636046c48ecb031609d41398ee704da004c74e8d8d0676064c7db8d8e832736346c58d99078e0f041dd83111b2e1a5c1d78dd916ed062607e8d99032606246c14193832e03f46cc803d1aae07046c78c49066206f46c983b9077a36446cb82cb00161d1435e81931d963604015805e832700f46ab82cb00161d1435e83310cc6064c02f41bd807a355c198800519563b7c0de8d811d96062c3318e9d1b1a030401687450d7a397a0e0c00507760f1c1e083150622364c6cb8d910382009401181c503850706035803d1aae0eec6c983410bfa3b7c0278cab1cbe369c35e86b71b1a1d843fd83dd07b235fc282837d05e6365420f825501fe35ec0b786cd1e8e08bc6c5828f1b09065e01e8d57032e360c7648d81003e06f46c780538776014c6c941bd807a355c198802b000a3f2c02e8d910d660f0c39d8d97060e3b4c74d8e66832f03f46cc8189846600f46ab801f032a363c1dd83c70782364c6cb8d910bfa0d04120831902d605c40c48d7d047e362a0cac3310d35007e01e8d57003e004a07ec03d1aae0efc6c98edf06820f241e28d8f1b223ccc3a286bd032a03a47e5802b1b023b2407e8d8281d300f46ab81d903be03a46c14195877e364c01e8d57078a36441e48d8f1e661d1435e83cb1b2e0d0476f80fd1b06157c02d8193807a355c0028cab000600b40158d8d1b023b2c0c58e9d04be09e410c40fd807a35b46ab403d81fa152c01e40fd81fa363c0c98d830aaa00f607e8d8f007a366438a8d7f077e0f146c98d911dbe0ca41e582cb1b2e0c140b2850914de1d020c9c03d1b321c546bf81cb03923ae400c8063077e0c746c98195032617ec3018ed683271c546bf803d1b320efc6c983cb1b2e142476f83dd14de1d7a07ec03d046103a67648d80807b00f42a585511b1e0eec6c985531b06416c6c287151afe3fc418e8349069e36346ca850b0782139201ec0e901fa364c73d84511b2a00f46c181931b02074c54e419381fa364c0748d8f1cf6363419182c7060a1d0c76a8193007a360c11981970486361c6ff8d89052235ea0cbc1c1213e075c0e98d851b0e360410283e7048d00f601e905b1d92065a01ec0e90b9600142b481bd007a062c011853f0aca198c76541bd8b9603a42b48ec1032d06de114873e832f03f46c98e7b186236040c980e91b1e363419182c7060a1cf477d8d851cc2061c1dc83e71b22091c0f981e6832703f46c980e91b1e39ec6c6832308a236543678c31077a365c2178d89020211545c440fd8d9203a46c783290bfa3b7c38a8d7f1b861d7477b8305060e0b2c21787c481d30eec1e08d931b2203a418886cf19a636341d7904718620cd45b640e98b960eec6c985fd01d21c546bf83c71b2e142407e8c5f0a560d3c79c8ff11b0503f62e583bb1b261c546bf83c71b2e142407e91530cee17140ae8a6b054224ba074c7151afe0f1c6cb83bb1b26142407489d3138603f65a0852881d3))))) (q (q (q (ReplayFast.packedGroup 6 0x30b41288aaf05ae0a5c63c82a314c52abe091812f13ee3112158c2b1155d2c662c98b0904a20ab47d990e1024626dc4fb9025135d190632084e110d217f474b4935926a0a7c5854b118cce0a7c45a4b098cce2bce45a829f15e52bfe62c859313812bce49a859311a9269660685931349232e4a182a111952b9e14f812495cb0f4c5b74ad58be6285a568c6a509c2139c5c347ad80f213640ac459d945a1eb224ec17f0b3a12720adc4d902b525062f9894121512b0e56188ca958b0fec7cb4ac3853e257255fc77d1ce928d62b1863d09ae28d230dc4690c352ac62c08baa8d27197427d86929447288c14e8ab4955f197c72e4aa992322a9614f8ab294432884552838106fe36f2552ce45070a36fa510cdc11ca60e0c72341a98cba13fc0d444af9ef212ba4f0c29d1441184e8ce8aac895f07e414ac4af055e184c12285ef0d221a54318862d09fa0f0c14a8d770266007482646138bde1a541de8612895f0abc25788f9048a005438383c31ea923e615785ef12b61a5431683bd0e1a2d5a257c2af0bde12ba471c29f122919c6338829f05422782338c8f9053a238a1b8c49d077a0dc2278c4f10ce10dc626983709547246c14f8ab4953b134c88283890161186e26f861a952f2ec48888bae922f3a0c22583e090fb2abc14f89168fb3171c7b1415b80f21f640ad836510f9297e26c8a5e932316342b989908e0f16f42f3860d077a1c1a206c01d08192a2632d90e2950f12a45c24a7d83da37140c24a1394261912539c6370c89278e539829313c529ce2df8373079616da074d01b0c66132c1b980e905261302209cb8308262ec2537c5f1142d29ae1e185b28ce3405c31784c70ce120364068f2914cb07a42054a598b863a12527c2c705cd28fe0e78c94946b0e2400a4a319ba2357c0e88dce943b11a430d4a1989be2022042c08500b5284676e869a940705940bb4a0183de0a6a4f9c049230d27b62e0901f20452406478890113d923ce479829f13e527c64f88a0118de163c5dc4a018b0615dc5d849f1932a273c2ba89d4939318d43188637214615aa4e1c1c303f1266601d806292e7045429447e78fce0eec2b086131c1218348538dc692db19cc30649619f621c142688f5a86130c2456882dd157d1f9e70490cd03f31f9c0fc9113175e165c4e647e78fce2f0c54489da8fcf443c3f39112928f311c2708c5a92830f047de492f8692018a482cedb01c922a66398c2d188a2a6c5f1489f933e2fac2c48be480eb0e041eb8f0f00e9224603389409117316c63d8c7718ea2074623440b88161024011487788de26a216dc46508de26b2073cedb01cd04ee017813b207d0b5615982d505b61a42435c3a91fa520a60c283c51029209602181b2903f39b46338c3708c230523fccf1301c91fde02e86fd005200123f4c1ed1ead1f6e218869a8fab2dbc5e582e117c11f3e04d81e11e4e3efa3e2c4e109be2e423c8c2af052911c6238846f14311dc66418c890ae231ea3a8c43314951d36746869a8ab70c943a6453f8ab614fa3a6cf7d005a2d0a1d9d0d91e7a292a03dc3b300f60eb23a3c6f50dc21a6a3a1ce911ad102ee05d80f088770fec273843a8e5b1ac43288b688e53137c1e7819e8d43219c62a4661819e035c01142ab82be1a820b8c17105551576225855c8af7118c3b842278af6089a118c661046109b6016826c81c3075c07040c38142030a38cc0a11b851c5632491508e2701a4573471181362a1a213c181084d1c362de8a588e070dfc381468d86821a32384c207048d1c060488a008dfb009c55446ef885e42ba376c5c5128d1b4e0a790028da3051c11946cd8b7a2b12364c06514c91a062c386808d5b026c7e642a789a20a9a355c58b22491a965c28b9d09c62e4a350c09318511a6e0b38a7c8d2f0114167839b05ed0aae11a82aa8d1b00ac0ef8e5e8bc316bc6bc448182e219f483640d181b203442a044518902114476145b989c6431a2b1c5c5160915766088014890b135c7594125824a158c572868d163a121457f84e30aba2c642dc85e08d1b44c47bc8b1a896f18dc3179017096e35da338c86b0979186e3c890ec8c2f1384863455d890a1574303c90f077e070a2f0d18b156116e62428aff07aa0a342dc87e5231241f458845b9890a2bfc23387d48b43100447e456392da3a9c58d858d1611144e2d48fe7079a144a242c96d0ac62c6c2d08b110c362ac42428595163116862428b190afa25b22cec4d31121158e2428f8c8abf134c35644ef87823d6a24ec4d309dd124615682be890b221458d84851562162c58444858922127458d84852126461224ec49111521272242c3f10922157c33b85c30fee158c2928b0915862b543e6845f090a0b8c3b2915e8abf2c741f884910abe183422f84850b962b942ce8af309ce21a22cec4c7078a227c25e455f87e2157c58e85ef0c19157e24e83f1092214942678ad50c1a2c6c29583c906b20d8416c80fb08aa157a24ec3f1092212743388f43057214aa2b1c5c50aba2c2433b8b1d0922162c55883f11d8e14922afc82515c912461f48e870cee2c2427b855f0ac6124458d86171562163c4b6449195ca2c742e18ac3161216742c58ab109222b5417188248b3b2c2433b902b0b162ac22b1c55f161219dc3ed8ab1090e21da2afc5c513e205fc15089048abb27c415080151209) (q (ReplayFast.packedGroup 6 0x272e53e83c5104500f62e081ed102a17cc01e49658b96208a4a7c0d112ca253c0ad859d0cce0a7445a494f82b616742e4c5c9129e164c53c448b8452122a4b2c96513ee25462b98951053a25aa026c077009901d604b807484ff371c7d9905b04fd23ae26b88ea81170a24045427f9f8609fa4e4c3bd13830f2c308415582aa081c16049bb9c422c021c6c181071923fe0c0852a91a727a415088fe8f570a7c46944bb8f5612ea220c65d088126be5e7806f148d26966178c4718ea2a6c5f2499b820e0d8249ec589127925fe0898a3692f70efc1de8694927f236c4cf806f12ad24e65f28c4706ce31d249ac99f0b122faa498c9d90b123212493c9ab181e162460a492580862c4248eca4714ae11845384917a276303a489cc23180923f661a8c6508c2304a16dc2db138e26d423089aa91d324c44918461124d239e60482e317bd12561e88494918b19243238c2a8827201c20948ab948e2f3c03789228d0f1a1c53548a9869a116243bc5e50a7a4512434c463124515fe40388690afe244a439c12f099a10241bc84c28c9f28a4327887290d315fc83a4807900e303c16e82e117c9201e16f82e1179d1dc673488068af315e43b8486798ca138c61a485d8a7e395a2bccb190af2161463846a182de37ba116c867045a1a8426f8c3a839f356c0e78d5c8d571aac4c6480797862dd41e98ba68fa7255c2c78a7a8b3b1794366859d01a51aae27189968b6b16d46b545418d5615023e6c7cd0aa6155472847cd9c5e154471c460d8b7a18341dc85b28b6b38bc1958e32807b00f42da47c580920be2132ce431bc6099471b46a595a21a943e28ba88f9700a401380048d57445c355472d813205e20decc2f188e139c63d41b7837a06da355cf231789195e1e78bea836f309463484e7036d06f68d881bd036d098e73982628a8322ac5e042539fea150412946438716088230ec61d083519061c58d6a88d3027402d446588ca2b2c2348ace892b0f545ee440581221012213c495084d168633381f889b3136448b458b8d5627c209dc097027512b6321872c8877192421d44ab814227ea239c099095911c61f78a5884ef12bc5d940bb84ee02ea237c04f1d9d1146027897e8833195c228440580662922176c85d11d211c42398a3c83530bb423784691239056e2c5815b01ce24d20adc8c502b62ac44bd815b918a199c54688c50b16199c0ad81a90b1a24d40bd8b090a6622d420288770d4e239c1fa83f707f226cc4dd82312186191407a83b90955101633388c50b16056c0d48935116a2c24299858d163623f453183f511cd06a60ad88c50b16316449a801502f606a451289c9080a2abc3e687650ef612143538419018a430c45b8c4509be22a20d4cc5901a23abc18988770d4e24fc0d4840518f21f2c7398807188a14545a088e082b723142c585850b2624d400a89c1139605ec32089af152243b43e687d30eca1dec3ca85a1134a0fdc749841905b203140ad89248b43467c2d0899b143226da320c5930b0a27047578939035227442e78641163a21a25a1c7250845056e26f815b1012266a201c40311f92d0626e8262963b456c4db497b8b261614068897a96373abc49a455f8b9e1c52213c0d50abe39ec2134b1998f215cc6404b11842201fa4e4c9b30b1a30b2353c6a7181921de4e4887708de163460649c993923162584c8c518e616344eb4aff893e3c2a579c1070a590a9e0c082a684e70abc1394adf853e23323d5c29f0f551196237846515bd2ac60688b590b1a2602548c9af08d22702531c9c508d226ca49cc5930b0a35944d246db92721b6a49ac8c50cce24d42c28af2926b231449a858d108d289662c8469185927262c689c4931f11bc2348bf4918b23142c5895f87ce070a098c131098124fe31589c88373455c0dc48c58b16231462e8015118b257c480858d118a0a7c49f495f853a24041508da291f3091447c491385ba1f52483c11112bd23ce479898f0542241a145c28b1225249686189b68b17162c333860703f1162e2c589250b1a184a492c92512b9162e2cb858b13ef253c14e89689343042c08882be9323010c023815c92730a7c49c498f853a23ca492c29d128521de43b89c4908f25bc2f8c29f11b10b6e16d85f0904f091c15e42ed924a247a145c29f155509e6176884681a3371c14580d10d56416c1568fb3051209ec13c82bf104e09fc07f8fc307ce0d841e383c90782183433b84bc8e47060439149658b1a16045128b068d571aac4c886ab1562263a145c0d10512198c15681ab03ce0a2a465c58b0b1a232a4acc9e712c919a62de85e50c1918e625e86750c7106e60dc8c008be3268423489a28b4f19cc30a456d878e15a2248c21b104a0872077c04b06b903463338a8d01a2199c0fc83130cca03bc24690810ada169a068c0d10512060424840d18cce2a3458880d085ab09441568fc71f650346068858d0b0a271446c89b308d2190c2c685850cd21f2c73982d513ba3c0c1518fb321c2048c4fb89ba85ab11a432186690f9a1e9433190a50be2275c29982d481a30344584447f87ca14b2068c66703f20344073c49f0939034657f8b191612199c0fc8a910a96298c18980d1181a11bc07340d18626198c26b83ff08fe25648b380d10b4d039e216831d04be03bc246828902f637847268dfb02c2039a531cb191612) (ReplayFast.packedGroup 6 0x3d471787511bbd1d361dc874d06a635ac18e84e5077638bc2108e35081e38c455882cb085e09d45688df70da636da3a6c4e50776108402483f307720efc0cb874c955f018c6b5474d9d0215a43e6815b0bbd13965548aaf1c6a1d3471684e507fe0f7c55e4ad1865e2afa3a6c3911c621d346fb8aaf1c6a103c19682cb04ea2ac2567c69b1bcd1d36557874d07463e7255fcb550e011d3671a8e2d0f6e0ef436880f31c6e379c6ef84310e9a1bba557c37d084238b40878d6b081e042c6fb833b155d2af61dd8e2f0642167c559c42f15630ef471b4aaf813200b402d86b50e66293c554c3bb1c5d2a960838df6953738bc183ca4b060e38c41e287cc80eb07cc03a4a95812e358c0394a9181fe377a20fc385083d2a2678c8fa295070e1455e881a8177058c0b08e2b0176377a53ec43308e5275622189d51c5d11f6285847c94f3340c33c4a6b815e298a534c43314c703d46ef4a158272129c4f6c2331bcd27861e18e308287050c40549d5885a11142398dde9327180c719491981e6377a488c007176d211671983291c5d20e63658161104f040c6ef47d19ad61ece1988e2e8f6312e46f347a393a61dae07c8dde8e570a4c7134727825e27b2392c3c90ad51c3623190d08cfb0cfc42245df8bbe181c33e8c6e811b0f7c046467d8cfa31fa30ec5490ed61872366c72713f119f62c489d4829700547f3814b21cd177e58a829d1505176e48880c9167d16c614f892c8b5f0a7c49b4559926e0a7c5864493885e124a294c4e3218a1c52249c3210dde1d043bb8478890f1b1414e87d088db0b241c1903d14d201ca1bbc0691f090aa62fe83d884ff129c280425f811600520f7c3bf079614a20e4cbe717d63dbc5f6407b8b7e01ea0b8c46d13e9022e0b8808b055a0ddc13f41719b8e022c2d785b1169e121c0d785bd0bf607bc7d982ad219a166412f870d07820f0c1dc845b107e068424982a902e2389471181c91be90aa66f88e171c2a0726284883882e308d40e487b10e560aa40b881631be5072611a85df0bba19f42a58e1b0392156470344938572052c67886788117371c0f784870d9a0724156808b090e16f43d941a183422a52243cb4f05120ab441341a1890e06842ed89f484ff0a2413f4487939e068453d44199b56386218cc3190b422f0a18ccf79178a0c645d28419175e2a9448c8ea70b3e3c0c3ef8765090e2dcc7a787a2890f2a9448c8baf0c76136218ccaa9175e18ec26c84d31566433459683191006278218ccbaf177a14cc5598f79178a192c1258487175e167c24e845f09262e0418c919a88332acc4f082a30832272c5de44199ef22f148668b2d15660a7c48c82a30e4a0a640978b99024618ec5d784d916e6092c325853306ce262c2cf899307f22e0426b84189327214455f498b87f6139c7cb47258c762ebc7bc8bc5219a2cb4559829f123213645b982a313260694125864b03c607b45de87250f4721e45c047258a6644743cc87a30d523f741fc836514262e62133c64b04ce1c9475b459f9712167c5c585771315167e5c4859f171a16244c5459f8b3e1794531459f94c6167c50b8a1494c7056c7758b8e94c3192c5a1826694b70cac3e548e9853e246a3e5c7cb00b506a60d488e894b302640304a49814205e251bc05500d61cfa2cecd6f1ae612a46b041e783ce198c2ce4a2998962d440dd89bc87cf0f9c6304a25855e272a4f5c29f1221061681186350309031e2998e75018e1dfc3aa85fd0ed1068e0d18982889b283414e8a9e885703542154449889a1124744421795a6085c73e49e986fe1f1a4f3c31f07b1278e397910893a71b7439d84371a0e43ea115c02d00b614d404c8df8844f08ac2ca82270b1e31b2115c2270456274a4e8c4cd14c121762fc8501045a2172352c5010bf215043528e56911724e44454495892a0f4c5b6481189c614344088f6e92b309dc2708b94927b24f446d427f84fe198c16a48f5819226aa236ca47019223d2214c46108da262a178c95913ce068c4f4427985e209e206cc4d701b227cc21442f181b20bc4214498f85c22ae24a8c9eb08351f561f982f3094a1f52323c46d0c8e0c042718ac892270f3c74a485b9606216c56c490f97da0b8c60b47d5882611ac32b8e5a8477197c11d47718faa0b8c4f146578ee2319c32b8bc2843f406c1e5821e90cf219c64348f383d22dea477d121223d08ee159823a84f309e452d48d989a605f47a248d38b3a162a37ecf190df9232e4c78912918f056c4a788c70bd2243a463c15b129e199c4f846a1878e0f2434a416b82d61a846ee416b82ce05ac6f146db831a3f422b9c0211b350f8e3f4815b118e0f8c56a85730b0a1b6a463c58511e6232c3f483ed02b61634334895087c717a41f185a8882f189c4144373882e2d92074c373030a29f431980e88ffb234c14f87fd11a51fa63f4829f0b1a15cc0ad845b0cce22d44e881ae8fd3056c22d85730b0a1634463829d11b21fa42f2890f035d1fa64778245228e1fa250cc365210d106e171841a93f7258c2bb8ae293ef179c0ad49e385be2dfa383c2af151112b621684ac832b06542354481846a120210cc323043103a64f180e88b7319242dc45e78e0e179c2de914288b7199c4a7815b08b609144f8cad51519150e1568251204907d60fa8077105218d42a1812b2045274648785e512d5))) (q (q (ReplayFast.packedGroup 6 0xc52102c37d070a054e8018db682871c040308db701c71e84067cbdb19bd006e00d86650036043c067821f091e03e46ef80e3077638bc842859f086e2ac2071c01b00f6054c07c8ddf02c2087c247810f1ad6033c716802d009e117c0628e330ea214d42cf86b30d6a1b74399814300823b348018d9f10be0df40528de701c6019c32882051c620e743ec42058e5e0b24381910905d20b9c34c853307f23aa41279072828738b471981431b6d054e00d810f1ad6033c716813502a638cc102880b1b6d08163a88135029a379c0af810f1ad600b4504415382e6087c00d810f1ad602642358de704ea054c24986b30e5e08141de83f3077238dc1dd8e311c5e0df44f24205840a3d8a249c0cf1c5a006c0878f251ad509d60678e2d0036043c6b5802d026a09d2235c0cf1c5a006c0878d6b005a04d40a682759b6e09d403986c305a71adc79242758706099e1dc8e30843f006c0678e2d00f61294085810f1bee35ac0fc85fb04ce006c087821e84cf00b404c842d00b61acc35e873b0ec2099c71983bb1efa38ba133c9d50ff638da10fc01b019e38b43a89085039b0eec719401b803607e40678e2d1c6a26646b5833900f6006c3278b791a06231c4ca8413034a29544778e028037033c7168e7f003641841de8e33133214042538d6b0a6a1acc397910913c1006e71b90610cce38d40678e2d039a37dc28384930cd638bc18d866f0036196403188bc839b041c0798d6b1bbe0ce4218859e819f01241338e2f019e087c71a81cd1c6e10bc13a41cd843e01ec0678e3508d6099c71783bd1c660c9c2cf8a690866377c07981cd1179087e3a6821f07460e8453c421f8e9a0df403d80cf021637dc07c8ddf021e35ac04c84a504ce38bc71985b508e610dc71b87c5095e0b4416982cf18c638c4253821f21b21cbc3ac83cb07b238e489391168e9b01ec17946e38bfa0a2e1e58e38819f01ec067810f05e610b41338e2f1ad60a2c2fc8e328ccb042c6fb45f99ad60e946db83911c62175e1988abe8a83217c6f3428b819e10b41338e2f051637dc239876a8517042c067c42d0516099c717807b1c6a033c6b5832f0a820df42eb8e330bf237dc33287450d7a1c046da8db68ccb099c717807b06060b143e245f9865e12ac3ae8ef70d6e244418145d7874a0e446db8ad11c6115061338e2f065e01ec17a82cf1c622b445258db70e821b4c7e9814d0dee37dc09a8de7148a057c71b8a2f07ff0ef471942ef8dc6292a145c2671c5e01ec05980b51d22377c6f3837d02ce0a2c216869b0dca1b8474587610dea0bbc71a83ff1ad6041c6fb84ab1c660e946db8139012605d21ffc6b9065e20ac3808e33074a36da177c0b31bbe02d46f3828b085a1a6c36f86c100f63a441be82671c5e042c0878df71ad602642398e33074a3e7c6db428b80f63a440598ddf016a02dc1338e2f00920a2c71a84a5021e35ac33686530662167c21b8e370a020f0c7ea42a58a8217e471c428b886609d62cf832f155d099e024807b1e01094e669811e80f709d4719874d1c6a0bbc074807b01aa0a2a11dc4310cc101ee03d8e2f04ea38cc3a687751c69065e29a86bd0ec227a455e40e986660cfc7168d6b019f012403140c381ea35aa03dc74d1c6a09d471980cf01d201ec1ff842d0e9a38d413a8e33064e0bfc1778ddf08aa116426e86650cba065c6b581071bee142c0618aab17522c94152824b04cd065e4158a7d1d1637dc34d86d11bcd03a603d874d05fe03a427c845481d31d3471a82751c66033e067850b01af03cc6fb40cf80f610b43a68e3504ea38cc193840f08ea03d43bb882b1ad501ee3a68e3504ea38cc19382ef1a06167c21784331c6e377c06b80cf01aa03cc7bd8df70a1608ec3db84c9080209441298ba1095e2ea41e183cb1c72175c2e98ba30632065c074807a847708ec28047758a0a19861e38e3689ab1c0435e876109aa10bc2198e371bbe03cc6fb84ab0702278226ac82b15a21ddc718847508931414185c3c31c6d0bbe18e874d1c6a09d4719840f01aa0bbc7c09061200636dc26a830b0cc211243bb86b90e0235ac1a481071bee142c3f44449885a340c23a84770a0a116c2248e3689ab38cc06a8f81200636dc04b906107fe0c7471a840f1c5e0d8408380f51bee377c118850b151a29b42fd877515a50bbe06a831d0e9a38d413a8e33081e1354717835906c20bbc7e9810701ea36dc6fb8ddf012e142c2198a6d183e26b43ba858915a71d741ee44d58e9a3a0406a874d1c6a09d47198ad306c6041c6fb850b0fd213541e08a21875e3d6c38247e99f620f045108bdf0fd22f72569c0d5063a09d471982ef1fa60d246db8d6b012e1c0435e876107820f247188e3907020aa23a6cad306fa1d32569c2751c6610847168751081e043c6b5802d0a6a1ad43998a4f05ce38bc1648abd878238c23a8c337021e35aa3a6c4211c5a09d4719840f0e9a38bc08783c11ad638c419b802d09cb14d41bf82c909c91d362108e2d04ea38cc207831f058e035408790031ad636dc0168535070a139686586b484eb1d3471683b91c620b2427283bb077a38bc71b8275021e4214241859f086e1daa13ace371c5e103c71a8321085e09d42cf91291bed13963a68e2d077238c416484e5081e0c7424c8e3501aa400c6db803307060b9c39887390e761af43808d6b069a) (ReplayFast.packedGroup 6 0x15e0618db7029e37dc0a68de702be000c28181351c6602840bb86f50d6e340c02b8a811c061f7438540cf86fa0f5a02bc057018636dc0a7835f0005030e00181350a06033c6b5835b1bee030c719835f01221c0412a86b91c6e1bdc50140c386b637dc0678d6b018638b40018d0306c638d421083510a3e0e8c1794363826a0eec717832f0e021ae437b8a4515610d7e84883c70b690d6e0be8002867338cc6b5833f0b6a111c71a42538dce40da067caa504a638cc00180cf021e38d409a850302e614ac1e38e2f05df0c9c531826782c20c5421982750de1094e0618e2d021e0d4c07a810704a5033e049835e8187030c0488093154a35aa061c003018638d40678ddf021e04d42818d6b101638cc2918df7062a051e16986f4819f033c061c2ef1bbe051c06180d79bce000c28183390e021ae437b82ab01ad051e1778ddf026a051c717832106b60e141c182671c650d6e01980470185051e0a38df7006604d4001850306b601cc36286f702ee059433042ef85de10cc7178003006604d4281835b00e61b1437b831506bf05f46fb42ef806604d417787410d8a42bc0398e2f06b70e0c55e42ef826a000c2818e8b0dee1a6c18a8de7028e37da023c70101223e2200dc46510b5000e00183b9008e006c067c0f91c69006e001804701ea033c22f801b02170eec1af407b8166367a023cddf1c62033c716801b063a042c71a807b008200ec0238db71ad6380c66f8547156d042e0678e2d0006006c18e810f069635ac71782ef157e292c2ad8db70e821e8466f8e8b02163bf2177c00300360d2c71784371c6e0ef4001407b9bbe000c03d8431156101ee6ef8e31019e38b4001801b063a01ec1a68e2f14961cf43a086c11d161a6c6f382ef026a051c0a68df71b6e00cc04990f285df006c18e8003069a38bc52587411d161a6c6f380cf1c5a0bbc1be83831f6236da177c01b063a0ecc10fc4a7046501ee6ef8e31019e38b400d831d00f635ac016821f05de1acc36e869b0a810bbe6b5805f0e021e8466f8efd1b6d087e0678e2d005a006c18e8135080a36dc0a7814d1bee379c5088bb6819f000c00d831d06a20d4c1a28e351ad638bc0678ddf08660ee47188abf149636dc3a08b331d16042e0a68ace819f000c1dc801b000603cc6fb83451c5e0d4c6b583511c6a0c7471880cf166636dc5598abe819f04d4558842f05de2912001c0cf1c6a0d8c00d8e330006142c4cd8df68007087c0798ddf000638dc0678e35021610cc127410b843e042c716804900f60d8c717835b02ce379c0a3885e88a30e046db4363800619821adc0cf1c6a38cc00d831d000209d4359835b08d235aa1adc107043f042c71680cf1c6a38cc00d831d1bee028410f834901ea38bc6ef843302c209d437890e484eb1cec36e830300220392003c0a11d9a400c1be839b1c620f5c3ae875b0d6e1d245db8a81000e380c1b5820b0796420a12ac0a10e021ad4360904113c1087e0018e37019e182c00d4003819e38d4719801b063a141413a81350006377c07a8d6b013a087c6fb8165148a20f437a86f90d6e1d843808a8107ae36dc701837d124a1e8210fc919000709d409a8e33019e38d4282801b063a05bc218821f1ad60d8c36e845101ca37dc0018254843f09d409a8e33021638b400d831d069238bc10f8aa484eb38cc0678e350a0a006c13a8df701e6377c228835b06c710c418e836288a310c40b786dd0f061f6c2748de7094e1b421b1c09d0a0a1acc3ac877300c20f742c9847884eb38cc067810b1c5a006c13a8e351bbe10c40b9850509ba0c7408f83491c5e11544e989ad0ee611e43ac85930ff509d60b28e330142033c71a8505021638b400d831d01ea35ac13683d706fa3f4c6db802708f909b60b2875f0dee1cb2085c0cf1c6a38cc00d831d021638dc28283631bee09d46ef80f51ad614d413686bd026a1d8410287c684eb05940508505086209d427484a708a2379c05787db10821b9409a8761040a0f5a228c0b5026604d40a68a831b6d09d605087870f161d7c37c83d704ea0c521b1ce33021638dc0678e350a0a03cc6ef843106c605bc6f386d1094e13a408387851ad61adc29a4363821638dc0678e351c6603cc6ef87db1d161ae429a835b820e35aa085c10b1bee041c00d80cf05b20f1c1ad410b85b2033c00d810b1bbe03d41b1410b9c66033c71a850b0142042c102801b063a11443ae83d688a3033c71a8ef7149a093e1e38e2e8217058471980cf1c6a04d451786f30dd21b0440d8db7029a40646f340cf9c66006c085810f01f237dc6b58ddf019e38bc1a3824f1c5909d609a8204849f38bc29a86b90dee058452485090cc1033e0858df701f2377c0b0810f1ad6013c71980a100360c7423984371c6e09d4024846b1bce019c0a180531c52033c6db802702722822029c0530515033e0878d6b021637dc07c8ddf02c238cc050801b08e610dc71b8275009211ac6f38067063a050c37580af05b210d421c84a308be01ec0678a590d661cec36e8ee5091e380c01589e10596299c228854f049e41dc35489451355123e77e8135206d050e6b586b7028511ae6b5804f00360c741e18e3108d61adc38080611b6e1e8466f814d1df911ae3ae8a37079638e4154837704520df41c08e271c5241446db4275821e0bfc1ae801a843f028428489d30de2)) (q (ReplayFast.packedGroup 6 0xc8401b850301e63f0c6fb8de701ea35ac016809900b61ad435c87330dee293c155837d02a500ce01b80331b6e016403d8dde806700cc0208e35000e38b419082ff006e000c28180491c660fac0578ddf0866167c22a84ed0a3a08cc6fb80b51bcd02be0198003009238cc1f5800700da11c426880411c6a38b419080f5015e35ac1da80910b7e3edc257854b054900ce0208e35000e38b41908037200636dc0618e31070600cc6ef80f51ad6101438086b30e5e03cc86c8a151bed00ce0618e31006e400c6db80071c5a0e0c01982c7008238d419080030a0610cc7be873d0e821ccc3bb82e907c611e2061c037200636dc05780591bbd02d63a382aa815f010471a80071c5a0c8401b80f51ad61c04359873b0dde38dc52180d680b300dc0208e35000e38b419080030a0610cc7be87411d161ddc34d84791bce116c05a911e8093010471a80071c5a0c8401b80030a06081404b805707ae35ac3ae80f51dee29346ef4007808238d401b80030a06001c43584c71b6e016471780c3009238c41dc83c3078a38cc71b852b1c72025c21786d101e6379c0b58ddf112202bc13a89050eb217541ee40c380b238bc0208e35064e0cbc11c8e32809300dc003886b1b6e000c26380411c6a140c0248d6b01ea377c0838df70126099c09c89ec809300dc003886b1b6e010471a80030e022b4435e842f0ec238dc06185171c65001e0208e35006e016471780071c662ccc6db80491c62036c6b58ab315a1036e06d80591c5e012401b80071c662ccc6db80411c6a000c281835301ea041c6ef8df70866024c133859f02723e944f640db80b238bc0038e33008238d419782388093001c71980591c5e010471a8e7b1ad60cbc02080071c6639ec6b58037166636dc02c8e2f009238d438086b30d721b7437b877701c6103c06d80b3016a377c6f384330d35038e0208e35006e000c2818a6d08ea377c21780b301e638dc25c8146800f016471780411c6a00dc19380e30eba1d6435b80071c6203a46db87011ad603d40838ddf1bee10cc0b0827481d30e6c80140e380b238bc07180e9008238d419383cd0006140c07c8d6b013a0f5c1be836105e9051e6f382ab1bed03e602083cd15e6000a074c0411c6a0c9c01b82cf1c62001c3ae80c31ad6334c08382eb1bee3f4c22884aa8187000c281809d018611441eb4007808238d419380370006140c77b86b7149610bc2198a691c6e377c6b580f30e0237dc0038db681c7103c71780411c6a0c9c0718d6b013a03e40208e35064e030c26a8db681c7103c71780411c6a0c9c001850314d211d43b9873b060d01660208e35006e000c281805901c635ac1a481071ad203d42078ddf04760eec719852b01d211d42cf877309da1b741198ace81c707340718db701ca0e0455e40e5808238d419f87010d7a1d8404880030a060f5a071c0411c6a00dc5998e3301c635ac04e833f01861d7435b8a8100c2380c77e87a081c701244974059808238d401b80030a06029405980b51bbe379c0b380591b6e400c5998e33013e08ec07286e50ec2030c6698d6a818700dc5998e332006010471a80030a06027419f80ce813f0c741a48d6b013a033c3ae86b701c6018202cc0b31bbe02d46f38167014a010471a80030a0608ec07286e11d161bd435c82ab1bee041c6b583430e01010604f8059008238b402484211e010106001810f1ad601046db80270122051c71985230a3637dc71b80c31c620b241c1814d1bce083c169874a841f38c401b821f06d1053609c846c828f043c02b8d6a81870f0404f4041800600dc6818ecd2006171c020851f1c650106001803720061344766809f079a010421084ee8083043c6b5804100ae38b2020c041013e0b341a382f8813f000c0878d6b0a06016404f8e330b6a027402b8e2d0842030c1be83d701f3050c3ae40c380ae38b404e80370006140c7e982f51b6e0b3c3808e310d7a0e04798409f80b238bc0018037021e146c71b809f1c5a108407c8ddf086e17e43a1409f8006148c6fb851b1c6e043c6b580991c5e0c94016805b0f461aca02cc49f0005015e01b80030a06081429a8f2b0f8d00de0018503026a030c6db814f029a37dc6f3815f00ae38b401b8e33014205dc37a86b70a6a35ac02c810f1c69016600180c31b6e00dc0a784d308be14b201bc0571c5a030c6db814f1bee05346f3815f000604d428180371ad602640a38176806f0eec0878e3500ae38b40618db7029a379c00184d31a0638bc1908037072a0fac1d38e311cfa03d471b84c108aa10bc543403780ae38b4163810f1c6a01540618db7029e37dc0a68de702be019c02081350006340c03f80591e5e08448288e7d1c06389c71b8037030e1bbc39e8a6b0d3901660f985031a0638a404f81770dea3bdc37d86ef1c6e085c73e8e03041e00dc7138aa7030e3d7a02bc0c31b6e053c6fb814d1bce057c02081350006015c1dd8059047339ec6b540599c5e140c681809902ee1bd437b86b70472380c5408059065e38a471a8f2f0a3d08e64768dfd041638a43898e2680af030c6db814f1bee05346f3815f00ce04d400185031c6602840bb86f50df21adc3b080571c5e015477082551ad616d452c8a81019e0f7411c8e03124a38a212ace3300ae38bc0618db7029e37dc0018503026a028408782ef1c69015e02b87931ad5) (ReplayFast.packedGroup 6 0x38b437a86b70a6a35ac77b8e3700823c8205bc37d20a1025e0018dd3014e2a42017c3b9005e03fc6ef83c31c6e000c6e980a7008e38b47198073063e01c687d84370dca1d147be4047805e000c6e980471b6e0f0471783b91c66001c04b813f1bee04546b585b50f961acc07f8ddf13a60c2a023c2cf005e0e6c022869709320bea017c3c100e236dc0238039078638dc71a80031ba638bc217802f00fa0df41ca839b1c6638b47908b3d147500be1e18e371c6a38bc21780031ba600bc6f380a900e236dc09a80571c5a02dc1dc8e330a0a0f143e68569100a3082023c3c31c6e0d9402340b5873e0e7453c407581f635aa017c30b077238cc0388db71c6a0d942828075016a05246fb8165014205dc37c876101c600bc3fd40b580ea01c46db8365077238cc0238e350a0a13740018dd31f620e6c1ce8e2d15421054292891e80eb01c46db813506ca011c7d8839d0e0a171c53c40718772000c6e98145000d018e0018dd3027e0ee400340479c6a38c40018dd31ad600a41dc8e330a0a2fdc017c11f1c6100465aa805a800f001c008804b005e35ac0238e290f421abc0f980c2808f00bc06d80e503e6091a017c0070022012c0018dd3008e029c6ef80db1c6600bc03180fb063a0d546fb8e350a1601c42fe86031c7238a41e28e3100ea091a038ce33000e004402580470006374c0538ddf00c60d2471783551c6a03ec0798df68023036c701801103e607fc1238e28802338cc04b80031ba600bc03886c31dee001c05a803f008e029c6ef801100c603ec18e8355069237dc71a8e2f0a16210c18281650f9a0f2c71b40b581b602d4072cd6b0006374c02380a71bbe02a46f380070f860c742da8339059a0c6c1308fde818707dc0d68e26816b07cc12380c2808f38cc05a804701ca03e408fc5fd078a38e207cce33016a38d402380e3012e000c6e9802f07ba1d747b6875a81cb112471a40e3864e01ce1e08e2e808f02d471a80071c66025c0018dd3005e38c41c080730d861b6406680471ad6038c18e8cd281c7001c0018dd3005e38cc71a8e310702011c6b5809700e61b1c3b083d708c22c843c98e2e808f0cfc02340b59c66000c6e9802f01c635ac05a8e3107020d0402340b581c635ac71980970006374c017806d078238bc2da8a5b016a1f0a071c45f000e0b6471980970006374c01f8355022a37dc0818ddf01c638bc0728e31059e03e40b0802f105e2b341be90f881f338cc284830a81cb014404b802f00ca0e0416580731ee61b0c35f86d90dc21a7c39780cb0b2209341b58435087214ec83b40e3822a37dc0818ddf02c238cc0018dd3078e38dc1e085091c620e0441740079c6638b419a8e331c5a206c35f872f101635ac1c280031ba600bc03680f91c6a047c20780e51c5e0d3c07180070782167c71883af22122dac26f866081cb206c36187351dee0e1407282c7018215c4174411f90361b0c36c8097005e107c00880cc81f3206c36186d9012e10547ae8011083d036e06d8e350bf638cc0018dd3005e03e47188381067a2a5207cc3c101b638d42fd8e33012e000c6e9802f1c5e0c9c54a83811c6203cc6fb83c31c6638bc71a83270bf638dc2828bf707ba35ac3ac89d301f6377a079c0031ba600bc1938a95070238c404b850b0e321d7c37b817702ca0c2a071c0970006374c017834f0886111c71b8ddf01ae029c36f86c10dae206c03980cd1c5a0df4207803f1ec9036e06d85fb1c66025c0018dd3005e038c71783c11c620e0403986c70ec20f6c71983c71c6e1424074c1151bed038e2fd8e330006374c01780e31c5a03961c2831f1529038e06d835519a5036e2fd8e330006374c0178d6b01b61c0402386b30d7a0e043b08e31078238bc18587fb13a62a446fb40db9c660d046b540d78006374c216844717fe377a061cd6b1c0638a43f08618816f030c1e080b681870e6c7e9800321ea0e6c167804505f502de05b84831fed02de21680031ba60c741aa83511ad638cc014809d00b61acc39d8a9a816b1ad436b8f90815f02bc6ef40b380f6377a057c05900f70eec1de89fc80b3000c6e980a7027e00bc2c886df1d161b5c24380ca80af1bbc80a8f5c8093377c05390fa808310bc21b88271c69001e00387930a0638cc0018dd31ad600a404e834100b61af43b0803b87ba17f4016c3c91c71001e0038e2d0a0638cc0168197022a35aa016c0071c5a140c7198df7005a0f044138e2d1c6638c41bf806b0142140c0018dd300a205844178db712c204d418a8ee10de61be43a487610e060f6c1e485d11c7100de8a3845a806714d479589e8800f000c6e98e2d1c6638d40038ddf014e06046fb8161048604fc09b8db71bce205c2964007800e03ec7168e330a0600b60cb8d6a800f13142958df71c5a38d40018dd3082a04840038e81119a248c2c68920800f000c6e9813f026e36dc6f3803900fa205c5218a208007000c01b8041000e38b40198ddf016600b47198205009203d46b580e50075012626780f30a5900ee6cf8db68067001c7168033020e35ac01680571c6500b60168aa8806700cc02080dd005a38bc001852b023e00ec5134033849e00b60038e2d008238d401b80030a060c84019840f099e109405b802d1bbe10cc53687730e761b744e98a4b0d3638dc3d88e30805b000c019800700821edc2078e2d1c6a)))) (q (q (q (ReplayFast.packedGroup 6 0xa404d80411c6a0d4429183f3077e306c2b4858a80830cbc219805b04ea1aca017cb33008a3cbc77a400186fa000c6e980a7002e38c471782cb00aa00246fb806b07020dfc6db8e2d008a3f4c82c90ff026a379c0b3802f013a028c6b58e29022a081c1088e351c4e380c2198001030e3d9a017c1670006374c0538e2f002e38c401786df0dc21ba451b8127095238dc1e58e39045208bc71482071c4d00be0b383cd0006374c71780091bee252c2198e35022a35ac2da802900b6094c35940098006374c0178165001238cc03e80a10a1236dc0288e2d00a60df47e9813502ee1bd437080471c5e01040244047801201f46db80511c5a014c1be8045008e0b3417b4053801201f46db804700a6013c3204053805e002471985090142005c718816500d6000c6e9805302823b82029c0531bbe015c02083c91c7208a402c8e28808300247198e2f008216d419380b48083005c71882cb0d6e3bdc0048e330142000c6e98303008223ec6b54057801200bc7198509014205940314053801200bc7198509014205940298e2900b238e402b86e100c71bd40bc40578006374c0538057005d0166004807d1b6e014471680451a0608bc71390ef20a1014e0018dd3014e00bc0048e330a12028400b8e3102ca01ac2458e3900a60f6c3ae86e100af43ec1e48e2e80a700244c94051808e002403e8db7005e38cc28480171c6200cc3204047805e002471985090142005c71880031ba60c740288e2f008e38b401a82c906fe00cc1eb8d6b0eba0d3c39a8a391c69011e0288e2f063a002403e8db7005e38cc28481650006374c1a48d6b015a027c0234051863a002403e8db7005e38cc28480a102ca005c71882cb00a638b40288e35085e0c0c3a08ef70dee1d740398a2e80a7005c71882cb005e0024719850901420dfc01983d71ad61d740208ef70605014618e800900fa36dc0178e330a1202840b2835502861bd43ae807302ed011e09a8fd2801300bc0b280171c62000c6e980091c5a00d4023805700a20c741ab834b1ad638bc04c805b0d6e28da028c047001238b400b8e31005e059403580511b6e014c02c8d6b009e0b4c39f405980a2018a029c0990c81014602b8047001238b400b8e31005e059403580031ba6024c1c1805100a5015e71a80570ee6000c6e9802f001238b420a850700b211d41908aa880b310bc5544057801238b4017873b0dde2aa2023c04700ae35ac5548041808200ba02bc0091c5a2aa404382ff1f6e0efc3e64047810e000c6e980091c5a00d400b8e31008e377c02b8d6b00b202ac0578e2f210a0042057c4470676167a055c1730006048202cc0031ba600247168035005e0c7402d86b30d721cec3bb8f7d1c5e0d2c71a8507200d015e0018dd300ae02a40558de680af015c713822f00b1015e0238ddf015e38a40048e2d005e000c6e983bb1c5e02cc02b80b5820638d2059c0031ba604d409f8c0b1b6d02be1148059877e38e2023c0091c5a000c6e9802f0b22011c6b580591b6e0e2c0018dd3014e0c741a680711c5d011e74586b9010e00247928e2c8013002473d80471ad502ae1df8e39046a08bc3958e2a808f0cc45544009815602d471a80af008e005c718802f02ca000c6e9804f0052026402d86b30d721cec39780090dee05dc1df83bb1c7238bc1658a4b14ce137c2ec836e815f00bc0018dd31bbe02bc6b580290132016c35989d3155102be05a8e3506a202bc6db83a50166167c24183b0816b02ac01781650006374c2838239015b00a45db8eff104102ae0018dd3026a04fc5998db680e704d40678fd280a72d14365402f9c6e0ef40178e351c6638dc1e58e3900a60f1c71780171c620b2c2fe8ff31dee1d7438c40539c6a0c9c127402f9c6e0f1c0178053156201f42da8063871636da029ce37077a000c6e98e37016a35ac014809900b61af43b086b30d6e01cc1e38e2f1c6601f46db804500c6377c0b0805280c738dc039807d1b6e0114719802f00c6167c1e38e2f002e38c416580031ba602d46b580290132016c359873b060a193435e87610d6e015422f806b1a06014c0af80bb02c6379c71580b91fbe0f2c13e8e391dda155c01181830d3202ac05687d707f9014e00b8e3105961cec182805500d61e5c0298e29079638e41bb85d51c4e02dc1ec40b580e600bc669407d8006374c09f800680e70ef400b8e31078e38bc165802f00c638b405a80730eb61ad403e830500aa05cc0358e33045602846b38d6b1072175414540b59c5a005c71880031ba6140c28d8e3301420dfc01983d71ad61d6c3af86c10dee1eec6db8961026a040c18a8dde80fb018c01780171c621cf477b875d00e6140c28d8e3301420dfc1eb4073802e38c41ff87492212129c257850080c70f1c71780171c62000c0398dd2805f00bc0314073885a111452580c31bbd00be18e80171c620f1c71782cb0006374c1a883551c6635ac050802900b61acc39d802f0609018e1de83c71c5a005c7188e3306fe028471786e313ce1d7477b80c1005f0f2c3e64017805e37dc00b80631b6d0146028804f1bbe011e0818d6a802f02d40178df7008e38b40018dd3077238cc05083c107860f147178e3700e638e418f81650a1205dc09a81371f6201f46f38d6b002e14d47db826d02661acc3fd84a70f06174c27540c39d1a1642039c073008e) (ReplayFast.packedGroup 6 0x259c02f8afd0aee2bea02fc05f118e41f4581405f918e0a34581405b806e177a02cc1bb0396000202bc09120121fda02ac5cf0a5101060208a0c80a73ad47a74051935e01bc595404f85ba167a024c5db153d011e290851911fd01060d18b5a807729cc14d4039854642c201bc1bb000100d603b821c8067232c47e402d80720a1c51e8033167200ec4a6802d048a171401b821b145a00d2016c03b005a300201dceeb006500de01b8039a19a00ca01bcb39129a440c0198035851a0002019cc09050e28f44d1815b0b26160460381c5180500be2668726805b300c2b88c06802f24f449b401192ae002614e8970800f005420c40039c7a15547314001801237dc016837d005e38b40008011068a38cc00b8e31070236dc7e982cd008a001c6b5831d0006374c014809d00b61ad436b813521fe379c05480cd081e0bea016c0071ad6004418e80031ba600a4000802f1c5a0d14719809d00b61af43b0802d1c6a0f5c1ec85050dc638da017c02d1c6a004418e80031ba6001c6b580290002005c718841509ca0732016c011063a001c6b58001002e38c41a583471c6638b404e853506fe1af43b082a9005900460038d6b002238b419d80331c6e00bc0088e2d000e35ac000803501ae3a2c35c8535039900d60088e2d0002005c718803506fe073201ac02f000600446e98e2d1c6a1054003811d01da005c71880331c6e0b246b58029001237dc17387310e721cbc35e8369207a1c042538de721fa36da019c02f000e0004001844f08860472017c0111c5a001c6b58001002e38c41dd83c71c6638dc19b85350066167c35984df13c500460038d6b000200246fb83bb1c660f1c71b80111c6a0cfc282817b008100460008011085a0f2412c80091bee025c07f8001078e38dc0038d6b077638cc04e8e390a96000c6e98029002e38c40358ddf02de00d40178e2904521e84237403582de001c6b5809d1c72013c00b8e3100d6000c6e98e2721060ddc11786b721421b2c47d87890e92178c2ee84e707a20db2017c001078e38dc6ef816f000e35ac04e8e39009e005c718806b005e1acc35b86e71e8e38ac14981291bcd00be00083c71c6e377c0b780071ad602742a580031ba600a402780091bee005c718806b11f60adc7158235090217ec1e882470e1207cc3e48db6802300040e680031ba6001c6b58029000202741a0805b0b3e1af43b080111bbe0f1c223803b1c6e141471a4011800e35ac1a080031ba600a404e805b0d661b74000894b02de1982003c0010f26004471a80071c66000400b8e310006374c716803505920ccc1bf841505ce1cc439b872f0eee1c0c2cc815b0eea11ea008c00901d1001e1dd8001801237dc00080fb1ad61ecc0018dd3005200bc0088135000e005c7188e2f059601540048df700d6340c55f8a4b04e236dc3a286d702921af46f3805f11f602a404d869d019638a40ce8ef51c06010c797402f908a00246fb8e33000200bc04e8074805f005c71880071c5e292c3a286bd001237dc00080031ba623ec03a4011800e000471780091bee005c71880031ba600bc71980fb1ad616d4014809d002100be00380091bee000400b8e311c5e0b2c0018dd301f635ac07f8e3515a20cbc6db8a4b04e22ccc3a087331c5a1ddc51d841506fa00dc23b40079c5e00bc71a842f1c6e0ffc717802f1c6a00040048df7000e03ec6b5832f0006374c014842d013a010402d84610d6a1b5c01c80f11fbe02946f3813d019900e6717802f1c6a00040048df7000e03ec6b5832f0006374c014809d00b61acc35a86c10e5e10bc71b80391c5a340c07580471b6e3f4c43583aa808f38bc00b8e310006374c09d83811bce29d486c4041802e38c40018dd300520274019805b1c5a1af43b083d706fa0e047e98db6805f00246fb80ff0001001e0048df7000203fc0178d6b026a38bc71a832f085e38dc0038e2f008e0ef46db8e33008a00e471640079c5e38d42178e37005e35ac21680091bee01040be8e2f1c6a0cbc0038001017a000c6e98029026a00246fb80171c6238bc165805500d6011c6db8149077a379c71980a9013a00e402d8e2d0d660b4434c81830045001e71a8135001237dc0ca8e7f077a140400389d1029236da023c3bd000d01067178e35085e38dc18b802f801237dc07d80019c5e00246fb8ddf005e000421981151c69000601780011bbe005c7188e2f0082292c0048df7022a0cb471a40418006374c05380171c620b2c39e87410e923a2c1b590fb0d362c5c71b8de71c560f2c1499082805f377c71780171c62000c6e98d6b005200bc3e88041149500be6b580011bbe38bc21b8e370662000c6e98029002e38c471782cb077a38cc04e805b0d661af439d872f0ec2299c1b5802f07b100e600b8e310a6a027435986bd1f6e1cbc3b087031ace00be2e6828a8003000c6e98ddf014e005c7188e2f06fa0004719802f1c5a0e0c6db8039210a01c455840418e821d1474586bd010a252a01cc0031ba6029c0048df700723ec487f8115026a379c71a8167064210cc7ae82750da900be6ef80011c6638bc0178db7077a38dc0b780091bee01046b581151c6a10cc0018dd3002e38c44a586e50e8a0cb45254041802e38c403d85d6805f377c0008e3306fa38bc0048df70006374c6818b3311da05240a88de702ce00bc7148e7b1ad6)) (q (ReplayFast.packedGroup 6 0x2242d880b705622d44125895b0c5e18c431f865d0cb61e442ef81e30a723ba43d387af01be025e24c8278812b1e3c3dc851102e6181411b90c0811316c424f8370810701e415785fb0ffa091c85540819ef23e4c57b407981023154598808118aa01e42518b9c8103056c4df85930b02314c0f38c4c80f326fc03c859718a901e677589bf0b063132037c201199101ae1008cc480d3181c83e918b013e01cc032c3190b1201c2028c06700a23f9c31282c109fa1a5414784cd0ca627dc20c405180a236c2031c8f512e1014632f86530022196c2f786950212045c81d817b0572044c2788625096a3e0c87381af0102116c2ef81a10396019404a8049037605c47028da900a206a2008c0110cb6197c0e58001057e194c312806302f601a433c84cb00d606ac546406b810206bc22d85df034206ec49f8dac80d3004432d82bd0ca6189433b8a8d051e13f434a4063802218c4470865f0ca6231c0314011857e0604008406393d62a7a008c65f0cb6194c0e580010022018c26e86950bea056a031c5df1452018c26f806a8023194c03480830022196c32f86530396000404182bf02e601a4037807903761132041c2bf02e6196c32f806900de287415f81730cb6197c0e5806900de01e404180010376064a041c65f0cb60afc0b9806900de287402f82bf0cb6197c034817300de287449940798ca6196c2ef807900be186c57840798cb6194c2ef89030c3627ba037c1cb00de294414e8ae280df00040378949053a258a037c1bb13fe0a74549406b969600dc4da40698356019e329865b1519019616d893f1b65011e1f8804721cd013e563890900de27d2006c8c70019007e1e1880c801b0034442801f01961ffa00fc00d01b6007c45d8043882e1c3a00fc0db003e0a8c006817f00d601a415782ad1186213c3258893117e171412283e91382424200fc849001a05fc06b8fe7117e204c2c488ac801b019c035804300f2007c44b804f10f63f6c3be8767001a0abc424829f0ffe0a744168065018a21d44858888801b010c03c801f109201ac033804300f2007c44b804f10f63f6c3c087e51186025c00688890a86213c325867f0b9627e4151829f0ffe05ec06b88231fce22ec70e88be80cb010c03c801f02f601ac0338897009e21ec7ed877f0eaa019445b8fe710da3fbc45f400d80f2010c00f809700d6019c44b804f10f63f6c3bd878f0efa1dbc3b383f90106003404484610a6e19247508e931b42143c21d8883063e212414f81750dea3bdc370830509ea155c4284097808601e400f889709ba137c27088891b5e230a027c04300f2007c424819b160a0a7c3ff401f8336013c41d8f791662126c43884a310a63a9c43f828d0c7601a444c8501012e138c2bd88650fca3c0c15190cd1cf20afc4d0884d0fe603fc13280c9003e3752027cb310936066c251828d1d4e117c31d806700d60334061886f1bd20a7c0278e790fe1030e26f83fb051a3a9c59884a30936030c7bc877d0ede117c033829f20fa0bf475e87eb10c20e4c73240cd81861df43b78837106220d426f870d20fa0bf2061c06700d63f6c735886e80f3010c451888d1ef2229403c8ea7110101e6598806700d612cc3be87670946126c42a802d115e226a021c0cd008618ec03c805f033642fc0614079966218ec03c819b1ec642fc26580cf10021fb475384a30fe2025c3f540cf899a13243f7407983363d8c56b84cb053e01e2027cea7009e218a03ccb31109620d44198ea7094620dc04b88308087010c45d80cb0ffe133445180cd1186019c0358015025e2d7c427864b00f222fc87380e3026101e609788c300ce01ac03280690b9e033c449886d054601e450983c51b49010e42480cb0ffe21cc097829d105a07b40fa90230d92010c71040e38786338206dc84901af0a7441640cf80d60194034902f1fdd03367bc82af096e032c3ff868b187a3ca2065c29f1091030e14f87f48183375c00040bd9e3e088205cc5c10a8a02e205dc5c10366064405cc1eb0e35008e4dd8022816f23cc00a40b5998a19e2059c6b1095a30ea057c18b104902b6326865112f902ae1f681c281530694171825d0e3a1c7c3cf861c814f0f5457240a5853e233a050c5710aea0c6204aca31039e076c0ea8dcc807704bc01d40859b76028c04a8d5880fb01f442388c710f2276a03ec085231625bc2f889a91d4e26cc18c863b00fa27147bc89dd012e15744ce409f863a089a04bc2dd1225024e3168686810f0c742bf407d908e25bc03e89a909a6109c215407d918e276c03e8ea7136501f62f888c713b6134c03e89d707ee18ec14e8955219a30444c0899d139a092c32882e30a6641dc22f8b3080fb01f4042c8c713b501f640185a480e72b0c0398075095e265c03e859f12ba2b0c039863b131a1aac0428f030fca1e5414e8943051a21e40bd8c11219e26244c3831908522022042cac300e60a8c732407d9d4e01ca03dc8d303f101ce463899480e3184c3038a9700e24334593407180e613742d08bb1155a0a7c48a80710b562e7a038c07104ed01ce55688e300e62e7c2d08bb100eb128424e40738a0616845d8863b0632157424a807500e621e45be407584ee192c5568319218e143414e82a30f1a286c739917b0cfe25945d6407388c23a9c2cf407189c6167c26e851512b1018e3df8b5280bf) (ReplayFast.packedGroup 6 0x6fc660818301da038c2f08ccb1f760a8420240ed800e330c0f9820b000a3eec1e28cca81d7001c2b08add199e06bc6468cc3198e08a42ff81f30f9d02f614480bc81bf15542ef40cb8a962a3205ec6270c4a3b2c2b5406d8096001c31e8673035e15cc0d982fb074a02f2032cc9b000e34640f0807d0bfe0efc69a400780da019400380470c76162c0fc82450bca056c3e9406d800e18ec2c5806d000e189c312863b0ce6159c40783c10b661f9c0fc815b048a06bc0d08c9280db03ac1dd800701d60f0433a867300da037c60e406d80da001c032863b03f209142a6406d800e18ec036824503f101b631e80070c760df417981af019601b46f2845b034103ae003804701d603b41a08d3e81db001c198804681d7001c31d80eb03f103a669583a5196501960f981af00c9037e27983ac80cb037c0f980650197001c023863b03f203a4065815b034232b467c838b0b350196003863b00ca07e430483bb101d0196003806481bf07cc003863b01be0eec12380eb8c12203c2c540df83e6037c074c0070c4e189431d81f90b1619a484e88f681bf01b400380470cea18f433980df05e63074074833119a6325c0fd8c9281bf01b400380470cea19cc06f80eb183a0c8c07440eb800e18ec31e845b082503a667a81fb1a25037e67981fb1a21036e0dc891680e318ec31e801b05b62d840d281b9185d00f60de89a4800f01c400383e7048d001e3138071000e18ec1228a8d15f200f2038c8c7000e0c7403886750c4e189431d862901b62a3445a854b0ad6203c1df85f7078a0f2c57f84bd045a35246a18d4f14ce1cf43a287330d7a037c67e8dd701de3d2a06fc63b0c7a1a340b68ca91a760d546a98917034a0b6a06dc8c701bd001e00383e70ce6001c312863b12822a32003c15b0cea18ec06d82450e46001a06fc2450cea1c8c31d800681b718ec1888a8c802f18ec00b40d78c76227a053c1a7163d01c603880a701ae020621686290462123404040d7814e123418740a7814e024a066c6270c7645040fc40a78c4e17b403840938c7607e2038c07100e718ec546407180e21044039845c80e301c408186250c52269c1dd841108a5020607a810100d501ce1dd83c912d901c631d858b091a09aa032c63b0b150126087811507162a62023c049110a011a024c047219a011c775807100ca2ca4257808100ca21f40238ea700ca2e845dd80470c76012485f8b9716fe2cc422f80731cca0a8c77887710d99020644e804680e701945dd864b10fa011c1468b3108be0c640328ba11776012431d90bf1cca2e5c35282a30c2e297c05340598a960162033c245166218ec6204065810201ca024c04716621284023867700ca306c18c807100ce17042e3804900e604940d28b7107e62e8c1e9828d1662383c1098ecb1c820b0c08a8d7080cb01cc038806700ca287c2de85890631019614e8067024a16f403240818aee01c2033c07300ca011c2cc8b3108be19dc31d8c1b00e203340238677183619c2024d0cd008f231c0fc8047055a09ec5514047956a288c2e2804717062c144744047895e2f1c0238b9b00922e9c270807314460914597824b0c9601c41fc85770bbe07145df85330d060a7c15190ab123501260388073034a2cbc1258a230b8a12bc5e3864b008e2e6c53b8b830aee177c0e28bbf00922dd41f789c2809314cc1fc8a32808f2ad45f88ab50b8a011c45088e8808f07e42e282451391010612b8a00803b019c020801d095e16f4049838c8083010400e83e5003a01040c084f71f55010602086530cb607f2020c4af01ae194c32f815b0cb6177c06d801d09e2197406f867b063a0a9c040804116b630bc49c879b0efa12c2020c01d008e194c32f815b09e20a9c1f880d70cba037c074867b01d601041b98b3512a20b9402440eb808e196c153865302b6177c06d8ebb0aee1e640d089d9223a267a023c3f10c4a16a41228689008e0b0206bc65302b6035a074c6530cb6231c2ef8c0f0aee26aa00ec8c70039039600890c081b714c429c8c74803b007432980d78cb6177c4b8857716190076329801d139e196c2ef80d70afa31da06bc65301ae0a7c47c893681af194c8bb401d81b6039432989ab0cba26d4125801d01ae194c32d85df0a6218fc1bd40e58ca6196c2bb85de81b7194c32d85df0cbe15dc4c140d7933e194c312829f09b2236a00ec8c70cba194c16d865b0bbe15dc48b401192b60abc008869300a10046157817b1ef2036c463895b0c62197432d87911aee177c099801d0d4225ec0f880d70022045c0898d7506c20c642be807281b71c1c06d40e383623a8c00240db81b6179c54640db8bea0abc75240038bbe195c1f9800281af17bc2d440038006154c2a88e3a81a730ac067918b0b3e163c4d840cf918e177a006c00d043101ae0358d30819b2a7400a40cb81a6162a061d00d0e4102a617181a50152187c31085491fca106a04fc29105be263a044c17b0909020e33d80830112194c31d90931d8a19ac83e809f15da09bc807843f081a071a044c67b0112020204fd0930bd615b2044c58f0aea26e2041c681010301e404088c701063de4628408380f2231c257808321921714507408380f2231c25790c9188e29fc2ef8577137900de5a68c43006e26da040c07901060204512815a8103020c03c80811ef22e6c5128c4f055e))) (q (q (ReplayFast.packedGroup 6 0x331c231803f1e02116452b40258002044c0054013821a3332000c00b000e34640008013002e0d5c1a785a71a5e180c0038d190016189c312863b151a01f42b581dd1bae33c200bc0071a32002c31d863d1a62005c16d807103ae030467840178016001c312863b0ce618a4216808100d62a3407a88a90c29004e000863b008e002c33a863d0ce60f24696832d06460ca46988d2b1a5e043c252811502060ec405a842d19d233641be80e90b223f143dd4001801618f400b8d2f0002011c19a83291a56188c6964001800e346400b8d2f0026140c005863b0c0600941a783551a5a34ac07080011bae33c42a388c718ed009600b86750796149200bc3e50c7607e4009c63b0c7a004c1f883ef008e0bcc6958087100e17940ad400b802e002c00386731129005e0058013800e169a007c6751e89002e007800b000e18ec039854b0026005c03e80251932343c6808bf900563bca012c63b002e01f400980730a96003c00580070ce600a40d78491030600945fc80271a122d1c015cee30d66443c03040278c0601f2012c01700fa002c0184017801e005c0f08024802f001c00780e31a01004e0058007002606bc0c68f1d03e606cc02580171a463264658802b1a39005e00b8013031a06cc02581af03e63c74007800b004e07546848caf1a0a00ae1c283370f69009e00b800f004b038c64a401780263c74005818d0366012c01281af03e6003c003807d002e021401886730cea0edc31e86031a1234e41128285063a017435d87170479005e0038d23193232c468e8a89011d004e039800f0016001c31386250c7618f4339802700fa00a46918c9919de3404015856b002e07cc11081f9019a443c009830d0b0a151c49389b51a3a01141a382fb1a4a0df4230867c8053003c013807d001600a4018c603194900a6007802700fa002c01486031a1100a6039863b001e009c03e80290056152c5a48ee30d66443c7a040298016180c67c4027804e00a464981d519d900a60ed8a3e804f001c64c8cef03a2340200bc0730a96003c00580070c7630cc03e910f002e180c6528d0919f22fe407e8b48802f18ec0038cef129e0682007c63b151a002c00386750ce6005c6918027031600c405781af1a3a0edc658800f0921009e0138007002e326467781df00f9009e00380171932002c6918341008e152c2fe8d290ac2347c1ae8361004e0274003803119de077c34686b50d8200a4658802b1f962cec69040298d721bdc0038111022e04146618ce719ae1eec09f83d30629009e0038d19002f152c0058017004e17fc3018d510ac234fc198804706ba00a4018c04b1e9500a60f0800717f218ec3398cf900563f2c6a28b3b197608840ff85c90341009e00b81e100f9005e0058ca50c06001c33a867300fa0774649818b1e9602bc0d7804b076e322c2488c9f001f28b41c280d101ad002e036800b0216024a005c06d00160ee46a3809300da002c65380071a4a003c67d802b068a02446a0400b81260d140038063001600c400b804f0132339c1de80571a4d005e007801701260d140368b37026a002c031831d004e00ac03280910d721bdc014806f077a350c5228ceb02fa2d82014c135029e33ac52283bd1a85009e09a8345063a33d40488029197a053c67187110d721bdc1de8a4519f9005e018800b00c6003c0498345002e013c04d8cf5195a009c048409b8ce6001c110863d1e9a0c7431d802b00ca1ad43608091196e07fc7a881351ad2116c0b88cc8812318ec06586ac809f003c003863b1a3e33bc0ef802b01963f2a018c3df0125002e0318093063a003c003800b06fa0e441d28cf71a4200c465c400b80c6003c0498345063a001c31e804f1676011469e8cf71a420bec0158065058a1acc39d800b077e352a027c63d1e9a018c0078093063a001c31d8673044202446b4845b013633bc6588cc31156013c05381708137003c22d8673000e088431d809b034232b204dc1e1001e116c31d893e8123005c0038135077233dc6908cb903ba3e8478c8f5080c7024c1a2806300db18ec0fc83bf0696189c312863b0aca2a32032c1db1455018e6508ca70c4e1894315863b0ce618a41dc83bf077a0f7c65185b31952114c31c815b085e05a202bc0070136005c68f86d3085e0804661403183b61bf40184017800e026c0488cb0801f01b400780570546001c31386250c762a3445a8567215617cc0ad829f002d003e007809300ca001c33a863b0c7a19cc0c58f4b035e22d42488a2d01a2249c06480171322045c0854057801e0314049831d00ca001c31d863d0ce602f40c58ee71e9606bc0578d1b193a00940f98491196a0784516805701a2018a071c00703b2075c64c40bd8c4e189403983bf0acd003e31d8a8d0126019400386750c4e189431d863d017a0d2c18980eb0ace038c07b8109001e349466b8ce70796149c0768d26801f019404980bd069603ac071810901ee189c3128567062619d431d863d001e329c6478c910796149c65480ed903e036c28384310b0a309a007c06501260c7405e834b01d6038c08480f70c4e18942b3854b0136078438886b30d763b8c38b81af01da1b6c04d8d1519fe33546728b4702c2003c3fc83cb0862345a076c1f3044608f2071c6270c4a159c2a58007191a33346618cc7197e315c7df82250d661ad477186c11de6) (ReplayFast.packedGroup 6 0x18402a8c870c0e0a242a1907f186a219c42e86490cc60b5414182bb01ba1c2444188eb0065007e09288c71f4e0184266812f00ca007c37f89f30099007e030801f00762994322401f803e0182032c4cd025e08fc0c7880d08160622031c8c715ce24ea030c8c722dd017646383e10015016e2ba804680ab231c0928fa7118e0154092800f13bd015602a88f900290156463800b118e24c2028c2091609013e4638b6316ce173c5b4404b825a0012021c401000900f631a8828806b0174002402f96ce2d8c5ae8b348023321c5038c34801f039c03a800f03f1002e0178b0d0b5e00d4586800b0a862d6c00280111d5e05ec60783f9007a0054025804f0b8a010a025c01118f6251c63a800518ee222c8bd87ad0fbe048c7844035806a1562005cac1005e012c63a8b0d185e00140058c5b00a216bc0088c7b009e31dc030881d008e0d940464051802206f4617800b18b631ec44589a50f021dec14f87e50f1e24dc78187150ac60a8c2e580db0a25012e5868c2f01162d6c125802f0096002e00585ae809700142e081ed002231ec3248c5b0096172c2db8365102a14bc4c5404b87f61c5429b87df02461dec50c818480232b04157801108820142008c01118b6012c51282af18ee2c3414f8937007e2f941e989cf0afa177c32d82730d22137427f85cb012a1dec4d2404b95820914072402f961a16bc560802f0016019462d402fa34a002c200840701b6316c03184b7005d010e63d8c5b00aa2f9402e80051116158c607895f2322011a01ac9cf161a022c5ad917703ea17040f680bb017200d40e38ad513960ad402d403da2ee002e269817f0086002c01b804b18ee31d40088c7b0b9e1ef40338b5b161a092c1518a610c96108c0358ef90fbe1dec01e847f222500f621e8489007901ae15a821303de273c0e98e1280cf05fc2698f05203a0854483839880ab140c26e84e3128e1454617402f98ee2f941e98c7b099a04bc0178c7500aa30bc28a83c31eb10196281803e80230abc0da85df00223f9c63b857d139d01460288e5c80c7171402e406188ce0f5402a40018002052a02ec001217d0166000844a80af00041c4404f80022952025c00121cd01160008e78807f00042ae4037800219e2018c4cb000900ae60c8004805300bc0024027825e0012012c0011821003e0009104800f161c0234005805600a40078b3108be009c0028047004a22747538e65005a2fbc1518007079e16e40418078804b00a4013804705ba103c1be800f000a00940bd828d05860bcc018824520fa06bc0e5803705e23832018c02b00520df4013804707e6391c1e783d1187d00ae0078075000900a6007800500ea0004014800f004e011c002855d17aa2f245eb808305c201e40158bd1051a191c83e8bd880573a9c0074029801e21e40024027a316003a012d0cd001d005e2c7804680270004385400f918e311c007858f1379003e6238047211e257c507400d85c2011a005c0011ced001e44e8bfa800b001414f8aef000a0a7c1f18af7000e462c023858715e9001e0008005053e0f8c57b8b310ffa171433c8067000e011c055849709b5001e14f91b2800b001c496828d000a001c496800b20fa24aa005c90d11a20a3402c400787c624a2002d0cd01a224b2000c00b001e044c33a800508be004c2968001000e19cc308800d0c4e18ec31e8a8d228a207c16d858901b5004e00680010016001c31d86730025003e00680010016001c31d8673001e004e1a68012801f000400386730c220094006800508be002c33a863b0c7a005c69a8d191a5634bc00788d90c02041c45880b5110e10543534025801a000400580070c7619cc1a480138c1e004a002c00b000a040c0058005020234c2002c0050002203c00080070ce6183c0394005878e000400386730c1e0014005863b001a0d34009400d8002001c339860f0125001600680010016189c3128025000a117401387e70acd009e00080070ce6184431d81fc804b000400386730c22002c31d834f0027203c546400d801a000400386730c22189434786750c4e18ac3148d551a4a115c2928d531a9a350430081b7078218e2006c00105fe1174407800d1aaa33746a984370aa2034a006c2ff08ba002c0028355023200040038d3519b234cc6978d2b1a3208a40b780a30019001600586750c7618f44b984a48003002c0008013000a18a408086250796372c08981190cea149c6eb88c70c4e18ec31e8025069a15ac01385df01b615dc16d4025801619cc00980071bae189c312863b0c2a1c9454640138002002c08c88c70002001c31d86730792004c67d80270342086c1448a2c80270f240098005118e0004005802906a6040410080c519a2009469b843319b500a60098201085a0f24062800500020d64005867512fe01c40808cd0804b18ec31e84150a8e303a009c001004a004a013cd0b0c4e189431d8d410ad6037a009c00b0232004a012c45f000a231c000800b000e19d4312863b0c5204040868cbd198607744e78547198e0d244bf845900e1001600580070ce600943218004804b1b3c005400580160e2c0058001021a040408c8025008e231c33a863b0c7a057401380050052338c6568cfb027e21a41004029918e18ec0d04005800e32f466181ff0009009e023800b0c4a18ec31e862914f6291c0b882e1199a)) (q (ReplayFast.packedGroup 6 0x37c00c40058006134c0bf800100ae002c058845f0731000e000801500060f34002800f0cd2033a007c001001615dc00c40058006000400e80450125000e000801d0006011432a4003801600040378005003a000c03684e1001e01cc00a801105c6463c176801f00e221dc00c8577019d007e000858900310076002800f000201bc00a80bf0b7a1954049800b0022007426e84e11b5e01b200ec001001e001405f8655002a16f4049800b00e60b8c33b83f902f6422c091904b0efa1dfc3b38755083606641c7401180e601bc00f80af09be014a002c00f000201cc0378015019600d402b80bf00e21954049800b05c6001400f80af1e9e1a8c3b283650f1e456406e40058002005401a800b001e01cc05f865505c6032c02b8093004e022c01980c90176001406d806d09ba0d942d683870532098c3a7400f800200540088035017e003a008c001002a0164000806f146a0054045809309ae23ac0bd80d51d5e229c0ab801f1fbe046c091845f1e75003e013804301b2135c013800f008243dc896400f819a035c06d4003960a00744ad4001804a004400182d7004e048c32f82b3001600042998295227a1a4426e85cb083a02ca001c011055e00042cc8011001e02dc07281c70006405c42b80510039000e00880250002166400780b7052a39741e583c70c5e196c00e8097000500060088295000229bc5464011801e181c0058021000214cc00880cb004e00ac7d980550d6200a4151802301ba036c26e83f50c6e1a0c14d81e3111e0304125804e804700a41518011004e3ecc010800100560d941e083c51482033c06983c300c2012c3178633004642dc2b740298022009c14b863700c100860148011809a00f43038001007e00b4026802b00d600447d98020802301f41b384e1001614cc32580110c42092484382970f020a8c3f289f8805b00fc015804d0016018c00085cf005e01e41b388c1040602343d38eaf0f3a1d9c04a802d223a254c12d80c0805f00042e7800b0a6613845ae806501023abc04383f9005e078c5028a8500720212017c4e10bf60a6414d82a304920944341864b005d01965ae85fb07f6192405e87df0f4a1f043f185a280c7013401ec03d2045013602680750c0e013403585890015013630381230056002c02680c100c60004299803f00021384017864b049600445ae85cf22f614dc3ef80810ef63abc8258086802301f41b38f97018a0fe40478eaf0021018e30389f0809b002c031804d0efe1ea46e3808b01690136031812300560134045800080c700ac27086070246018c757803f010202f47838eb080c7181c091802b001600fc12884e1010e412c3bf87810f521f94054806315aa0002031c07d01d20a0471f8684809b0d9c800875722360234757802c8057181c02680cb005600fc0778fb300aa018431b8043053602740f483111cdd018606580db0786001202ac0c901a20012026c02b007e0194076800b00c2000429983671f660154060824b00c63abc02680a707f21da43a9879d0ece294c88e40638122018c0558ac480c32b54077402b81de2b540138123007e0194076806700c2002c00080c71d5e0244031802b11ca067a063c065009a029c06340ef8c0e15e2076c06707a60182073c0e71ca5037601380cb01b903ae04d83bd11b207e205ac0b5000103a603e85cf00c9039e72a84a91bd9028e14f80a28123024403084df00c5031e1fc80c68177032405d8004808f0cac02340e387aa011a070c301008d037e2ca8046800b12fc00240dd8982001206dc4c30009035e1bc800481a70dd400240d189f20012066c4090009032e26680048193101c00240c58c92262a060c8b30c0e22c205ec07d00ca138c38a855f0152172c50b8000817713ec00240b9879e011a05ac53303c641a2015c001008e0b7c394802a805f231c01740b3918e24d2005c8c7001500264638008815f231c48e4003918e000a055c8c7016502a646381c8814f231c48740a3918e24f204ec8c70fa9026e46384188133231c5fe4095918e239a049c8c70381024646381e4811f231c61b408d918e309a044c8c715d1021e4638bce810b231c59a4083918e2b1a040c8c717a501f64638bea80f3231c5ef4077918e2b6203ac8c7138d01ce4638a4680e3231c545406f918e29c2036c8c7151d01ae4638c6680cf231c6444065918e2fb2031c8c7187501864638c6a80ab231c5b4404d918e305a01dc8c7164500ce4638a0c8043231c5b3401f918e295a00cc8c712ad00464638c148003231c00f800500c201546438063001e31946dc804d17d2000402383cf2322304c7578c3508ce3cec0918088800301844af88c700c2018c0078c65009a2fa464283d302f600042428c1313b20154643801f1b7204d4092803b0496001400c802105460042010c64b0c2e09a423088188023231c14c8155018a02a40054001918e01345f48055190e007c0308063001e36e4632803b000a048c095801118262974151800100310046030806311d601dc00884028033231c6328c8507a60154643864b024a103c1fc904b0efa1e043bd88510fca1e3c297867f0a1a172c29f914500650046463801f000a0184031800f18ca00ec02a8c870032008405b80230546048c0088a5d1d5e304a026c061004a018a01dc8c716c6231c7d98123055a371c128801f000a) (ReplayFast.packedGroup 5 0x828d000200140018ea700260294009800f000a000c56f80010022004c8c58005001a000400880070ca2004c8c5800b001200140018b3108be1d8c3b6829f11ba235c27180e11415004600080130021001e0008013110a001c8668978800f000400a80132316002c004800500062cc422f800f000e25d44c2897d119202b427180e1157622e2006c00100062cc422f800c802b00040098ea7219a25da009c001000a000c009806911e1004e000918b002d00460028003110a1eaa006ce931172003446a4009a1aa0002002c17b000201a40024007a19a0002002c2c3048e0004303866d0c5a221400a85e90c19000e000918b0002221402f828d0006003c17980070012001406183f31c8d00160008007001e000c179888500be0a340088295000a2ae45658adb0172138c72383bd1c910016000828d20fa0a54003888500be0044598845f002e0012004c001051a25a483e805b12d5001e001800f013e0c22001c0010006221401f40038002462c0018eeb0001000e00080090026000c0088b3108be2b845838b0f000e0072004c00100260024001801115c22c2c58788850002017c146801880273de4000400980062402003c0e3102100165708b07161e23140024003800e170c01b8001110a017c1468013003600340038295002200c413f800900063922004c00100362cc422f8013001a00c478a87630ef2001c14a8011110a09fc02f828d20fa003c5f983a1072e0ea412c86ed13f6137c78b81230012384402488de80370004003801b003b221402f401b8002003c14a8adb00222b2c14684bb00330004598845f219e06ac0b982a310b1004e8c58000800f00048c58001051a001a002c4e30009001e00080a1000e41f458940119d4e0002007c89d0001002e83e80008007137c2708aea8003000c000809a8013039c2ce80471c9e37ac2548e4a8003030430380010146002a002c0e11591000e001829d001e00440008005002a097c00484d702f603544758157114e01ec7ef84990235004600780090002001400a800b0036022402f809900ee020c74987650f1e004414a85bd1d5a00ea008c05f116215c41e980cf0e0e083401d40098002001400a825f001214f403d85f32289003e002803e8013002c06780030aee0022002c00100260014007808b09a6015c546853d0022006441f83e500f50066269805707860f2c12385bb05263c12008c0010022134c0bf807f02b10046269817f0481003e000800b0162117c24e4005800216fc02e4003801e000c41f8001000a03ac001400f80020014038800307ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28628 : (runProg 6 (evenMask 217) (s28628,get4 s28628 0) p28628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h96 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4119,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z1093 30),Z5214,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2115 121),(R Z5768 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z7490,Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4595,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1389,Z5304,Z1389,Z1389⟩,⟨Z2271,Z5867,Z2271,Z2271⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z580 76),(R (R Z4946 u90 90) u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1773,(R Z5400 u90 90),Z1773,Z1773⟩,⟨(R Z2450 u79 79),Z6406,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3501⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5099 u84 84),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1928,Z5669,Z1928,Z1928⟩,⟨(R u52 Z2675 52),Z6887,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4227,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),Z5255,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z7558,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4663,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2287 76),Z6002,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3322⟩,⟨⟨(R u76 Z598 76),(R Z5015 u114 114),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1820,(R Z5416 u90 90),Z1820,Z1820⟩,⟨Z2493,Z6510,Z2493,Z2493⟩,Z3572⟩,⟨⟨Z875,(R Z5148 u84 84),Z875,Z875⟩,⟨Z1961,Z5688,Z1961,Z1961⟩,⟨(R (R Z2740 u54 54) u61 61),Z6925,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4295 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1206 u32 32),Z5272,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2217,Z5821,Z2217,Z2217⟩,⟨(R u57 Z3019 57),(R Z7692 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4727,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5368 u90 90),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2345 u125 125),Z6122,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3373⟩,⟨⟨(R u30 Z664 30),(R Z5058 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u52 Z1837 52),Z5472,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2548 121),Z6638,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z942,(R (R Z5172 u84 84) u114 114),Z942,Z942⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5704,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u126 Z2807 126),(R Z6996 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4511,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1352,Z5288,Z1352,Z1352⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z7823,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z512,Z4922,Z512,Z512⟩,⟨Z1726,(R (R Z5384 u90 90) u114 114),Z1726,Z1726⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R (R Z5078 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1869 u116 116),Z5503,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2658,(R Z6769 u28 28),Z2658,Z2658⟩,Z3696⟩,⟨⟨(R u52 Z989 52),(R Z5196 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u103 Z2058 103),(R Z5738 u114 114),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2850 u39 39),(R Z7253 u28 28),(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4147 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,Z5218,Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2914,Z7506,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z308 7),Z4615,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5309,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u76 Z2275 76),Z5872,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3255⟩,⟨⟨(R u76 Z584 76),(R Z4950 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1791 u39 39),(R (R Z5404 u90 90) u114 114),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2463,Z6430,Z2463,Z2463⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5128 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1946 u46 46),(R Z5674 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u52 Z2679 52),(R Z6891 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z5259,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z5801,Z2187,Z2187⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5355 u90 90),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2310,Z6018,Z2310,Z2310⟩,Z3327⟩,⟨⟨(R Z625 u29 29),(R Z5030 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u52 Z1824 52),Z5449,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2504 u128 128),Z6530,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3609⟩,⟨⟨Z884,(R Z5154 u84 84),Z884,Z884⟩,⟨Z1968,Z5692,Z1968,Z1968⟩,⟨(R Z2745 u61 61),Z6946,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4307 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5276,Z1235,Z1235⟩,⟨Z2226,(R Z5827 u114 114),Z2226,Z2226⟩,⟨(R u57 Z3030 57),(R Z7745 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,(R Z4906 u84 84),Z459,Z459⟩,⟨(R u1 Z1666 1),(R Z5372 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z6142,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3382⟩,⟨⟨Z680,(R Z5064 u84 84),Z680,Z680⟩,⟨Z1848,Z5478,Z1848,Z1848⟩,⟨(R (R Z2585 u54 54) u58 58),Z6662,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5178 u84 84) u114 114),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5709,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R Z2821 u114 114),(R Z7058 u28 28),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4535,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5292 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z5851,Z2248,Z2248⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z519,Z4928,Z519,Z519⟩,⟨Z1735,(R Z5388 u90 90),Z1735,Z1735⟩,⟨(R Z2423 u39 39),(R Z6310 u28 28),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1893 u39 39),Z5508,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R Z2662 u116 116),Z6807,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3712⟩,⟨⟨(R u93 Z1054 93),(R Z5200 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u103 Z2064 103),Z5748,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2854 103),Z7337,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4171 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z2140,Z5781,Z2140,Z2140⟩,⟨(R Z2928 u128 128),(R Z7528 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1485 93),(R Z5317 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5970,Z2279,Z2279⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z588 76),Z4964,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u103 Z1797 103),(R Z5408 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6462,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u65 Z847 65),(R Z5133 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,Z5679,Z1951,Z1951⟩,⟨(R u52 Z2683 52),Z6895,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4267 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5263,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z5806 u114 114),Z2196,Z2196⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4695,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1586 96),(R Z5359 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6058,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R u93 Z644 93),Z5040,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u52 Z1828 52),Z5454,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2509 57),(R Z6554 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5160 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1973,(R Z5696 u114 114),Z1973,Z1973⟩,⟨Z2764,Z6953,Z2764,Z2764⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4475,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5280,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2234,Z5835,Z2234,Z2234⟩,⟨(R u57 Z3034 57),(R Z7753 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,(R Z4913 u84 84),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R Z5376 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6178,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨Z693,(R Z5068 u84 84),Z693,Z693⟩,⟨Z1855,Z5486,Z1855,Z1855⟩,⟨(R u52 Z2619 52),Z6686,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3672⟩,⟨⟨Z973,(R (R Z5182 u84 84) u114 114),Z973,Z973⟩,⟨Z2042,Z5717,Z2042,Z2042⟩,⟨Z2829,Z7096,Z2829,Z2829⟩,Z3861⟩⟩,⟨⟨⟨Z268,Z4559,Z268,Z268⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2256,(R Z5856 u114 114),Z2256,Z2256⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4933,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1753,(R Z5392 u90 90),Z1753,Z1753⟩,⟨Z2430,(R Z6362 u28 28),Z2430,Z2430⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R (R Z5086 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 Z1899 103),Z5659,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u52 Z2667 52),(R Z6843 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3722⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5204 u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2073,Z5754,Z2073,Z2073⟩,⟨Z2862,Z7402,Z2862,Z2862⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),Z5251,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5790 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z7543,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4647,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5321 u90 90) u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u76 Z2283 76),Z5986,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3317⟩,⟨⟨(R u76 Z592 76),Z4999,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u103 Z1808 103),(R Z5412 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2484,(R Z6494 u28 28),Z2484,Z2484⟩,Z3551⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,Z5684,Z1956,Z1956⟩,⟨Z2719,Z6900,Z2719,Z2719⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4281 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1189,Z5268,Z1189,Z1189⟩,⟨Z2209,Z5815,Z2209,Z2209⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7596 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4711,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1649 96),(R Z5363 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,Z6078,Z2336,Z2336⟩,Z3355⟩,⟨⟨Z654,Z5048,Z654,Z654⟩,⟨Z1833,Z5466,Z1833,Z1833⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨Z917,(R Z5167 u84 84),Z917,Z917⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5700,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R Z2770 u125 125),Z6976,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4495,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5284,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2239,(R Z5840 u114 114),Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z7804,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,(R Z4918 u84 84),Z484,Z484⟩,⟨Z1712,(R Z5380 u90 90),Z1712,Z1712⟩,⟨(R u126 Z2394 126),(R Z6194 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3415⟩,⟨⟨(R Z702 u94 94),(R Z5072 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1865 u116 116),(R Z5496 u114 114),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,Z3689⟩,⟨⟨(R u52 Z980 52),(R Z5188 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2053 u39 39),Z5727,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2838,Z7158,Z2838,Z2838⟩,Z3875⟩⟩,⟨⟨⟨Z293,Z4579,Z293,Z293⟩,⟨Z1381,(R Z5300 u114 114),Z1381,Z1381⟩,⟨(R Z2267 u12 12),(R Z5861 u114 114),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z576 76),(R Z4940 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1762 u114 114),(R Z5396 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u103 Z2438 103),Z6382,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3475⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5095 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1914,Z5663,Z1914,Z1914⟩,⟨(R u52 Z2671 52),Z6874,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3733⟩,⟨⟨(R u30 Z1081 30),Z5210,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2873 u87 87),Z7418,(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1099 u54 54),Z5215,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u52 Z2897 52),(R Z7491 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4599 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨(R u76 Z2272 76),Z5868,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z581 76),(R Z4947 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1787 u39 39),(R Z5401 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,Z3503⟩,⟨⟨Z811,(R Z5100 u84 84),Z811,Z811⟩,⟨Z1931,Z5670,Z1931,Z1931⟩,⟨(R u52 Z2676 52),Z6888,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4231 u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7560,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R Z5352 u90 90),Z1553,Z1553⟩,⟨(R u76 Z2288 76),Z6006,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3323⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R u52 Z1821 52),(R Z5417 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2498,Z6514,Z2498,Z2498⟩,Z3574⟩,⟨⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨Z1962,Z5689,Z1962,Z1962⟩,⟨(R (R Z2741 u54 54) u61 61),Z6926,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u32 32),Z5273,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,(R Z5823 u114 114),Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R Z7738 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4731,Z436,Z436⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5369 u90 90),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2346 u125 125),Z6126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3375⟩,⟨⟨(R u30 Z666 30),(R Z5061 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u52 Z1838 52),Z5473,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2550 121),Z6642,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨Z943,(R Z5173 u84 84),Z943,Z943⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5705,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u126 Z2812 126),(R Z6998 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4519,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨Z2244,Z5846,Z2244,Z2244⟩,⟨(R u121 Z3059 121),Z7826,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4925,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1729,(R Z5385 u90 90),Z1729,Z1729⟩,⟨Z2407,Z6294,Z2407,Z2407⟩,Z3427⟩,⟨⟨(R u7 Z713 7),(R (R Z5079 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1870 u116 116),Z5504,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2659,Z6793,Z2659,Z2659⟩,Z3707⟩,⟨⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨(R u103 Z2059 103),(R Z5740 u114 114),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2851 u39 39),(R Z7254 u28 28),(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4159 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,Z5219,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z5774 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2920,(R Z7512 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),Z4619,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1427 96),Z5310,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,Z3256⟩,⟨⟨(R u76 Z585 76),(R Z4951 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1793,(R (R Z5405 u90 90) u114 114),Z1793,Z1793⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,Z3521⟩,⟨⟨(R u65 Z840 65),(R Z5129 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5675,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u52 Z2680 52),Z6892,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2188,(R Z5802 u114 114),Z2188,Z2188⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4683 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1578 u32 32),(R Z5356 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6030,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3328⟩,⟨⟨(R u93 Z631 93),Z5031,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1825,Z5450,Z1825,Z1825⟩,⟨(R Z2505 u128 128),(R Z6538 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3610⟩,⟨⟨Z887,(R Z5155 u84 84),Z887,Z887⟩,⟨Z1969,(R Z5693 u114 114),Z1969,Z1969⟩,⟨Z2748,Z6947,Z2748,Z2748⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4311 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z5277,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨(R u57 Z3031 57),(R Z7748 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4909 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5373 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z6146,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3384⟩,⟨⟨Z682,(R Z5065 u84 84),Z682,Z682⟩,⟨Z1849,Z5479,Z1849,Z1849⟩,⟨Z2613,Z6670,Z2613,Z2613⟩,Z3665⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5179 u84 84) u114 114),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5712,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2825,(R Z7072 u28 28),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),Z5293,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2250,Z5852,Z2250,Z2250⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u76 Z522 76),Z4929,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1739,(R Z5389 u90 90),Z1739,Z1739⟩,⟨(R Z2425 u39 39),Z6322,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R (R Z5083 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u39 39),Z5656,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2663 u116 116),(R Z6808 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3713⟩,⟨⟨Z1056,(R Z5201 u90 90),Z1056,Z1056⟩,⟨Z2067,Z5750,Z2067,Z2067⟩,⟨Z2856,(R Z7355 u28 28),Z2856,Z2856⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4183 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1115,Z5248,Z1115,Z1115⟩,⟨Z2145,Z5784,Z2145,Z2145⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7530 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4635,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1487 93),(R Z5318 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2280,Z5974,Z2280,Z2280⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z589 76),Z4995,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1799,(R Z5409 u90 90),Z1799,Z1799⟩,⟨(R Z2479 u64 64),Z6466,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3546⟩,⟨⟨(R u65 Z849 65),(R Z5135 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,Z5680,Z1952,Z1952⟩,⟨(R u52 Z2684 52),Z6896,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4271 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z5264,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R u121 Z2961 121),(R Z7592 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4699,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1592 93),(R Z5360 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2321 u61 61),(R Z6062 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3351⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5042 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1829,Z5460,Z1829,Z1829⟩,⟨(R u57 Z2512 57),(R Z6558 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5162 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1974,(R Z5697 u114 114),Z1974,Z1974⟩,⟨(R Z2766 u125 125),Z6955,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),Z5281,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z5836,Z2236,Z2236⟩,⟨(R u121 Z3045 121),(R Z7754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4914 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),Z6182,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3390⟩,⟨⟨Z696,(R Z5069 u84 84),Z696,Z696⟩,⟨Z1857,Z5492,Z1857,Z1857⟩,⟨(R u52 Z2620 52),Z6690,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3674⟩,⟨⟨(R u52 Z974 52),(R Z5184 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2044,Z5723,Z2044,Z2044⟩,⟨Z2830,(R Z7097 u28 28),Z2830,Z2830⟩,Z3863⟩⟩,⟨⟨⟨Z269,Z4563,Z269,Z269⟩,⟨Z1375,Z5297,Z1375,Z1375⟩,⟨Z2259,(R Z5857 u114 114),Z2259,Z2259⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z573 76),Z4934,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1759 u114 114),(R Z5393 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u103 Z2432 103),Z6370,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3470⟩,⟨⟨Z758,(R (R Z5087 u84 84) u90 90),Z758,Z758⟩,⟨Z1905,Z5660,Z1905,Z1905⟩,⟨(R u52 Z2668 52),(R Z6845 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3725⟩,⟨⟨Z1076,(R Z5205 u90 90),Z1076,Z1076⟩,⟨(R Z2082 u72 72),(R Z5755 u114 114),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2863 103),Z7408,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R Z5252 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z7549,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4651 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5323 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u76 Z2284 76),(R Z5990 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3318⟩,⟨⟨(R u76 Z594 76),Z5000,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1815 u67 67),(R Z5413 u90 90),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2485,Z6498,Z2485,Z2485⟩,Z3564⟩,⟨⟨(R u65 Z856 65),(R (R Z5142 u84 84) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5685,Z1957,Z1957⟩,⟨Z2731,Z6919,Z2731,Z2731⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4283 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z5269,Z1195,Z1195⟩,⟨Z2210,Z5816,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7613,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5365 u90 90),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2339,Z6082,Z2339,Z2339⟩,Z3357⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨(R u52 Z1834 52),(R Z5467 u114 114),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2525 57),Z6618,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3642⟩,⟨⟨Z926,(R Z5169 u84 84),Z926,Z926⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5701,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R Z2771 u125 125),Z6987,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4499,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u30 Z1305 30),Z5285,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2240,(R Z5841 u114 114),Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z7808,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4919 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,(R Z5381 u90 90),Z1720,Z1720⟩,⟨Z2396,Z6202,Z2396,Z2396⟩,Z3417⟩,⟨⟨(R Z703 u94 94),(R (R Z5073 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1866,(R Z5497 u114 114),Z1866,Z1866⟩,⟨Z2652,Z6734,Z2652,Z2652⟩,Z3690⟩,⟨⟨Z982,(R Z5190 u84 84),Z982,Z982⟩,⟨(R Z2054 u39 39),Z5730,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2840,Z7160,Z2840,Z2840⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4583,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1384,(R Z5301 u114 114),Z1384,Z1384⟩,⟨(R Z2268 u12 12),(R Z5862 u114 114),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3211⟩,⟨⟨(R u76 Z577 76),(R Z4941 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1763 u114 114),(R (R Z5397 u90 90) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2439,Z6386,Z2439,Z2439⟩,Z3491⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R (R Z5096 u84 84) u114 114),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1922 u69 69),Z5665,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u52 Z2672 52),Z6884,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3735⟩,⟨⟨Z1082,Z5211,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5762 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7449 u28 28),Z2878,Z2878⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4125 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5216 u114 114),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5770,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7497,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4603,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1392,Z5306,Z1392,Z1392⟩,⟨Z2273,Z5869,Z2273,Z2273⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z582 76),(R Z4948 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1788 u39 39),(R Z5402 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2459,Z6418,Z2459,Z2459⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5101 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5672,Z1937,Z1937⟩,⟨(R u52 Z2677 52),Z6889,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3753⟩⟩,⟨⟨⟨Z35,Z4235,Z35,Z35⟩,⟨(R u7 Z1135 7),Z5257,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z5799,Z2183,Z2183⟩,⟨(R u121 Z2949 121),Z7565,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4671,Z387,Z387⟩,⟨Z1571,(R Z5353 u90 90),Z1571,Z1571⟩,⟨Z2289,Z6010,Z2289,Z2289⟩,Z3324⟩,⟨⟨(R Z620 u29 29),Z5022,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1822,Z5447,Z1822,Z1822⟩,⟨(R Z2501 u128 128),Z6518,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3575⟩,⟨⟨Z879,(R (R Z5151 u84 84) u114 114),Z879,Z879⟩,⟨Z1963,Z5690,Z1963,Z1963⟩,⟨(R (R Z2743 u54 54) u61 61),Z6931,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4303 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1223 96),Z5274,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2222,(R Z5825 u114 114),Z2222,Z2222⟩,⟨(R u57 Z3022 57),(R Z7742 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨Z1659,(R Z5370 u90 90),Z1659,Z1659⟩,⟨(R Z2347 u125 125),(R Z6130 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨(R u30 Z669 30),(R Z5062 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1845,(R Z5475 u114 114),Z1845,Z1845⟩,⟨(R u121 Z2551 121),Z6654,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨Z958,(R Z5175 u84 84),Z958,Z958⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5706,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 Z2813 126),Z7012,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4523,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5290,Z1358,Z1358⟩,⟨Z2245,Z5848,Z2245,Z2245⟩,⟨(R u121 Z3060 121),Z7831,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4926,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1732,(R Z5386 u90 90),Z1732,Z1732⟩,⟨Z2411,Z6302,Z2411,Z2411⟩,Z3430⟩,⟨⟨(R u7 Z714 7),(R (R Z5080 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z6795,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3708⟩,⟨⟨(R Z1044 u29 29),(R Z5198 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u103 Z2061 103),(R Z5741 u114 114),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,(R Z7297 u28 28),Z2852,Z2852⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4163 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1109,Z5220,Z1109,Z1109⟩,⟨Z2131,(R Z5776 u114 114),Z2131,Z2131⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7523 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4623,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5311,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u76 Z2277 76),Z5958,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3257⟩,⟨⟨(R u76 Z586 76),Z4958,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1794,(R (R Z5406 u90 90) u114 114),Z1794,Z1794⟩,⟨(R (R Z2475 u46 46) u64 64),Z6438,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u65 Z843 65),(R Z5131 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5677,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u52 Z2681 52),Z6893,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5804 u114 114),Z2189,Z2189⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4687 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5357 u90 90) u114 114),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3333⟩,⟨⟨Z632,Z5034,Z632,Z632⟩,⟨(R u52 Z1826 52),Z5451,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2506 u128 128),(R Z6542 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3613⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5158 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1971,(R Z5694 u114 114),Z1971,Z1971⟩,⟨Z2755,(R Z6949 u28 28),Z2755,Z2755⟩,Z3809⟩⟩,⟨⟨⟨Z87,Z4339,Z87,Z87⟩,⟨(R u57 Z1244 57),Z5278,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2232,Z5831,Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z7750 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4911 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),Z6154,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3385⟩,⟨⟨Z683,(R Z5066 u84 84),Z683,Z683⟩,⟨Z1851,(R Z5482 u114 114),Z1851,Z1851⟩,⟨(R u52 Z2614 52),Z6674,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3670⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5180 u84 84) u114 114),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2030,Z5714,Z2030,Z2030⟩,⟨Z2826,Z7082,Z2826,Z2826⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4547,Z247,Z247⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨Z2253,(R Z5854 u114 114),Z2253,Z2253⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u76 Z523 76),(R Z4931 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1740,(R Z5390 u90 90),Z1740,Z1740⟩,⟨Z2428,Z6350,Z2428,Z2428⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R (R Z5084 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1895 u39 39),(R Z5657 u114 114),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2664 u116 116),(R Z6829 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3716⟩,⟨⟨(R u93 Z1058 93),(R (R Z5202 u90 90) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2068,Z5752,Z2068,Z2068⟩,⟨(R u103 Z2857 103),(R Z7357 u28 28),(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4191 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,Z5249,Z1118,Z1118⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R (R Z2930 u116 116) u128 128),Z7534,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4639,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5319 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u76 Z2281 76),Z5978,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z590 76),(R Z4996 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u103 Z1803 103),(R Z5410 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6478,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R u65 Z851 65),(R Z5136 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5681 u114 114),Z1954,Z1954⟩,⟨(R u52 Z2685 52),Z6897,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4275 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z5812,Z2204,Z2204⟩,⟨(R u121 Z2962 121),(R Z7593 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1637 96),(R Z5361 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2325,Z6066,Z2325,Z2325⟩,Z3352⟩,⟨⟨Z652,(R Z5044 u114 114),Z652,Z652⟩,⟨(R u52 Z1830 52),Z5462,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2515 57),(R Z6566 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5163 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨(R Z2767 u125 125),Z6956,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4487,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),Z5282,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z5837,Z2237,Z2237⟩,⟨(R u121 Z3046 121),(R Z7760 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4915 u84 84) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1703 65),(R Z5378 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z6186,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3412⟩,⟨⟨(R Z699 u94 94),(R Z5070 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1859,Z5493,Z1859,Z1859⟩,⟨(R u52 Z2623 52),Z6698,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3675⟩,⟨⟨Z976,(R Z5185 u84 84),Z976,Z976⟩,⟨Z2047,Z5725,Z2047,Z2047⟩,⟨Z2832,Z7115,Z2832,Z2832⟩,Z3866⟩⟩,⟨⟨⟨Z270,Z4571,Z270,Z270⟩,⟨Z1376,(R Z5298 u114 114),Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R Z5858 u114 114),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z574 76),Z4935,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1760,(R Z5394 u90 90),Z1760,Z1760⟩,⟨Z2433,Z6374,Z2433,Z2433⟩,Z3471⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5092 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u103 Z1908 103),Z5661,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u52 Z2669 52),Z6864,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3727⟩,⟨⟨Z1077,(R Z5206 u90 90),Z1077,Z1077⟩,⟨Z2083,Z5757,Z2083,Z2083⟩,⟨(R u103 Z2865 103),Z7410,(R u103 Z2865 103),(R u103 Z2865 103)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4219,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),Z5253,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5794,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7553,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5324 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2285,Z5994,Z2285,Z2285⟩,Z3319⟩,⟨⟨(R u76 Z596 76),Z5012,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1818,(R Z5414 u90 90),Z1818,Z1818⟩,⟨Z2489,Z6502,Z2489,Z2489⟩,Z3568⟩,⟨⟨Z866,(R Z5145 u84 84),Z866,Z866⟩,⟨Z1959,Z5686,Z1959,Z1959⟩,⟨Z2735,Z6920,Z2735,Z2735⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4287 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u32 32),Z5270,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,(R Z5817 u114 114),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7626,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5366 u90 90),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2342 u125 125),Z6114,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3359⟩,⟨⟨(R u30 Z658 30),Z5054,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u52 Z1835 52),Z5469,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2544 121),Z6630,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨Z938,(R Z5170 u84 84),Z938,Z938⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5702,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z2800 126),(R Z6993 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3831⟩⟩,⟨⟨⟨Z164,Z4503,Z164,Z164⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5286 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,(R Z5842 u114 114),Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z7809,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z493,(R Z4920 u84 84),Z493,Z493⟩,⟨Z1723,(R Z5382 u90 90),Z1723,Z1723⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,Z3422⟩,⟨⟨(R Z704 u94 94),(R (R Z5076 u84 84) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1867 u116 116),(R Z5498 u114 114),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2655,Z6735,Z2655,Z2655⟩,Z3691⟩,⟨⟨(R u52 Z983 52),(R Z5191 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2055 u39 39),(R Z5732 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2848 u39 39),(R Z7178 u28 28),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4587,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1386,(R Z5302 u114 114),Z1386,Z1386⟩,⟨Z2269,Z5864,Z2269,Z2269⟩,Z3231⟩,⟨⟨(R u76 Z578 76),(R Z4942 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1764 u114 114),(R Z5398 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u103 Z2441 103),Z6390,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3495⟩,⟨⟨(R u76 Z797 76),(R Z5097 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,(R Z5666 u114 114),Z1924,Z1924⟩,⟨(R u52 Z2673 52),Z6885,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3737⟩,⟨⟨(R u30 Z1084 30),Z5212,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2099 57),Z5765,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u52 Z2884 52),(R Z7450 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4127 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,Z5217,Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z5771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,Z7498,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),Z4607,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1393,Z5308,Z1393,Z1393⟩,⟨Z2274,Z5871,Z2274,Z2274⟩,Z3254⟩,⟨⟨(R u76 Z583 76),(R Z4949 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1790 u39 39),(R (R Z5403 u90 90) u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2461,Z6422,Z2461,Z2461⟩,Z3506⟩,⟨⟨(R u1 Z817 1),(R Z5127 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5673,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u52 Z2678 52),Z6890,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4237,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z5800,Z2185,Z2185⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4675 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1572,(R Z5354 u90 90),Z1572,Z1572⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,Z3326⟩,⟨⟨Z621,Z5027,Z621,Z621⟩,⟨Z1823,(R Z5448 u114 114),Z1823,Z1823⟩,⟨(R Z2503 u128 128),Z6522,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩,⟨⟨Z882,(R Z5152 u84 84),Z882,Z882⟩,⟨Z1966,Z5691,Z1966,Z1966⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6936 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4305 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5275,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2224,(R Z5826 u114 114),Z2224,Z2224⟩,⟨(R u57 Z3029 57),(R Z7743 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z450,(R (R Z4905 u84 84) u90 90),Z450,Z450⟩,⟨(R u1 Z1663 1),(R Z5371 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z6138,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3380⟩,⟨⟨Z679,(R Z5063 u84 84),Z679,Z679⟩,⟨Z1846,Z5477,Z1846,Z1846⟩,⟨(R u52 Z2576 52),Z6658,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3661⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5176 u84 84),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5707,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z2818 126),Z7023,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),Z5291,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,Z5850,Z2247,Z2247⟩,⟨Z3071,Z7847,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u12 12),Z4927,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1734,(R Z5387 u90 90),Z1734,Z1734⟩,⟨Z2413,Z6306,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R Z5081 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨(R Z2661 u116 116),(R Z6796 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3710⟩,⟨⟨Z1046,(R Z5199 u90 90),Z1046,Z1046⟩,⟨(R u103 Z2062 103),Z5745,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2853,(R Z7322 u28 28),Z2853,Z2853⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4167 u84 84) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z5221,Z1112,Z1112⟩,⟨Z2136,(R Z5777 u114 114),Z2136,Z2136⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7526 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z4627 u114 114),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u93 Z1484 93),Z5312,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2278 76),Z5962,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z587 76),Z4962,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u103 Z1796 103),(R (R Z5407 u90 90) u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6450,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R u65 Z845 65),(R (R Z5132 u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5678,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u52 Z2682 52),Z6894,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4251,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5262 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z5805 u114 114),Z2194,Z2194⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4691 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5358 u90 90),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6050,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3339⟩,⟨⟨(R u93 Z635 93),Z5037,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨Z2507,(R Z6550 u28 28),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5159 u84 84) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1972,(R Z5695 u114 114),Z1972,Z1972⟩,⟨Z2761,Z6951,Z2761,Z2761⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4363,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5279 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2233,Z5833,Z2233,Z2233⟩,⟨(R u57 Z3033 57),(R Z7751 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4912 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),Z6166,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨Z689,(R (R Z5067 u84 84) u114 114),Z689,Z689⟩,⟨Z1853,Z5484,Z1853,Z1853⟩,⟨(R u52 Z2616 52),Z6678,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3671⟩,⟨⟨Z971,(R (R Z5181 u84 84) u114 114),Z971,Z971⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨Z2827,Z7084,Z2827,Z2827⟩,Z3860⟩⟩,⟨⟨⟨Z267,Z4555,Z267,Z267⟩,⟨Z1372,Z5295,Z1372,Z1372⟩,⟨Z2254,(R Z5855 u114 114),Z2254,Z2254⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z529 76),Z4932,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1749,(R (R Z5391 u90 90) u114 114),Z1749,Z1749⟩,⟨(R u103 Z2429 103),Z6358,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),(R (R Z5085 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1897 u39 39),Z5658,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2665,(R Z6842 u28 28),Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u93 Z1067 93),(R Z5203 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2070,Z5753,Z2070,Z2070⟩,⟨(R u103 Z2859 103),(R Z7359 u28 28),(R u103 Z2859 103),(R u103 Z2859 103)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z5250,Z1121,Z1121⟩,⟨(R (R Z2157 u46 46) u58 58),Z5788,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z7536,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4643,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5320 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2282,Z5982,Z2282,Z2282⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z591 76),Z4997,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1805,(R Z5411 u90 90),Z1805,Z1805⟩,⟨Z2482,Z6482,Z2482,Z2482⟩,Z3550⟩,⟨⟨(R u65 Z853 65),(R Z5137 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,Z5682,Z1955,Z1955⟩,⟨(R u52 Z2686 52),Z6898,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4279 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨Z2207,Z5814,Z2207,Z2207⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4707,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),(R Z5362 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2334,Z6074,Z2334,Z2334⟩,Z3353⟩,⟨⟨Z653,(R Z5045 u114 114),Z653,Z653⟩,⟨Z1831,Z5465,Z1831,Z1831⟩,⟨(R u57 Z2516 57),Z6602,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3637⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5166 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1976,Z5699,Z1976,Z1976⟩,⟨(R Z2769 u125 125),(R Z6961 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4491 u114 114),Z141,Z141⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5283,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2238,(R Z5838 u114 114),Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z7767 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4916 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1704 65),(R Z5379 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z6190,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3413⟩,⟨⟨(R Z701 u94 94),(R Z5071 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1862,(R Z5495 u114 114),Z1862,Z1862⟩,⟨Z2625,Z6713,Z2625,Z2625⟩,Z3677⟩,⟨⟨(R u52 Z977 52),(R Z5187 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2052 u39 39),(R Z5726 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2836,(R Z7134 u28 28),Z2836,Z2836⟩,Z3868⟩⟩,⟨⟨⟨Z290,Z4575,Z290,Z290⟩,⟨Z1379,(R Z5299 u114 114),Z1379,Z1379⟩,⟨(R Z2266 u12 12),(R Z5860 u114 114),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z575 76),Z4936,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1761 u114 114),(R Z5395 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u103 Z2435 103),Z6378,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3472⟩,⟨⟨(R Z780 u12 12),(R Z5093 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u103 Z1911 103),Z5662,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u52 Z2670 52),Z6865,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3729⟩,⟨⟨Z1079,(R Z5207 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5758,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u103 Z2868 103),(R Z7413 u28 28),(R u103 Z2868 103),(R u103 Z2868 103)⟩,(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4223,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),Z5254,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,(R Z5796 u114 114),Z2164,Z2164⟩,⟨(R u57 Z2946 57),Z7554,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4659,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u76 Z2286 76),Z5998,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3321⟩,⟨⟨(R u76 Z597 76),Z5014,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1819,(R Z5415 u90 90),Z1819,Z1819⟩,⟨Z2491,Z6506,Z2491,Z2491⟩,Z3569⟩,⟨⟨Z873,(R Z5146 u84 84),Z873,Z873⟩,⟨Z1960,(R Z5687 u114 114),Z1960,Z1960⟩,⟨Z2738,(R Z6922 u28 28),Z2738,Z2738⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4291 u90 90) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1205,(R Z5271 u114 114),Z1205,Z1205⟩,⟨Z2216,Z5820,Z2216,Z2216⟩,⟨Z3018,Z7663,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),Z4723,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5367 u90 90) u114 114),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2344 u125 125),Z6118,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3372⟩,⟨⟨Z663,(R (R Z5057 u84 84) u90 90),Z663,Z663⟩,⟨Z1836,Z5471,Z1836,Z1836⟩,⟨(R u121 Z2547 121),Z6634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨Z940,(R Z5171 u84 84),Z940,Z940⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5703,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u126 Z2806 126),(R Z6995 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4507,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨(R u121 Z3057 121),Z7811,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z509,(R Z4921 u90 90),Z509,Z509⟩,⟨Z1724,(R Z5383 u90 90),Z1724,Z1724⟩,⟨Z2402,Z6222,Z2402,Z2402⟩,Z3424⟩,⟨⟨(R u7 Z707 7),(R (R Z5077 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1868 u116 116),Z5499,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2657,Z6737,Z2657,Z2657⟩,Z3692⟩,⟨⟨(R u52 Z986 52),(R Z5193 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u103 Z2057 103),Z5736,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2849 u39 39),(R Z7217 u28 28),(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4591,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨Z2270,Z5866,Z2270,Z2270⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z579 76),(R Z4944 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1765,(R Z5399 u90 90),Z1765,Z1765⟩,⟨(R u103 Z2444 103),Z6402,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3498⟩,⟨⟨(R u96 Z800 96),(R Z5098 u84 84),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1925,Z5667,Z1925,Z1925⟩,⟨(R u52 Z2674 52),Z6886,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3738⟩,⟨⟨Z1088,Z5213,Z1088,Z1088⟩,⟨(R u121 Z2112 121),Z5766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u52 Z2885 52),Z7479,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28628 ok28628)
