import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s27453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870490875019288) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 8634085131775761973300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918090) (lf 6124985642184786214924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3162371)) (node (node (lf 1663115) (lf 9150611964845915668504) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 8412670162993851039802) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670284) (lf 828755800259641370) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3260721)) (node (node (lf 46732801122323) (lf 1008918477186793548) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308727) (lf 1026943867054456904) (lf 12819308727) (lf 12819308727)) (node (lf 15772442819) (lf 7674701312056231444522) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 1116987273641525292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084410014100092207262) (lf 8855464099248444571744) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 140203907735727) (lf 116558702215179))) (node (node (node (lf 1335435) (lf 7527082313574408159256) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 8486340043499488362550) (lf 1515687) (lf 1515687)) (node (lf 44535388921925) (lf 828750301761896460) (lf 44535388921925) (lf 44535388921925)) (lf 3260681)) (node (node (lf 385035) (lf 837768497206870068) (lf 385035) (lf 385035)) (node (lf 62125695672337) (lf 954868679756546112) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295793812) (lf 8781587012478017601562) (lf 14295793812) (lf 14295793812)) (lf 3350935)) (node (node (lf 117110136348821) (lf 1117012564825276506) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 1144046255204073544) (lf 12953526425) (lf 12953526425)) (node (lf 13208400242012121219110) (lf 104465953439806) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391)) (node (node (lf 53328528744465) (lf 9150566939844758159404) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691323553) (lf 9372063010803357253738) (lf 106115691323553) (lf 106115691323553)) (lf 202317723713616) (lf 1035926877187244043))) (node (node (node (lf 9463472261) (lf 7822284261949826400280) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 9150539923744552026166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 101164465569804) (lf 1695823) (lf 1695823)) (lf 3227925)) (node (node (lf 1140957193) (lf 1008906382558887990) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 8265123235300205346880) (lf 3959857203) (lf 3959857203)) (node (lf 1794250) (lf 7674755349754201849888) (lf 1794250) (lf 1794250)) (lf 3408201)) (node (node (lf 1253525) (lf 1144040759659315302) (lf 1253525) (lf 1253525)) (node (lf 102816351084699) (lf 9150666036628746534988) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 7674728344649111994430) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 123708011454609) (lf 8264979113515059462196) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 114361558278224) (lf 55531042054213) (lf 55531042054213)) (lf 811059) (lf 1144016568389681163))) (node (node (node (lf 40133852274697) (lf 9150503878454858579992) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 8412580091001303466042) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395977) (lf 828752501322055700) (lf 53331750395977) (lf 53331750395977)) (lf 3211559)) (node (node (lf 14026940553) (lf 1008911880117026880) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 1053954470104891464) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818464) (lf 792724798580326438) (lf 193520556818464) (lf 193520556818464)) (lf 3391829)) (node (node (lf 120407060603027) (lf 9371765739143089799212) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 9150621005030519259220) (lf 69823350956091) (lf 69823350956091)) (lf 69826572574827) (lf 3473791)) (node (node (lf 12013887651) (lf 1144013269854912564) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 828759097586614280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 206716307161204) (lf 1026943867054456843)))) (node (node (node (node (lf 548869) (lf 1053928084913078296) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 7010429357724455305228) (lf 129206509478091) (lf 129206509478091)) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 9372062965723380514840) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8412724206189379584058) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 792718201510559770) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3473717)) (node (node (lf 10182981044251920580612) (lf 981901277469032532) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388647) (lf 1053967664244621384) (lf 12282388647) (lf 12282388647)) (node (lf 1603345245797105732) (lf 882806693846089776) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3424613)) (node (node (lf 6375612447) (lf 9150503889449974857772) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 9150666047623862812768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203773485263) (lf 136349911810055))) (node (node (node (lf 1597603) (lf 8412526029114077249560) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 8412580088802280210486) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104516) (lf 828753600296828940) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244301)) (node (node (lf 1187979) (lf 954862087518715956) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1080969471201968192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2040033) (lf 7674593220167616217120) (lf 2040033) (lf 2040033)) (lf 3473729)) (node (node (lf 7822230220957885309074) (lf 1053965468576858208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 8634031101774372962380) (lf 34638576050203) (lf 34638576050203)) (node (lf 130857387704486) (lf 936856486981271620) (lf 130857387704486) (lf 130857387704486)) (lf 3408241)) (node (node (lf 10625756950164884619280) (lf 8855464070661142249516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 765696606900404250) (lf 4765294659) (lf 4765294659)) (lf 16175194321) (lf 1116991672963498036))) (node (node (node (lf 10000375941) (lf 954846689523990552) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 9150593966940080570422) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 1071957875780075532) (lf 7449747535) (lf 7449747535)) (lf 3162395)) (node (node (lf 2214731785) (lf 1144014371380248630) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 9150566950839874437184) (lf 12550840499) (lf 12550840499)) (node (lf 14698496154) (lf 828759099465662500) (lf 14698496154) (lf 14698496154)) (lf 3244363)) (node (node (lf 1253513) (lf 1117024659453182064) (lf 1253513) (lf 1253513)) (node (lf 1532077) (lf 9150566961834990714964) (lf 1532077) (lf 1532077)) (node (lf 1630363545428901930) (lf 8781587032269226901566) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847)) (node (node (lf 8265006124671624741008) (lf 8043645206227906461748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840311491) (lf 1071961172771455038) (lf 125907840311491) (lf 125907840311491)) (lf 1851570) (lf 981890277923356683))) (node (node (node (lf 9740205143287027277830) (lf 8855392002071987912728) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185293) (lf 954865381221662778) (lf 11611185293) (lf 11611185293)) (node (lf 62127843385361) (lf 855785094202769428) (lf 62127843385361) (lf 62127843385361)) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 1116998271174115392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170901) (lf 1026937269984591944) (lf 12148170901) (lf 12148170901)) (node (lf 1859683) (lf 101166210400294) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 6862900449933387776138) (lf 8264979109117012951084) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 8412724223781565628506) (lf 69823350956063) (lf 69823350956063)) (lf 69826572574767) (lf 85772108652568)) (node (node (lf 29140078338083) (lf 8265096207105371308084) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 101164197134344) (lf 44535120453701) (lf 44535120453701)) (lf 3113076) (lf 1144037459110920203)))) (node (node (node (node (lf 548883) (lf 774702703623634968) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 8855491096656953032756) (lf 15503581351) (lf 15503581351)) (node (lf 129206509461699) (lf 7674512144379207122956) (lf 129206509461699) (lf 129206509461699)) (lf 3449251)) (node (node (lf 112710479126669) (lf 1008900885000749100) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 882806692369694746) (lf 5704933395) (lf 5704933395)) (lf 3424567)) (node (node (lf 117108257235091) (lf 1053958871507091540) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297269) (lf 1053968763756265544) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789637) (lf 101166881685552) (lf 15369789637) (lf 15369789637)) (lf 3359079)) (node (node (lf 10805829787) (lf 8486457131592242069548) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 9371999957110039068772) (lf 175926223028272) (lf 175926223028272)) (lf 9372026984762366017742) (lf 94562832187399))) (node (node (node (lf 1409359877) (lf 9371756720948718764056) (lf 1409359877) (lf 1409359877)) (node (lf 1450121) (lf 954863182198407222) (lf 1450121) (lf 1450121)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 3162383)) (node (node (lf 1302667) (lf 1053941279321047092) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 9150503900445091135552) (lf 11879686289) (lf 11879686289)) (node (lf 16711852185) (lf 101165807747104) (lf 16711852185) (lf 16711852185)) (lf 3195205)) (node (node (lf 1499289) (lf 1035953269090599012) (lf 1499289) (lf 1499289)) (node (lf 1414162721943142426) (lf 9150566957436944203852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16712081639) (lf 114361557975110) (lf 16712081639) (lf 16712081639)) (lf 3539313)) (node (node (lf 123705863954585) (lf 9150638997438796218412) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 101166210785318) (lf 15235326147) (lf 15235326147)) (lf 132507124760752) (lf 1144014369366392843))) (node (node (node (lf 13221666949) (lf 1035911484024619032) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 9150620988537844842550) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 855760901323079692) (lf 6375989319) (lf 6375989319)) (lf 3293467)) (node (node (lf 5436088337) (lf 981886983817871418) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 9150620994035402981440) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701855) (lf 936849888569327652) (lf 69825498701855) (lf 69825498701855)) (lf 3490125)) (node (node (lf 10805780617) (lf 8043591158634331406380) (lf 10805780617) (lf 10805780617)) (node (lf 1581213) (lf 8855446078252865290324) (lf 1581213) (lf 1581213)) (lf 131407411765419) (lf 3441021)) (node (node (lf 2885984291) (lf 954862082686779444) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 828747002958528520) (lf 125907840311429) (lf 125907840311429)) (lf 958517) (lf 1144019866924613643))) (node (node (node (lf 1138699) (lf 8412697165899917639704) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1053944574500208698) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 936849887495585812) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3309867)) (node (node (lf 5570207763) (lf 119857237147720) (lf 5570207763) (lf 5570207763)) (node (lf 828761849185206420) (lf 1117009263874179144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 7181459523) (lf 1071957877524906022) (lf 7181459523) (lf 7181459523)) (lf 3162463)) (node (node (lf 88521223397525) (lf 8043645201829859950636) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 9150612001129799385178) (lf 106115691372719) (lf 106115691372719)) (lf 110620845065368920025317422) (lf 100066027552775)) (node (node (lf 55528894341157) (lf 9150539922645040398388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477224663142154308) (lf 1071957875511640072) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1720444884563640382) (lf 1117024658312331376)))) (node (node (node (node (lf 1204357) (lf 8855211858086892765208) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 9372062981116543303732) (lf 1368229) (lf 1368229)) (node (lf 8634058124478226456714) (lf 828747003226963980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3383707)) (node (node (lf 7527046280383705464964) (lf 1080958479038808108) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9150639005135377612858) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 1071957876719599642) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3473723)) (node (node (lf 99516071190661) (lf 1008926173768187994) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622839) (lf 1080992560946430024) (lf 16711622839) (lf 16711622839)) (node (lf 125909249589412) (lf 882809992917844030) (lf 125909249589412) (lf 125909249589412)) (lf 3359083)) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 12953575609) (lf 9150639029324633423974) (lf 12953575609) (lf 12953575609)) (lf 9372026984762097385646) (lf 1116987273641295879))) (node (node (node (lf 2483134469) (lf 7822257240352062128152) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 1144014369366540342) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968260804) (lf 7674638245168773726220) (lf 114362968260804) (lf 114362968260804)) (lf 3293455)) (node (node (lf 1695903) (lf 837769596718497846) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 8486457142587358347328) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1071957877122252832) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 1253401) (lf 1144039660147687524) (lf 1253401) (lf 1253401)) (node (lf 12550758555) (lf 9150611993433217990732) (lf 12550758555) (lf 12550758555)) (node (lf 1974501) (lf 114361558089808) (lf 1974501) (lf 1974501)) (lf 3375481)) (node (node (lf 123705863938193) (lf 8043600170231632674868) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734143692867) (lf 936842188833816618) (lf 46734143692867) (lf 46734143692867)) (lf 974947) (lf 1080966172666970123))) (node (node (node (lf 319495) (lf 7822338305145354944536) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 9372062982216054931510) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 828747003763834900) (lf 16040730831) (lf 16040730831)) (lf 3277089)) (node (node (lf 11879456909) (lf 1144016570403504186) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 9372062987713613070400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12913288357382577569822) (lf 6494019617145101828134) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260753)) (node (node (lf 10404224882845061103626) (lf 9150395803058917769260) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864793395117523100) (lf 8855464092651374805076) (lf 864793395117523100) (lf 864793395117523100)) (lf 130857655943338) (lf 3359103)) (node (node (lf 15235063971) (lf 1035926877187407924) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 7674566185375712411656) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523800679) (lf 1117004867103031372))) (node (node (node (lf 614411) (lf 9371927857734559154200) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 7822338323837052616762) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 828750302701420570) (lf 132506252353741) (lf 132506252353741)) (lf 3522861)) (node (node (lf 1269907) (lf 128653330301000) (lf 1269907) (lf 1269907)) (node (lf 11437512784544503578662) (lf 1053962166686400584) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 101166478835754) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 88521223348365) (lf 981879282807144492) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117023) (lf 9150639022727563657306) (lf 140200686117023) (lf 140200686117023)) (lf 132507192090831) (lf 102265051504698)) (node (node (lf 15369281699) (lf 8855419039062914973748) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 8781505937789120135176) (lf 58829979623499) (lf 58829979623499)) (lf 17114710206) (lf 837755302798901272))))) (node (node (node (node (node (lf 90117) (lf 1008892088639291416) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9150593965840568942644) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 6272559594774731063308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3187075)) (node (node (lf 1155085) (lf 9371981900930087698456) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 9150539925943575281722) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 7674611231267590848538) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375413)) (node (node (lf 46732801155093) (lf 1026932875696308300) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 1080987063388209224) (lf 12416639143) (lf 12416639143)) (node (lf 15772442787) (lf 8781505956480817807402) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 1302559) (lf 1144008871808401452) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548590) (lf 9371972933313251541088) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 140203773485287) (lf 116558702665812))) (node (node (node (lf 1597579) (lf 7822230218754297856024) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 9150422830154240180278) (lf 1368201) (lf 1368201)) (node (lf 44535388921869) (lf 7010483400919983849484) (lf 44535388921869) (lf 44535388921869)) (lf 3326217)) (node (node (lf 385031) (lf 864790094971142196) (lf 385031) (lf 385031)) (node (lf 62126769446929) (lf 981890277923422272) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843413) (lf 1071941381092261914) (lf 1843413) (lf 1843413)) (lf 3375425)) (node (node (lf 117110136283269) (lf 1144034162589548634) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 1144050653250650184) (lf 16711688377) (lf 16711688377)) (node (lf 16040911075) (lf 1071961177267748926) (lf 16040911075) (lf 16040911075)) (lf 3309935)) (node (node (lf 53330676293657) (lf 9371927868729675431980) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953460897) (lf 9372063014101892137072) (lf 12953460897) (lf 12953460897)) (lf 202317723713584) (lf 1053941278180196404))) (node (node (node (lf 10000343173) (lf 8043645190834743672856) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715875) (lf 9371900852629469298742) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465227) (lf 909828289194442764) (lf 5436465227) (lf 5436465227)) (lf 3277077)) (node (node (lf 2214731789) (lf 1026920781068402742) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 8412697187890150195264) (lf 3557187619) (lf 3557187619)) (node (lf 1794202) (lf 828753601907441700) (lf 1794202) (lf 1794202)) (lf 3424585)) (node (node (lf 10805780617) (lf 1080992563899269226) (lf 10805780617) (lf 10805780617)) (node (lf 855786745484361882) (lf 9372062994310682837068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61030076604459) (lf 8781532989073698357310) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 7084274890716363292816) (lf 9150422829054728552500) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55531042086981) (lf 130854232694894) (lf 55531042086981) (lf 55531042086981)) (lf 679987) (lf 105557948628999))) (node (node (node (lf 9739988966106397196292) (lf 8043735262827291246616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 8486367067296275890234) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 828753600833699860) (lf 62127843418185) (lf 62127843418185)) (lf 3227943)) (node (node (lf 11879587985) (lf 1026926278626541632) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461588500) (lf 1080976068271767624) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556703776) (lf 8781442903887011250214) (lf 193520556703776) (lf 193520556703776)) (lf 3424597)) (node (node (lf 120409073885339) (lf 837764093523214380) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 9150639019429028773972) (lf 35738356211759) (lf 35738356211759)) (lf 69826572574823) (lf 3539327)) (node (node (lf 15235113123) (lf 8633995059783214399540) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 7010555456314998652936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 206716307161204) (lf 1053965465221333003)))) (node (node (node (node (lf 286731) (lf 1080949682677350424) (lf 286731) (lf 286731)) (node (lf 10847144912193109417990) (lf 8634112153373526245428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 7231790286609372577804) (lf 120410282221763) (lf 120410282221763)) (lf 3260675)) (node (node (lf 9887797121270329483274) (lf 94568469561388) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11745452199) (lf 8486511182484352008250) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 792718203121172506) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3522869)) (node (node (lf 10182981059645083369476) (lf 1008922875233304660) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292327) (lf 1080989262411497544) (lf 12819292327) (lf 12819292327)) (node (lf 1603345245797105700) (lf 101166881488944) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457381)) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 4228112411) (lf 4228112411)) (node (lf 9371806279240076607646) (lf 9150621013826612281444) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 140203773485231) (lf 136349911810059))) (node (node (node (lf 873787397950750852) (lf 8486313005409049673752) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1515685) (lf 8486367065097252634678) (lf 1515685) (lf 1515685)) (node (lf 1495239061920104460) (lf 747674510265991180) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260685)) (node (node (lf 1302673) (lf 981883685282988084) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1116998268757803072) (lf 11879702701) (lf 11879702701)) (node (lf 1843353) (lf 828759099197227040) (lf 1843353) (lf 1843353)) (lf 3506497)) (node (node (lf 7822230218758660702340) (lf 1080987066341130336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371814629418) (lf 8855392030659290234956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175128805) (lf 107764488323140) (lf 16175128805) (lf 16175128805)) (lf 3441009)) (node (node (lf 10625756967207516225552) (lf 9150611975841031946284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 84670247845914) (lf 5033730115) (lf 5033730115)) (lf 16175194289) (lf 837769590141796363))) (node (node (node (lf 11074117765) (lf 981868287690866712) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8855464076158700388406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 7231979437793722482700) (lf 5302214727) (lf 5302214727)) (lf 3195163)) (node (node (lf 3288473609) (lf 864793393506025530) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 9150593972437638709312) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034767) (lf 855785095276511268) (lf 53332690034767) (lf 53332690034767)) (lf 3342667)) (node (node (lf 1515673) (lf 1144046257217454192) (lf 1515673) (lf 1515673)) (node (lf 1532061) (lf 9371927890719907987540) (lf 1532061) (lf 1532061)) (lf 1630361895557480490) (lf 3375485)) (node (node (lf 8265006124671490523280) (lf 8633941016587685855284) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403)) (lf 991349) (lf 1008911876090232843))) (node (node (node (lf 9731907717) (lf 9150539907251877609496) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 981886979388538938) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 882806691967041556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195179)) (node (node (lf 1204243) (lf 1144019868938387520) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1035944469373550664) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 9150593986731289870426) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324327) (lf 94568469331979)) (node (node (lf 55528357404707) (lf 8412670159695316156468) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 909828288926007304) (lf 40136939708425) (lf 40136939708425)) (lf 2089087) (lf 1117018061242564708)))) (node (node (node (node (lf 548899) (lf 7822194189957278826520) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 9150639001836842729524) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 666609716973174796) (lf 129207314768067) (lf 129207314768067)) (lf 3482023)) (node (node (lf 112711552966797) (lf 1026915283510263852) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 9371972912422530613306) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 101165405093914) (lf 1744981) (lf 1744981)) (lf 3522871)) (node (node (lf 117108525670547) (lf 1080980469271363668) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1080990361923141704) (lf 12953526455) (lf 12953526455)) (node (lf 15369789605) (lf 1071957878195994672) (lf 15369789605) (lf 15369789605)) (lf 3408231)) (node (node (lf 1319071) (lf 8855392013067104190508) (lf 1319071) (lf 1319071)) (node (lf 175926223028256) (lf 9150666049822886068324) (lf 175926223028256) (lf 175926223028256)) (lf 9372026984762366017710) (lf 918828887084204043))) (node (node (node (lf 2483101701) (lf 819738699897421848) (lf 2483101701) (lf 2483101701)) (node (lf 1515657) (lf 1026920777310076982) (lf 1515657) (lf 1515657)) (node (lf 114912724082829) (lf 765688908775505932) (lf 114912724082829) (lf 114912724082829)) (lf 3211535)) (node (node (lf 1433739) (lf 1080962877085319220) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 8043735284817523802176) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950489) (lf 909828290536620064) (lf 16711950489) (lf 16711950489)) (lf 3342661)) (node (node (lf 1499283) (lf 1053967667600113764) (lf 1499283) (lf 1499283)) (node (lf 12819325107) (lf 9150593979034708475980) (lf 12819325107) (lf 12819325107)) (node (lf 1974503) (lf 12348801094) (lf 1974503) (lf 1974503)) (lf 3359091)) (node (node (lf 123708011454623) (lf 9371999926323713490988) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 792727000757698602) (lf 15235375299) (lf 15235375299)) (lf 974965) (lf 864793387331960843))) (node (node (node (lf 13221798021) (lf 1080947480969412632) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9371981917422762115126) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 76972122750988) (lf 7449731143) (lf 7449731143)) (lf 3178785)) (node (node (lf 5436219409) (lf 1008908581582143546) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 9371981922920320254016) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 1071957877390688292) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833)) (node (node (lf 12416393353) (lf 8486313016404165951532) (lf 12416393353) (lf 12416393353)) (node (lf 1482925) (lf 9150593983432754987092) (lf 1482925) (lf 1482925)) (lf 129207851638955) (lf 3473789)) (node (node (lf 2886000675) (lf 981883680853655604) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 828750301493461000) (lf 125908377182341) (lf 125908377182341)) (lf 8523817079) (lf 112155286896651))) (node (node (node (lf 106507) (lf 8486484142194890063896) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1080966172667084858) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 101165002637332) (lf 123709085573325) (lf 123709085573325)) (lf 3391789)) (node (node (lf 1220755) (lf 123155772080200) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 1144030862041055304) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 7231979452087373643814) (lf 15504023779) (lf 15504023779)) (lf 3211615)) (node (node (lf 10805813403) (lf 9150449846254446313516) (lf 10805813403) (lf 10805813403)) (node (lf 106115691372703) (lf 9371972930014716657754) (lf 106115691372703) (lf 106115691372703)) (lf 110621361578709332567638062) (lf 100066028249142)) (node (node (lf 55528894275589) (lf 8412697181293080428596) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477224663142137864) (lf 7231979435594699227144) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1720444884563509310) (lf 1144046255204073483)))) (node (node (node (node (lf 1335429) (lf 9150359763266782461976) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 837769591081353270) (lf 12416589991) (lf 12416589991)) (node (lf 8634058123378647646346) (lf 7453178237092054122508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178761)) (node (node (lf 7527046286980976582794) (lf 1116987276057837612) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 9150666026733141884986) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 7453340374375221149722) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3506491)) (node (node (lf 117108257235077) (lf 1026940572277702746) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614297241) (lf 1117021358502264904) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892455) (lf 104465953243198) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 1564831) (lf 8412697176895033917484) (lf 1564831) (lf 1564831)) (node (lf 12953575601) (lf 9150666050922397696102) (lf 12953575601) (lf 12953575601)) (lf 9372022478413690945710) (lf 1116987274916986924))) (node (node (node (lf 4630618117) (lf 8412553050711841521688) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260748) (lf 792710506539778060) (lf 114362968260748) (lf 114362968260748)) (lf 3326223)) (node (node (lf 1695919) (lf 864791194482769974) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 8855392024062220468288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275530) (lf 882793492593016864) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 18143619751945) (lf 1053968767111741542) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 9371972922318135263308) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040037) (lf 1071971072872398928) (lf 2040037) (lf 2040037)) (lf 3408249)) (node (node (lf 123708011454621) (lf 9150404814656219037748) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412128323) (lf 1071950177655177258) (lf 46734412128323) (lf 46734412128323)) (lf 974931) (lf 1116994970222804999))) (node (node (node (lf 581639) (lf 8265060162915189489688) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 864793387868880954) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 828750302298767380) (lf 16040714443) (lf 16040714443)) (lf 3326241)) (node (node (lf 14026940557) (lf 105563585839168) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 954875276826345544) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 828755801064947750) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 10404368998033136959498) (lf 9371756731943835041836) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (lf 129207784521898) (lf 3383707)) (node (node (lf 11476983971) (lf 1053941275965325364) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 828752500516749320) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800631) (lf 1117009265149542484))) (node (node (node (lf 1155211) (lf 8486511163792654336024) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 8412634134196832010298) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 6494001596149522546714) (lf 123709085556881) (lf 123709085556881)) (lf 3178801)) (node (node (lf 1466515) (lf 131951865233480) (lf 1466515) (lf 1466515)) (node (lf 1396180759832092722) (lf 1080983764853276744) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15772475619) (lf 936849888971980842) (lf 15772475619) (lf 15772475619)) (lf 3342687)) (node (node (lf 10805813397) (lf 1008900880974020652) (lf 10805813397) (lf 10805813397)) (node (lf 140200551866551) (lf 9150666044325327929434) (lf 140200551866551) (lf 140200551866551)) (lf 132507192090799) (lf 105563585773575)) (node (node (lf 12148056197) (lf 9150566944242804670516) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 5682263784414951669772) (lf 58829979639883) (lf 58829979639883)) (lf 2089150) (lf 864776900563173400))))) (node (node (node (node (node (lf 155653) (lf 1026906487148806168) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 8634103146174271488052) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 6493920523659648335884) (lf 113813212455107) (lf 113813212455107)) (lf 3195139)) (node (node (lf 9887652990688889487364) (lf 9150638986443679940632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 9371900854828492554298) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 765696605356900378) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3391797)) (node (node (lf 46732801122309) (lf 1053954473460580428) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841255) (lf 1117015860944044104) (lf 105015642841255) (lf 105015642841255)) (node (lf 8634112179769926238370) (lf 8781587021274110623786) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375461)) (node (node (lf 2214846491) (lf 7822338316140471222316) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548574) (lf 9371981940512506298464) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 131407411994831) (lf 126454307012619))) (node (node (node (lf 1335443) (lf 8043591147639215128600) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 864791188845625398) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 7674566187574735667212) (lf 42336231399437) (lf 42336231399437)) (lf 3178765)) (node (node (lf 647215) (lf 98966516072500) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1008911876090298432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040021) (lf 828752502127362080) (lf 2040021) (lf 2040021)) (lf 3408193)) (node (node (lf 6641530511650192507012) (lf 1026943870812586080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9150449853405433594008) (lf 8412670172889455689804) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007335) (lf 107764488126532) (lf 15504007335) (lf 15504007335)) (lf 3342703)) (node (node (lf 53330676293649) (lf 8412724198492798189612) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194036617376) (lf 101164197519368) (lf 869299194036617376) (lf 869299194036617376)) (lf 1657386792661942320) (lf 1116991671687872519))) (node (node (node (lf 11074084997) (lf 9150449835259330035736) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 9150566945342316298294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 936849886958714892) (lf 5436465223) (lf 5436465223)) (lf 3424537)) (node (node (lf 3288473613) (lf 1080963976596946998) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8486484164185122619456) (lf 3959873587) (lf 3959873587)) (node (lf 14698496154) (lf 828755800930730020) (lf 14698496154) (lf 14698496154)) (lf 3162443)) (node (node (lf 12416458905) (lf 1117021360918298730) (lf 12416458905) (lf 12416458905)) (node (lf 1581243) (lf 8486484175180238897236) (lf 1581243) (lf 1581243)) (node (lf 1630363545429098570) (lf 936853181466984510) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321)) (node (node (lf 8264866511433774596240) (lf 864790089333997620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926090784102505085681668) (lf 909831586185822270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13651122103079349665842) (lf 918839882200645643))) (node (node (node (lf 79791760533807327459983364) (lf 8412670144302153367576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234445) (lf 9150449853951027707962) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192781) (lf 6494019607249497178132) (lf 62128917192781) (lf 62128917192781)) (lf 3309863)) (node (node (lf 14027071633) (lf 1035933477881299008) (lf 14027071633) (lf 14027071633)) (node (lf 12416622771) (lf 1117004865827602504) (lf 12416622771) (lf 12416622771)) (node (lf 15101206689) (lf 855785095410728998) (lf 15101206689) (lf 15101206689)) (lf 3473749)) (node (node (lf 120409073901723) (lf 7822257251347178405932) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 9150666041026793046100) (lf 35738356211743) (lf 35738356211743)) (lf 62129856897103) (lf 85772107710471)) (node (node (lf 8338730055520019054755) (lf 9150503893848021368884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 855785093397463048) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 25233924212) (lf 1080987063388209163)))) (node (node (node (node (lf 548875) (lf 1116978479696379928) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 666609715362562060) (lf 129206375243971) (lf 129206375243971)) (lf 3318163)) (node (node (lf 112709673787525) (lf 954857689472204844) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 8781442897289941483546) (lf 6107603027) (lf 6107603027)) (lf 3359031)) (node (node (lf 10182981059645284720644) (lf 1026937273742819412) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 855785096552530086) (lf 1117018059967332424) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 13134604253569890156580) (lf 909828291610361904) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506533)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 8855491123045232099428) (lf 1581121) (lf 1581121)) (lf 140203773452495) (lf 136349911965816))) (node (node (node (lf 1089541) (lf 8855247886883911794712) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 9150449851752004452406) (lf 1351817) (lf 1351817)) (node (lf 1495237412451287052) (lf 828755799320117260) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293453)) (node (node (lf 1433745) (lf 1026919681556774964) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 1144019866924679232) (lf 12953460911) (lf 12953460911)) (node (lf 2039961) (lf 855785095008075808) (lf 2039961) (lf 2039961)) (lf 3522881)) (node (node (lf 7822230220957885309060) (lf 1117015863360159840) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414164371814629402) (lf 9150539935839179931724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711999717) (lf 1071964475802632260) (lf 16711999717) (lf 16711999717)) (lf 3457393)) (node (node (lf 123705863954589) (lf 8634112148975479734316) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 855771897982861344) (lf 5033746499) (lf 5033746499)) (lf 132507191877809) (lf 864791188308672523))) (node (node (node (lf 13221601413) (lf 1008889885857742872) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 9150611981338590085174) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 7453340366678639755276) (lf 6375989323) (lf 6375989323)) (lf 3244315)) (node (node (lf 5435957257) (lf 102265050955834) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 9150611986836148224064) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 882806693040783396) (lf 69825498701915) (lf 69825498701915)) (lf 3391821)) (node (node (lf 88520954912905) (lf 1144050655263965304) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581237) (lf 8412724220483030745172) (lf 1581237) (lf 1581237)) (lf 131407411962059) (lf 3391869)) (node (node (lf 1335331) (lf 9150449850652492824628) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 828739306377019400) (lf 125908377247941) (lf 125908377247941)) (lf 958565) (lf 1080969471201902603))) (node (node (node (lf 10268778629) (lf 9371900836136794882072) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 1008908577555415098) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 101165002440724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244331)) (node (node (lf 1812111379) (lf 112160655638600) (lf 1812111379) (lf 1812111379)) (node (lf 12416622741) (lf 1053958868151468104) (lf 12416622741) (lf 12416622741)) (node (lf 7181475939) (lf 936849888703545382) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 8043618172539944263818) (lf 9371783753541599313964) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251522628260181950494) (lf 8486529214475047567450) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61030076833839) (lf 98966515908619)) (node (node (lf 55528894275619) (lf 8634031088580233429044) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 936849886690279432) (lf 44535120453641) (lf 44535120453641)) (lf 69826438225983) (lf 1117019160754192486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264916047727113371672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 9371999930721760002100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 8781316788803793485836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3514795)) (node (node (lf 6346382602072256233604) (lf 1035922482765021228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 9150620990736868098106) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 909828290133966874) (lf 46734814781461) (lf 46734814781461)) (lf 3359035)) (node (node (lf 117110136283283) (lf 1117009266290393172) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 1117019159478976584) (lf 106115288719513) (lf 106115288719513)) (node (lf 125909316706469) (lf 855780690921766960) (lf 125909316706469) (lf 125909316706469)) (lf 3424615)) (node (node (lf 12819112095) (lf 9150539918246993887276) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 9372026978707803340900) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8855513644349823500462) (lf 981879282806915083))) (node (node (node (lf 4630585349) (lf 9150404799263056248856) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 1080963973643829302) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 8781415867995595816972) (lf 112713566560397) (lf 112713566560397)) (lf 3244303)) (node (node (lf 1695883) (lf 1116991674104348724) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8265096213702441074752) (lf 12953460881) (lf 12953460881)) (node (lf 136354475966616) (lf 936849888300892192) (lf 136354475966616) (lf 136354475966616)) (lf 3162439)) (node (node (lf 1499295) (lf 1080989265364385892) (lf 1499295) (lf 1499295)) (node (lf 12819325099) (lf 8486529206778466173004) (lf 12819325099) (lf 12819325099)) (node (lf 2040039) (lf 130854232637510) (lf 2040039) (lf 2040039)) (lf 3506547)) (node (node (lf 123705863938201) (lf 9150666019036560490540) (lf 123705863938201) (lf 123705863938201)) (node (lf 124258371535043) (lf 855777395541000234) (lf 124258371535043) (lf 124258371535043)) (lf 958563) (lf 102263910105146))) (node (node (node (lf 7231862348606289805445) (lf 1116976278525247512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 9150639002936354357302) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 936825694615896076) (lf 7449862223) (lf 7449862223)) (lf 3211553)) (node (node (lf 9731940489) (lf 1080966175620202554) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 9150639008433912496192) (lf 12550824099) (lf 12550824099)) (node (lf 105785658228184424664121374) (lf 7231979450987862016036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211601)) (node (node (lf 1269787) (lf 8633886968994110799916) (lf 1269787) (lf 1269787)) (node (lf 1482909) (lf 8486529211176512684116) (lf 1482909) (lf 1482909)) (lf 130857656139978) (lf 3506557)) (node (node (lf 11476967587) (lf 1008905279020531764) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 7231844327605877866504) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8121147495) (lf 136348770959432))) (node (node (node (lf 221195) (lf 8855419023669752184856) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1116994970222919738) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 1071957876316946452) (lf 132505178595533) (lf 132505178595533)) (lf 3440941)) (node (node (lf 10403094675) (lf 125354795368520) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1026940568519524424) (lf 34638307680295) (lf 34638307680295)) (node (lf 15772459235) (lf 828759099868315690) (lf 15772459235) (lf 15772459235)) (lf 3244383)) (node (node (lf 10537361557) (lf 918828887084433452) (lf 10537361557) (lf 10537361557)) (node (lf 140200686117047) (lf 9150621008329054142554) (lf 140200686117047) (lf 140200686117047)) (lf 132507192090855) (lf 102265050841095)) (node (node (lf 10773348923200854310916) (lf 8486484157588052852788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 855758700689211400) (lf 1663051) (lf 1663051)) (lf 1720444884026638398) (lf 1144050654123114616)))) (node (node (node (node (lf 1597573) (lf 9371720692151699734552) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 7822257256844736544822) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 693631314737446924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211529)) (node (node (lf 7527046286980775231620) (lf 1144008873822109740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 9372062984415078187066) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287650685190164) (lf 936833390257684506) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3522875)) (node (node (lf 117110136316053) (lf 1035947771532460122) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1144042956669141064) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 909831590682116158) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 1318945) (lf 8486484153190006341676) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 9372063008604333998182) (lf 12953575585) (lf 12953575585)) (lf 1974385) (lf 1144008871808172043))) (node (node (node (lf 2483200005) (lf 9150422813661565763608) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 8412634131997808754742) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 855785093665898508) (lf 112713499443340) (lf 112713499443340)) (lf 3178773)) (node (node (lf 927837191354318986) (lf 100066027700278) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466419) (lf 9150539929242110165056) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 7674728328156437577760) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293511)) (node (node (lf 153933775577108) (lf 1080990364876013670) (lf 153933775577108) (lf 153933775577108)) (node (lf 105015911276699) (lf 9150621000632472748108) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040049) (lf 130854232637534) (lf 2040049) (lf 2040049)) (lf 3424633)) (node (node (lf 106113677861009) (lf 837768491569725492) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 101166881873968) (lf 46734412161093) (lf 46734412161093)) (lf 974899) (lf 1116994970222805003))) (node (node (node (lf 1122313) (lf 8412634115505134338072) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 7822284280641524072506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 6272631656766815633428) (lf 1712209) (lf 1712209)) (lf 3227941)) (node (node (lf 10805715081) (lf 954868684588482624) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703204) (lf 1026932871938015304) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332689952801) (lf 828759099599880230) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 6863008545114027376684) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 9371972926716181774420) (lf 35738356244535) (lf 35738356244535)) (lf 1957999) (lf 3408255)) (node (node (lf 12013854883) (lf 1080962874132201524) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 828753600028393480) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986798647) (lf 1080983764853276683))) (node (node (node (lf 1269899) (lf 8855446045267516456984) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 9150503897146556252218) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 828753601236353050) (lf 132505178579089) (lf 132505178579089)) (lf 3211569)) (node (node (lf 12013756563) (lf 136349911810120) (lf 12013756563) (lf 12013756563)) (node (lf 12416639155) (lf 1117012562409111624) (lf 12416639155) (lf 12416639155)) (node (lf 15504007363) (lf 1071957877793341482) (lf 15504007363) (lf 15504007363)) (lf 3408225)) (node (node (lf 10805813389) (lf 1026915279751938092) (lf 10805813389) (lf 10805813389)) (node (lf 140200551833775) (lf 9372063002007264231514) (lf 140200551833775) (lf 140200551833775)) (lf 140203907735783) (lf 105563585773579)) (node (node (lf 15369412773) (lf 9371927873127721943092) (lf 15369412773) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114710206) (lf 85772108103704))))) (node (node (node (node (node (lf 286725) (lf 1035913686403563544) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 8855464075059188760628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 828743704692031500) (lf 120410416455883) (lf 120410416455883)) (lf 3227907)) (node (node (lf 9887797105876965343236) (lf 9150666008041444212760) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 9150566947541339553850) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 8781415875692177211418) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3424565)) (node (node (lf 10182836929063844724740) (lf 1117004868243882060) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819292339) (lf 1035953265466703944) (lf 12819292339) (lf 12819292339)) (node (lf 1876069) (lf 855785096081817648) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 4228128799) (lf 8412634126500250615852) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 9150639026026098540640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407411994799) (lf 131951865233419))) (node (node (node (lf 1597587) (lf 8264952076524132401176) (lf 1597587) (lf 1597587)) (node (lf 1450149) (lf 7822284278442500816950) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 828752500785184780) (lf 44535388872717) (lf 44535388872717)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 918833290499686452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1026926274868215872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745049) (lf 828753601639006240) (lf 1745049) (lf 1745049)) (lf 3440961)) (node (node (lf 7822122132367603810436) (lf 1035951070067343456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 8486457149184428113996) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 909834889216999492) (lf 16040911015) (lf 16040911015)) (lf 3375473)) (node (node (lf 10625612834976808763408) (lf 9150593961442522431532) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 666609718516678668) (lf 1597507) (lf 1597507)) (lf 202317723467824) (lf 1116991671687872523))) (node (node (node (lf 13221568645) (lf 918817891968155672) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 8412724203990356328502) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 101164465766412) (lf 6376005711) (lf 6376005711)) (lf 3490073)) (node (node (lf 5435957261) (lf 1116992773615976502) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 8855419045659984740416) (lf 12282405043) (lf 12282405043)) (node (lf 14698496154) (lf 7674611236765148987428) (lf 14698496154) (lf 14698496154)) (lf 3195211)) (node (node (lf 1319065) (lf 1144042958682570858) (lf 1319065) (lf 1319065)) (node (lf 1532085) (lf 8855419056655101018196) (lf 1532085) (lf 1532085)) (node (lf 1630363545429098538) (lf 1071961172301365310) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075)) (node (node (lf 8265006124671624773784) (lf 7822284277342989189172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289283) (lf 936853183950094398) (lf 117111747289283) (lf 117111747289283)) (lf 1859763) (lf 954868679756480519))) (node (node (node (lf 9740205138888510980100) (lf 8486457120597125791768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686285) (lf 918836583665827898) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192777) (lf 828759098391920660) (lf 62128917192777) (lf 62128917192777)) (lf 3326247)) (node (node (lf 14027202705) (lf 1080969474155085888) (lf 14027202705) (lf 14027202705)) (node (lf 12148170917) (lf 1008922871206674504) (lf 12148170917) (lf 12148170917)) (node (lf 15101198496) (lf 882806693175001126) (lf 15101198496) (lf 15101198496)) (lf 3490133)) (node (node (lf 120409073868947) (lf 8043618180232095678508) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 9372062998708729348180) (lf 69823350956087) (lf 69823350956087)) (lf 62129856897071) (lf 85772107710475)) (node (node (lf 1351717) (lf 8043735278220454035508) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 882806691161735176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2039993) (lf 1117015862219309152)))) (node (node (node (node (lf 286739) (lf 1144000077460652056) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 9150620987438333214772) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 7453151215494289850380) (lf 129207314784459) (lf 129207314784459)) (lf 3416479)) (node (node (lf 95118293082253) (lf 981879287236476972) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 8855464078357723643962) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 855785094605422618) (lf 5704933443) (lf 5704933443)) (lf 3408183)) (node (node (lf 99516071190675) (lf 1035944472997576788) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1144039658134208584) (lf 12416639157) (lf 12416639157)) (node (lf 1603345245796859940) (lf 936849889374634032) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3539301)) (node (node (lf 6375858207) (lf 8412670155297269645356) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 9150639028225121796196) (lf 35738356162593) (lf 35738356162593)) (lf 140203773452463) (lf 139648446849150))) (node (node (node (lf 872488965) (lf 9150395792063801491480) (lf 872488965) (lf 872488965)) (node (lf 1515697) (lf 9371810780636921724982) (lf 1515697) (lf 1515697)) (node (lf 1495239061920055308) (lf 7010528436916257636364) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3326221)) (node (node (lf 1695889) (lf 1035926880811532340) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 7822338327135587500096) (lf 16174686383) (lf 16174686383)) (node (lf 16711950549) (lf 882806692772347936) (lf 16711950549) (lf 16711950549)) (lf 3547567)) (node (node (lf 1253523) (lf 1144037461124431968) (lf 1253523) (lf 1253523)) (node (lf 1414164371814563866) (lf 9371900864724097204300) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892581) (lf 111063023042630) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 106113677910169) (lf 9150620983040286703660) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624713411) (lf 936836691275677728) (lf 13624713411) (lf 13624713411)) (lf 16174948529) (lf 1116992771199516679))) (node (node (node (lf 11074183301) (lf 1026904284635660312) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9371972910223507357750) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7674701295563557027852) (lf 7449731147) (lf 7449731147)) (lf 3277083)) (node (node (lf 3288604689) (lf 954865386053599290) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 9371972915721065496640) (lf 12550856883) (lf 12550856883)) (node (lf 69825498701903) (lf 101166076182564) (lf 69825498701903) (lf 69825498701903)) (lf 3457357)) (node (node (lf 10268876937) (lf 810742495758942252) (lf 10268876937) (lf 10268876937)) (node (lf 1581229) (lf 8486511196778003169364) (lf 1581229) (lf 1581229)) (lf 131407411962027) (lf 3416479)) (node (node (lf 2617548835) (lf 918833285130944564) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 828743704423596040) (lf 117111747289221) (lf 117111747289221)) (lf 958549) (lf 1116998270033264704))) (node (node (node (lf 83572548509828) (lf 8265123213309972791320) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288719403) (lf 1026922976333332538) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 909828289731313684) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260715)) (node (node (lf 3422724115) (lf 116558702215240) (lf 3422724115) (lf 3422724115)) (node (lf 12148056213) (lf 1080980466318344264) (lf 12148056213) (lf 12148056213)) (node (lf 7181492323) (lf 101166210596902) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 8043618172539877081226) (lf 864785691287486508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 8855464095949909688410) (lf 106115691405495) (lf 106115691405495)) (lf 69826438291503) (lf 98966516621364)) (node (node (lf 29140078338053) (lf 8855392017465150701620) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 101164197330952) (lf 44535120437257) (lf 44535120437257)) (lf 1720444884563640414) (lf 1117021359777448042)))) (node (node (node (node (lf 1138821) (lf 8486276976612030644248) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 9150666023434607001652) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 6272586616372495335436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3547567)) (node (node (lf 7526974222789667537028) (lf 1053936881274535980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 9371981919621785370682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287650685304900) (lf 936849887898239002) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3391803)) (node (node (lf 117108525703317) (lf 1144030864054665300) (lf 117108525703317) (lf 117108525703317)) (node (lf 136902151184567) (lf 1144040757645852744) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369543845) (lf 909823886718713904) (lf 15369543845) (lf 15369543845)) (lf 3457383)) (node (node (lf 1302683) (lf 9371900847131911159852) (lf 1302683) (lf 1302683)) (node (lf 175926222913568) (lf 9372063007504822370404) (lf 175926222913568) (lf 175926222913568)) (lf 9372026984762365821102) (lf 1008900880973791243))) (node (node (node (lf 1409392645) (lf 837753098406936600) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1116992771199664182) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 828759097855049740) (lf 114912724033677) (lf 114912724033677)) (lf 3260687)) (node (node (lf 1433759) (lf 1144013271868620852) (lf 1433759) (lf 1433759)) (node (lf 16174817457) (lf 8412670166292385923136) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 101165807943712) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 100066162573458) (lf 1117018062383415396) (lf 100066162573458) (lf 100066162573458)) (node (lf 12819325083) (lf 8634103159368411021388) (lf 12819325083) (lf 12819325083)) (node (lf 16712081637) (lf 936859785516154954) (lf 16712081637) (lf 16712081637)) (lf 3252619)) (node (node (lf 106113677893777) (lf 9372062976718496792620) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 909820591069544490) (lf 1613893) (lf 1613893)) (lf 958515) (lf 1035930175722176523))) (node (node (node (lf 73735) (lf 1143997876692123672) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 9150666024534118629430) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1071933684510867468) (lf 14027448523) (lf 14027448523)) (lf 3244321)) (node (node (lf 10805715085) (lf 1116994972639232058) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9150666030031676768320) (lf 12550824083) (lf 12550824083)) (node (lf 12913288357932668928030) (lf 7674701308757696561188) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244369)) (node (node (lf 50031738740763) (lf 8855247897879028072492) (lf 50031738740763) (lf 50031738740763)) (node (lf 1417373) (lf 8634103163766457532500) (lf 1417373) (lf 1417373)) (lf 130857656139946) (lf 3539325)) (node (node (lf 12013838499) (lf 1026919677798449204) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 720650711867850760) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121147447) (lf 1117004865827602439))) (node (node (node (lf 352267) (lf 9150566928849641881624) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1144016568389795898) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 6272613645666841002010) (lf 132506252353743) (lf 132506252353743)) (lf 3457325)) (node (node (lf 12013707411) (lf 126454307012680) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1035947767908483144) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789635) (lf 855785095679164458) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 10537361549) (lf 954857684640268332) (lf 10537361549) (lf 10537361549)) (node (lf 140200686117039) (lf 9371981937213971415130) (lf 140200686117039) (lf 140200686117039)) (lf 140203907735787) (lf 102265050841099)) (node (node (lf 12148056227) (lf 8634058110177997701172) (lf 12148056227) (lf 12148056227)) (node (lf 58829174317131) (lf 7674701293364533772296) (lf 58829174317131) (lf 58829174317131)) (lf 2089198) (lf 819740904289386520)))) (node (node (node (node (lf 1204363) (lf 810731500642664472) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 8412553067204515938358) (lf 1450151) (lf 1450151)) (node (lf 1679437) (lf 6493974566855176880140) (lf 1679437) (lf 1679437)) (lf 3227913)) (node (node (lf 385041) (lf 819754098697355316) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 918839882200711232) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 936833391197290522) (lf 14295802005) (lf 14295802005)) (lf 3162431)) (node (node (lf 117108525670533) (lf 1080983767806247002) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1117024657037197384) (lf 16711622837) (lf 16711622837)) (node (lf 13208400242012121219142) (lf 936853188446388286) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457387)) (node (node (lf 53330676293663) (lf 8855419034664868462636) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389089) (lf 9150666053121420951658) (lf 106115691389089) (lf 106115691389089)) (lf 62129856716849) (lf 819754097556504628))) (node (node (node (lf 4630683653) (lf 864774696171208728) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9150503894947532996662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362968211596) (lf 882806691430170636) (lf 114362968211596) (lf 114362968211596)) (lf 3195157)) (node (node (lf 1187857) (lf 981884784794615862) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 9371900858127027437632) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 936836688792567840) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663)) (node (node (lf 10268876937) (lf 1117019161895043174) (lf 10268876937) (lf 10268876937)) (node (lf 105015911211163) (lf 9150639015030982262860) (lf 105015911211163) (lf 105015911211163)) (node (lf 136355549855972) (lf 882809985267433534) (lf 136355549855972) (lf 136355549855972)) (lf 3449251)) (node (node (lf 123705863905425) (lf 8043618184630142189620) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 855780694075883568) (lf 55530505183301) (lf 55530505183301)) (lf 811091) (lf 1116994971498381370))) (node (node (node (lf 40133852209157) (lf 8855355973274968883224) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 8043645209526441345082) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 6493992585651732906004) (lf 62127843434569) (lf 62127843434569)) (lf 3162407)) (node (node (lf 11879456905) (lf 981890282352754752) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 1035940071326974024) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 193520556818512) (lf 7010555472807673069606) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 120407194837147) (lf 9150404810258172526636) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244527) (lf 8634112170965712289876) (lf 35738356244527) (lf 35738356244527)) (lf 62129856929895) (lf 3441023)) (node (node (lf 15235080355) (lf 1116991671688036404) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 828755799051681800) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 206716307161204) (lf 1117012563684425818))) (node (node (node (lf 1400971) (lf 9150593950447406153752) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 8043735281518988918842) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 6494019610548032061466) (lf 132506252353681) (lf 132506252353681)) (lf 3244337)) (node (node (lf 1220629) (lf 954875281658249292) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1144034160575987784) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 7231979454286396899370) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 10537312397) (lf 1080958476085690412) (lf 10537312397) (lf 10537312397)) (node (lf 140200551833759) (lf 8634103170363527299168) (lf 140200551833759) (lf 140200551833759)) (lf 140203907735759) (lf 105563586388032)) (node (node (lf 15369281669) (lf 8412724202890844700724) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 6051198665889813790732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114710206) (lf 954848893110747160))))))
set_option maxRecDepth 524288 in
private def p27453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a37bc7210ded196639086588d631d2435845e98eae17a239ac7550bd11cce3a985e88b8b1cd42e2460b8e66171200ac60b0029181e30380148c03180400a4e0d8192015c70646c780b21b1a72ec1851cb9369e2e88da69b2701fc6c94d8f80fe363a6c8c07f1b21361e0278d8684c301fc13044158102105204ec07b0139026603d8098882f020420b441b8102106a126c07f0499091603f8244848f01fc123424980fe09226b1c07f1ac5092e03f824a812f01ec04b409580f6025204dc07b013505ae03e816a82d301f40b446f1808e1bc2709c2951c2505160c98145026d383670680629cbb01d407681589cb714040154e598d1219de39786769c07032c7014e57869e070a33ec193028604da335c67d0cd5372e27284888cdf0394244464f8cde193a365c6a10d9519263a386488c5b09c40628dcb04a618b272ac073018a095c01c80849ca7064c05e4e0f9c1e09026b2c07f1ac918de0238d6c8413016410440a78c6e029a728cdf70111232e45c83671195393e15680bc855f0abc05e46438e42190a236c3ed0b3e11b2304c3ad0c11393635a861a8d8f09dc6e546b98d6e18d63a486c68833020420c4631814e18c431a87470e6e186c35c806500120f7a723c0a70c6218d43a387370c361ae472383de9c970c2c1c5441d81021072724c3ef08d5391e00480669c8b00bc0444e43843e16c2720c05707da0f8271fc6d308d9375e6eb80a68c7718ec0534e3d8bda136271dc0a70c621d1c30d80669c73127c71bc141096935be26e8d6e9c6b187c36b4dcf8c62029a332cdcf041118b6042862d0cc938ce02b8e328cff187c33f406980ae01a2719c03300c538c602b8dc685530e3c1544ddd89ba11c2302c015014e377430246718df219c2717c19b061938b605d84888d7f1a8435f4df79bee029a319c633014d377e19480a71bbe05626b7c0a708e235bc3184e0d9c1a069a715c057018202140328e298c3e18a211ec3290479389e14383869c4b01dc11e4e2386c20e42710c75d0d2f1d3c34b466f8e4219ba70fc6710c5b1be43164e1d8e7a1a9a488c8b11012040c48845e18bc21d362f4873b0e9e1d3239ec73f0e7918e631c80a68dc31d3c3704da785820b7a34ac3911b4e1a5270dc4790b61386616082dd8ba20b7270bc5cb0ba617826aacd550bd13856162836b065905e606b81789c27116405e465f81aa197a6e2c0ab01623712708c19b060204da707c0a71bba19aa334c7470cd1379e0538de71b95198e39b86629c1b195c30fc7370c3d380e02c8e029c171d6c34a4e0981ca13940e44e0781720e2a702c66b0cfa0a9a0a6c0430299380e01880628c4f1d243134d678b8a17a46b387329c0336bc2f94dff9aae1c126fecd7d0a1537be03b805903a637bc11f86611bf71d243354de79bce198a6fcc185014e021c6fbc6310e8e18926f2c0c504ae0a9a32fc07b00820252306c5611281180e32f86650c06183430d86bd1bc937d631a80a69bcb37940334df38e6e1ae26f8c6650df21af26f7c1d3041137b604282a51bd7189c33ec7490cf937a604084570179379e39b86349bcb00241f0417980f605e46e24dc780c6029c6e3861a9bc71c843274de18e8e197a325c7490c951ad63a386b48c13029c31a86090d720f7a6efc64b1bbb1d243194ddb8ca606a26ebcdd70c7105b603e816c9bb3069c08386550c7f1d2431f4dcd80fe37326ebc2071bab18343324dd389da15146d6cdad0e3137463ae871b8e9e1c6a6e7c665014e183431c4dcd851a09220b7c07d02dd372e0e9820682df03e40b74dc9854a029c33d8dc78e8e18c26e2c0490129370e0558dc1815a0e2a396c5a30c27184c39646198ba618642f84dbf8bb236f66d785f09b77117421c438580fa05ba1c1c385016e0e0a349c57d0bf1185e30b86929b47368c34a4db983ba077c2e447599b56137a30cc7590c321ce42ef4db7812210fa6dac5d50bbd36ce2e985f29b631cec342c74f0d0936be3ac8dad8c321d2e3a585e89b57183c37e4da99af200aa6d3c6190d45185638086150d560e4a6d2c5db0be51b8e0d183928d1b1d6c34646118dc618443a8c7510bd1368e3ad86829af70b7c343c5e91af61a1a6d0c3931b3f1a94307c60f0e9a17a26cec73f0dc5191e30a86469b371bbc381869a8dd71d6c3754d998c221a4417d4d978e7e1a1a6cac025004e14126c9c1e3051e091a6c8c28d0489363e14582469b1b103c21c448b8bde16843ac875b0e4d120624080af0915362e2ed836705f1362600c802707ad09860ea82610489361e17580f70249361607981248d3f1d1c34f4d83815e02e40e2414d81ba05340374d81816a00aa6bfc5cd0a1e35f62f487091af71cfc3a84d7983ae07642e44d7781ba064c0a181c29aeb03740c9814303891bc606e815100dd072e3a386f0838f072c05581c69ae7038c15d4d7188d61ad46b7c7470da535ae04083af1ad535b6070806e9ad710c422b84149ad317a41c8874d0e9e1a926aac7510c221a1c3a6860f0e7635526b3c75b0e95359614782489ac7076c1224d6187f215226afc5cb0bc2142c6aec73b0e0f1d3c3834d5b84b235662f486770e5e1d4a25fc3f9097d355e3ad87588bc7172c2eb85e29aab178c2de82dc9aa70a7c2d34d51858a0d741954d4f83b60a2c10a4d4d853e09622efc5cb0bbd352e23184671665) (q (ReplayFast.packedGroup 6 0x1e7c3b982fb06b60dac2fd878e8f3f0b14160834d0f3d0bee2eb82fa8eff175c16285cb0efd185e2eb82c505f70bec2ef86170e893dee244843a9ef30b046bd477f8efe0d746cccd990ea13dde040807d098d3dce00f80b11ee604da7bac35d1b411de600f80b1026e1de47b9c07b00fa05040a381809ee31234775ceeb0ea13dbe30884969edb16947b5c60f0e513da62bb85b09ecf17443074dbf8ad636fa7b2c23b0e96382c1954f6383c2078c2e44f619e220d5c04b46b988960eb41f386b90805113e22783ad0a3a0f9a7afc51d07c93d76261841c9eb701e422686c49eb309f40c78df49eaf17642f84f5581c63d4e0ca80bc9ea30f3c26184149e9f0a0c12f8f4d83aa09127a5c04500dd3d262b18b1e9e8f13b42864f458b96178e3a685e29e870a7c6b44f418b463cfe30987409d873b0c1ef4f3d81ca035c6084f3b8a86381279cc02f0846021a79bc4b907f9387e1298e1e9e6b013c0954e258c4a021270fc0851c3e3892799c2870701391672286289e6338a40424f2f81fa0e12796c053005519ae27e85c8854b09bc152866b1c493cae13781d104a208fa794c199067e0a341c04f2789460f5a792cd970d4d3c8e11d85611a051c16275850a825b14843888704825304b400c81289e4317443a54f1f86c217a434e832e9e3b036c2434f1b8b9e1cca78cc5090e061c7278bc5cf0c22127278ac2e10b8214321eec5d10e650f561ea801d07b93c4e39986130b4d3c4606d80989e1f013421a8f0d875e0f5a785c68b05b93c262e3851889c313342704f078dc21c1c28485bf092d3c161b0832e9e0701cc03b8ed69e030f342504eff8e961c642a44efd83fa0bc277dc2bf06ce0bea2a5c7330e3e152a77cc2c705e13bde1e685189deb174c779c5cb0bc13bc627a85549ddf103c2604eed8dfa137a25ec4cd09791bb624686ed1dd7367424c473d8e7a12642dd85de9dd3068c2714ee78b72142276fcedf05bd3b961db85089dc7047c2504ee189f213dc0154edf8b7a177a76ec16309853b6e2c0857f017a06e423f84e69db3160405e4e1d9c3a0e4a0dcc1b9035a02f276bc29f04b53b4633b86988f6f0a542ca47a1876e10e23c2c7851da21eda3c2c7a10ba21e123d0c07500ee1d2c705833105821e163c283550f413b562e8874b0582382c1984ed383aa091a768c34b0f09002e02c86bd1be637546fa800b04113b3e03c844f0d893b3603d80d701793b2e02680969d93189c35b43e187c23b1e72680669d8b13ec2aa4ec39c9a0192760c041012d3afe07c867c9d7b065c07c81689d7716ac15d4e8b810a3a2c0d44eb9871e061c7064eb7818e00ec213808882db13040b64e0584a207447024dd780ea016413e818b1bad3ad60c983a103913ace2d684889cb7140c72d4eb18a0a1722757c6bf07bd377e03b82791bbd383e1aa812684cf01dc13c83291c1d05e613381789d5b38f41eb4eab8afe17da754c4470d893a9e01783ef084e0194752ce29010d3a8e2c485f68ae316742b84ea18aee156274fc0c1005e018a74ec27b1be93a6e05d84829d330ca40c581589bf3074411f8df903e93a5e0d4865900293a562cc85971d2713ec2ad4e9187520f7a747c5790179384e0cd8e129d1b06a40438e8b8c4e1952744ce3d07b53a1e18385c89d0b13d42ad4e83810a041c32086289d030b041954e7f884e021a720c2531c8139f616e86850d4a0e4273dc2c5065a39e6705874a9cef00a41ec4ddb8d8a376a71fc6c51c7d1be61c58345071115ce37c85729ceb1a1c16e4e7381961d5612987549ce3056432782409cdf0c9c0ac4e6d9af20802735c61f00cd39a61c18e6787020a542fb4e6587520f82731c19b1cc303cc09b4e5f806e0212702c26f1c0a08fa728c6d308d539266be850c9c8b187c0314e41810a387c11f4e3d87621722715c18d0d8937e632e866c9bdf09c43a9c0c50072095c3a94ded81ca120a6eec4291b9f1b4439a475b818a09c401c81cf04ae081c330862701091d5e0be80948eab00bc042475380e637b2316c0730c591d3e0398e508ccb01643324749818637e2236c0d308d9180e02d8602847b01dc11e4747819a392239fc4471bb90aa613982a88e6f115471e472f80e638aa392c4451c811c8e0398e448e4309dc6f7406780ae019a031c05700c5019602b80648a1b1734286415980ea0562103c059040d02260398088847f01dc11f415b80ea056a0aec07502b90f8e02d83e287c3016c1f0408580e602121ffc07907fd0f7e02d83de87cf016c1f343e580b60f92105c05904150ff603c83fc880301e4200408780e6021a045c07301151c56232842885c3174417042df8ba20b7a171c5d105c512762e7849c8937173c24d44998b9e1262120c0770481100e03c84028bcb172c2f244978b9e125a287c5cd0a1d14262e685088a17173428547098e7e1c52361c73f0d851a4639f86908c8b1cfc32247038e7e1c22366c74f0d9919ce3a786728c0f1cdc303465d8e6e1972320c7370c811b163a38dce8c031d1c30046af8e8e1b12356c6af0d591a76357869c8d171abc34546798d5e19e2380c7030e011bbe38186ee8dcf1c0c37346d18e061b4238fc72f0e3d1c5e39787168d9f1cbc367470b8e5e1c2a305c75b0c151c663ad87188e231d6c38846a18d421c9237dc6a10df51b7635086dc8d671a8435946f98df2) (ReplayFast.packedGroup 6 0x5542614d9f88ae367a85cc457082d3e961bd85fa8b7b16f47d250b789da37f285ac2950b6142ce2d485f6a163115c2444db19b621792857c41d08ae10fa856d013142941c6040802b024a41c21c4c0b907113b8e1e78ee2a157172c2e68a08a1531074853c0b9026d429614690a383320e1a850c027003a04aa84fc025070942762ed83670be1426e1d9841c9b47368c7404f798ba23de284cc6e70e19425e22d828f049a00a420e4edf8c1e1d4439d8d971dbd42567f9841ca12713ac7c146ed8dda12ea848c7290b41423e2f38bd29a2317642b185ee9957343c65584dd1a212c4e2b0856b16254236081880ea11715842b58a0c8977123425d508980560b5c2e44e3f81a638fa6cfc45b0b610e566cf8394a10f02dc0e4508586c22a4282dd05b1631420e2e89012a103172c2e789f0a0ff158c7ab507d8206200a83dc68705c541e62338daa9c4338842f850779b2e367424c85c305bd152e276854a9cd70334735400584e60012745c0c31d1539060628e409bbf062c6ef42678316099a316c0590c59414622d9050a06b033c81a4e8d81863a32814c5d920513ffe0668ffe847b01cc11e4fd5877e3f527acc0591eb111b6224846c9d6b038c75a4bd981da2f62817c039205d3fd60c68ff49ebf114c7af4e7f818e39fa7aac2871ea93a9e0638ea68e7f034439f42a9819e0aa239bc18f0e6d1cbe017872e9c3f066c70f507586ce36927b0c0db1ec11c8e060872284c30a341304d938a9e364a6b1c28b1ac541ce0258200a0e30ebc250506f8a3a0f820b1c163098941b605680af048e00a420b4f0388ca137a6accd591e0541ae36783dc837706ec273425b9ab2096a834c5d10bd1419e167830c9d870dd42fc46318c62000c0068ec28eaf035c3ab50658d8a418e00683de9d7304ec0188eb8a0c3036c04d460388b60a3c2a8859487c30f84301505f87863d1a82ed05b162e157c58e505b8ac61584588505996c20f0c59e4f31805e3cc282bc1491c953b0606a8ec0a0ab010c079813f024d414e27f802aa0a315447ae4d8f83b6363a798c0c11e62018a827c14b209541362fb8386a09703e470850498a0210342aa459381020c246dc85c9076600aa2c8c5910176164a096c4eb0e0a158c0965047809a0252822c3a9088a3adc31490439be60f7a820c04700dd3f8e2ea84eb1fc6177a7fbc51d1fed40fe24684969d1b00dc7464dab9b56138a130c33504c140f613a86c4a0770e5c27187010d5540e632b81a8a06f06240d4503584ae0212819c29f072d40c601b80c3010d2f6601b810897af128425a4bd597aa2f641f48bd69e7f3cfc2d0502f84ae0222816c1cf040d40ae11d8d50a053158c28f4c5989723162813cbcf18da0fb4638502583a61992811c1f105c640867cd850e997732ec1f68cbc8e9301d43a4501f805e371a80ec3eb1a51406e67c82531a1540667228086a02f13a42845015881e1552049c093087d3ff60e78ffca027174c2f043fd875a0ff208bc2ed06a2045c1924fa39f461792808c1f10a1d403e8058be887c3004c00383e0a01b13ac284500b87da0fbc69250098c361ad41ef4ec99d92021a803c103093939f615f8e7c9e173c2c382467f8cfe0a9a245c5d90ac6122a802c1c906a2071269ecd330a3a34f2801c3910d5a1d8a800cf731b4d3bb67ec8eec9fff188435d83ed07be00240324ffd84e21992301c60304113fee1268349048d3fe60e78ff784fe0822735c46b1cd61b5a725c04101aa01ba70fc2911c9519c61d784148ca303b40ad423d84ea03146fa40058652094c11e8159000a003c70f423d8ca2378c338862b047a001c0424ff58972057270fc26f1c3d3fce1d985c8880f101c2604ff187a6013c28c4e1d9c3a17927f7c1c108f6139a7f6c09308753fae22d854d0766105a7f4c1b909cd3f9e1fa85449fcb22b4402810312193f8e39d87070a1115f62be85f69e2b0f0478a849b0b7e170c2868f9b05bd3c5637286e90e161a2c78a4fe18b820b827efc3c11f1f13b428445bd8b7616f47c74fdd86ea17ea7edc3bf0a113f661e08f06892b16fc24a850c9faf103c21e4fd589d6142421486d10e193c6639986cf085d373e2768f190a8912ee26684ba8e2b373c38a4fd38abe13bc2a24fd1809a0272749c08100fe3a4a7e7cd2d17e20fac69a4f958ba23e527e6cbdd1f97339c1f58ce88e571c0c3954fc989da142c785cf0b0e1d3f1e6cb82dc9f8b3eac3c64fc38bba359e2778d669f830d6c2fc4fbf8b9e0b141b58f649f7b095c6164fbb88c616827dcc4671f113ede2d484889f6b11943ac4fb39aae17c27cfc08100fe3a1403d8023002e3e7a7d8c36b1e453ebe1e185088b8b171437384969f5b15742f84fab8b963ea63078fa78e7617927d2c5df1f473d9c39d4fa186b617ea7cfc3db08793e762858f9b8e161a227ccc2bf05bd3e5e6cb8e189f2b1a1c70c4f93810201ec23c843a8e7b172c39a87510dce1cf23c1c48d09311da63b4876f02061e0a7c8c48d02063e3e24c8f8b85be3dce34586e88ee71dcc7b9801f01623e2c09b4f8d8a4617227c5c4ad0f193e2639986130b413e1e11d83310a8e3e1638f86989f071ccc7c0c70b0a111cb639687329eff1c7c2a34f7d89e617223cfc4ef04761e3e6d685468eff020403f8ea08ef313b428547739ee61dcc3bc878f1ee61dfa3c7cf730ef2))) (q (q (ReplayFast.packedGroup 6 0x469603e807b015202c48d24005818a00128fac64b0c3947ce1b08d68a10f02b484351f180a204aa8e7d1cf15b147be0ca8180a37746ec2d851ed8af6155a12cc23b04b147ae1fc8dd0a3d30f3421f51e784a20e422bac5750aad47961288e809f7b33d47de8cc4a13f427c12251d1810247424aec36706c225728f1c361065947860b084c2a3bf0a0c1448556a3bb0a0c12251db84760caa8a1c0ab228547666838c3d04ae332a73fd0f516f900ee01d8e7ea3af075412551d5832e03e409b51d383320e128e8c3af005546b61d78d9f082936968e189588be717cc6d291aca103174484051c1a38226da77dc5db1df5473e54e835d14b147361b08392a3970b1c2e451c982be130a8dbd1b90b9146a68d491b694370d8450d51c785823d928e2c0ad01560e1a8e1c9c30476284a8e0cba104762a728dfc55b0af609122f0c2cb059a00aa2e9c5cb0ba617828dcc2d1237146f617e85c8a37702b4057859aa3730b4c01551b5834646d28dbca6506d628b28dac46109c546ce16985c8a36304c425a51af86c2388419751ad8bb229428d5c361065518c602d863094bb01441eb812b058e38f2513ca5d06d6289a8d4c36706c2288a35cc4b90d7103de07b85c8a34f02bc05c81c8a34b07240c0426783a6099a8d1c36120fd46862318f129f3b07c47ce5021a0420b728cfc9af03e2283a8cec4211cd5466e2768544a32b0f0c8ca4dd38b9a374a78ac1031e2946664da81f1142d42463839090a32f0d9c6d7907ea32b0f045724edb9db617da23dc47b08e602f28c9c3c7076939d62e68e74a3231724829c4fd20a5463e1e384a09aab17346aa518d8b9a462e0f8875122e31c0c6cb82e305ba03fc2e09171094146260fb81fb005519ce33986a4a2df13348b746798cf235328c3c5cd1f5146163578624a16f1734307874b216e1ca438c85a304a245aa86bc5d721ad460e2ae85fe9abb177c6ae87789f673d0c5b24f739ee6126a571c3c307822b8a393cfb30e4d460638787070d5a1ca41c88fc10b45400e14f9002a2ff17347a1517d87f210b28bdc4651b5545e626e8396a2ef040c83bd0770ea145d61ad8f42a2d345a42d15173853e44ba8b8c3b70a1945be2e68e00a2db1734307516b89da151a33cc7790cf21c3a8b4cf670e51459e0f88fc8a2cb17440f891638ea2365c38182dd22c31704285503b834640ea8afc29f1aa645168a28390a1a30a7c7a1860f06b61ca486885f89ddb119c776515d88ce3f64848515b8b9a456623390e29eff1ccc2768f7ea2af1b8c8aacf2505bd454e00d8025025545466be8f469ceb07c473a4fdf9fbe1d428a7c103226145362e690b6a297118c2145149809204aa8a3c1031f15451630986a8a28702e42415141853e3db46b48fc18aba3f026ddc3f51b7544fe1fa87a08e5b0a7c3964f6d853e3db288bc465222d44f62b0909ca277157c73e51398e221c9a89bc1031af544d6307875d0be944ce0818782a2630afc6bd512f83460e5a896c48d07f20ef4230849708521b3c372512b803600a41eb512996ce2d8c6df8b60a24f0a7c7894f7b80f6020405480b51ef5174e2e985d70baa294a892c45b0bed0b5e277855f0a8d0b5616a82d70055429e8538418a247119c6a950afa15e10f2890c43d223f036c24444bf8e961bac25f511d81fe35ea88dc3af082d446616a84f90b91445e230897e8bdf36bc2f75115844e1462889c53b16f5444680185f09e833d0470b510f8ac61682886c2510b453f1e2e08fc6a21715842a285b90be1439e2328f12a1a315742d150138ac639f614f85a29b630ebc20d4b91853e07c473e4a158baa3bca4d9cdb105c524ce02480948667434429e85390666284c855860f0e7636d48098a0b0afa2852199c93313663aac19949b38692174429c90d10a7a0d2c8858ba1172235544d949338a7a3b748688933116142b62e590ac92673b74868910d0a720d244a2857d1266225c873893aa21b434476e894521a23b748418946a21717448098944a1a314f48684d7b8ba235ea862c5cd218944266cb8fe0a1a33eac868834b116943467d5834b069214e4868510783e243b2882c04901b20252881c3cf087d3b7e2e58ede8bc7172c2f18a4ea203197c21f4333883a17ec1998ff29bbb11846ee50d18ba243427cecf9d05c543fe02784a0a18f0d9c6b44dd18ad6431c6e88f56a1ef13348638dd121ed43f62e7860ea1f707c46bf4ae187860f0457044998206126287cc3c1092d434644d90d1126d43de2b585d90bdd43d62468f6ea1e7084c8334d5583e23552878c1030b7943be06b8094a1db0afc875c5d11ce93e2e7c5849ca183430438650c38b9e430a18bc31706191ce63888738a1d3130c19b85faa1cf07c46afc4eb0baa357a305c2bf0bba182a872c1f10ba6177c39d868505ba17046af50e3834636aa870c0b703853f7e3818fde9edf173c7b750df82061ff2343c5cf0d0d437615b85b0857311e427342af85720aba86dcf9d0a95374e6e990d98aba17da86bc5cd0bc143562e890d0a1a70a6422e855d0b6143460f890b6a19f17542f0505f83e2152e15f82dc885b0f0c2e787350ea2152c3688703085a095482f50cd8e661c7c86350cb83e20b8a864c5cf2025431e277856b0a8943162768f82a1871cd434382df0dce170c24d50c18dce127285fc3b30a0942f60f382dca177) (ReplayFast.packedGroup 6 0x93412f8327067e2ffc5fd81cf1fea1934303803325a91ade2a785c8843709b422382a920960c047088bfb01d603ec60685c907da086c60784b9243e1adc35d864b0dee3fd426c83270bd60e2a10dce11004e412c8288c0525c6305413f821b18014b8e22d92e18a9a3d72828c27504de30548288c029adf06246b752df896e134a96ec1471c114b6e1c79244a4f3033496a42a9981a4ab4600819b181209f41548c1103262ff4068927917960fb422283e10a3a30541548c1103262ff40688445032e2fec03a8183255a300402c819b181209f436286d31826137493c8bcb07da11ac20f8d6f0b3a029c37b80b9016e146c2cc85eb09aa12dc25c8c0f1c7619c401a8c0aa4f34ab46008059055230440c98bfd01a211140cb8bfb00ea060c0cd8c0904fa37d46f980ab029201bc0238c0b174f0fa474842a9a5aa0aa40cd8c088cf7114460642a983262ff4064819717f601d460992ad180209f422e805903062e9c93c8c07181a1144362867b045e30147c482a8a5b33d8c12652d781964b5217fc2ff18114b565498bcaa5a71bdc35d5279a4f2064c5fe5279980e49e4968c221180149e69628c0d0192060c02b819b18120a040cb8bfb00ea37d43318df325a249e41f352d18a3a3032967c21b180d4b360668e3aa597087c60252c9980a4b1e1178c069c7f167c71f52c588a63032961c139026d35be2238d6ea583150412652bf830e09cc3624f2d80ee09e46fa4ebf9c7a3cb20a9c1cf04e2111402d80d3015e116c6098c0f00f23afc5fe81891bea37cc90f83e91816054c8204ebf80f2111402d92bb243e1af46f98dd51bea081c0c682f31d7e2fea957d2bb180a034c01980670c361ad49578c1508b6487c6074ff994c2147435e8dd51ff14af60668066a5770fb41f48bcb0de2302a95cc303180d4ade22983e4a56b052431b42ff85fe301a812c077204908a695982289fef004c7fb415382a6301a959c0d304fe0fb4837511b8862446a114cbcb0452301a958d085180d4abe602827501a60fb48378c01255b088460352ab8296301a842d08517fa05148e7c0f917f606346095085830a2fec7f1c14b23a92a5e7fb8c0c952708cc6034a618a3a0ea422983e694a745b47f24a4fa10a2b32515cab706c22a0250fca1f144228a47f191ce945328ac54b835d14a528865278acf06ba2a4a50fd1a912c23f8c4b6c96d14520dac530496d86ce0d8450f496194560d9c1b08a2092bb25744b0835d12d94aa68d491cea0b341645c552a7875e0f6a952c807121e040c45752a3a11a22da07ec0fd02d12a1607091fe94370d9c50d4a4394862a141ae8abea2ab068c8aa52a1869a0d44094529f803600a41ed529d8d5a388a94dc2c506ba3d9294cc46509c51a5614f8694a52f0f3403d529585823e4262fc25504a6317a74ace950ab145561609154a52717446b4501ba0363102948c5d11e854a3e11d8fbca51b020403f855aa517127c1ed5289868a1dca943c029004e0b62472c8e711d641fc472528580fe0204742528390fe119443052819c521c8a93fc2130a7d3936726921ea4fb10cc06d8457090949ee6be8704a4f3004c1044ec9818e487c2118ec8a4ef085411a5203819a480a93ac4231cd549ce41781f1110149c648a8103116949be09b8025042949b6160823b066149ae27d8556a4d313ec2c18556a4cf0d746b44679847619e2932c5cd1af9498e7b182469cef006c73b5261819638ca918c049013906ae26e81aaa217015c065826f014d1d4e1c782730ea515fe91883750bf20e940de857e95a70dac162832a8aeb13ec2ba4a638b56180a515cad314c60dac515506f88a641ba6d7c0c100cd17c6147824c8a8b17c438f8545221616d46d745f18ec21ccc2d985f08d2b35441ae8694a4bf1fac3cd81f10f51497601980648d031964340525b804a049292ccf630489495e25b816aa4ab145c91b52539ec63642928c27d0d89493e0178064a49b02ac05c8484a237115c88d52498032492260bc07700ea305a925c515246d0a960e882510549492601383d8a48f00a401382d91c79491603b826f04a23722921c927100e068c472524181ba064c0e44d858086361291fc043025548f606e81c8a0d30034332c0130cc924be3459068901f23ac49781a3101d48ee22a844909bd48e620784c68cff032c33f8066a46f014c10050918ac242443bc523588c60efc395c5a10e561422919c489081210f22bcc5790aad48c60d7922f86e60e92916c35b04060c32915c7170ec137fe83f8dff0e0948a60f78e18a44f034c2238dc8a44b014c8e84f1d88663c727bfc5cd1efd488e1d181c2a44306440b44e3b80ae38ea90fc44b075a0f7a90ec0ed030a056a90dc249048a078c2aa521981b6115c2198097003a105290bc4f50aad48560658066a4270d7c1c852119a46147468d520f87ea1552906c551082d482e34b920985820cb2903c7431b6948165ee851d17d10be6162835d05f104b62ec812ca06b00dc81a4fff888a3ffa84bc551212d40be062902e9cbf030c72f50ab8ba242aa7a8c3af1ea13aee1448eba9be314742278df10415480e1f7803500c948062fb82950bf547fe021806ea3fb15742d04ed983820dda2bfc57f1db147ee2fd837786f20ddc05e5155a2aa47328fcc0ad015e165a8fbc5571ac614a2888c361222101ee03d80810879)) (q (ReplayFast.packedGroup 6 0x300c13b86310312304a001c00902ba186c003800901c62ff40738c11017e2a4c5e58c0d18260fb4222818900d2000c09c827d180e086c6044009981a30149568c0104e2002430d86b51bc2082c07482d30412004c1f140e98012186c35a820b180a4ab460082711526001c6f080a1182203a422283df0026081c1798145180d082e004861b180a4ab4600827115262f2c1f68c1105a6082c609400981420aa400492ab026d002660292ad18020bcc609827115262f2c0038451000606245fe8f3d257608a412080091d5e199a001c007017e2a4c5e58057048e0b4c60883ed1c8e000c114420b88a21ad400380bf15262f2c02b83e507ce0fb40068f3d05661b120e7c03507de4af2003cc0d05fa0284154824d000e0bcc09b81470566304a003c00718222a4c5e592c925ae4ab4600827105a6073c60a83e107d6302c10586670d4237c4607845722360a942a0857085a7147416942fd88a2304a169c1cf1829093696492ad180209c496b82d3182a114c12642d3800e073c6084007a5924ab46008a9317960aa49598007182a0b4c601807f051e02f2169d2ad1802074c03b844515262f2c1f692c904e24b5c02b8e47088a2a4c5e583ed25924ab4600827105a6081c3338de10c3648540048eae85a70bcc95842a588621212114c3ed2579054e13a8df4814711141f48e64800f3034600800717fe054c60a92b325a9001e13892790452305422d8c0f014602841548a931796487c35e86bf1baa188c034800702720a920a9c2710532116c6078c13014601e493c844102a62f2c01992af1c760ace0c48bfc80cf02fc03341dd83ba0c2410a42a585e604da135c4f50a31073e9638c05180e09ac1108c01045603845e58bff015a0a2c5fe85a908b2149460685e701420aa40e7851b0b2a14fc27a8285829646f409b41cf839e09c496b80a1055208246f0861b1c664b0c1808c09030e091a135cc0725a24b1c6028c0704e20a2c5fe92d70b521164244848500b20284154814b026e0a1417e8c031f1a0a3c135428b81ca16a422c8dca850b01dc05082a9026e304c179867b0312379a135c595017a4a147cf84af0a7d099e0c48f5a84bf15442f8424d8a3a091e005906907cd001e003806684834854003c007040d05769678c0081433034123824d182a0a4c60080a1051e300c1448c05052a30243638c0705e603e45fd832925ae03ec1a1822b17fe09ac12882a50bf62572050c247049a30541498c0100b203e45fd829518120a3c601832903a60a2460292d7239e02ec03a80a101d6009c33086631bf6192c6fa824102ba112c2a0825e849b099c3308247049a30141428c010506300c0e98a9684cf03e45fd8247049a30141438c090506300c19482851802074c8e780bb014203ac0138dfb0c9609040ae85410a86097e25b841d181d0936606824d18022a4c5e5805701f22fec123829118120a2c60192d701d6114c6ef424da5ae304c22a91cf00b203e45fd807501420b4a123cc0d04be305400f82a9049a02f405f8247180203e45fd807501421474229826717fa061400582b284cf02fc5498f3d257641bc5e5425f8552099c604825f02661be212fc01f0552093405e80bf048e300402c80f917f601d407d80a1004e17ac2e48c13031a4b84607844d0972029c37b84d8849b303419a8c11048e300412f824d1806110402c80f917f601d405082ff182a116c6098c0f031a028c30444019be6487a17fc44101f22fec05082fe866b097c1268c03088202bc1338c09048e300407c8bfb0142007c7098c0d182a0bfe609851d031a409212fca931796032c964424d84ce30241268c0706024212126c441048e300402c80f917f601d40508019014e18e46fa863b1bc637546f986cb04be30541268457181a304428e8ff7015e1c945e5814900dd093607c8bfb00ea02842208247180201640538de30c761b2c12f80eb004a303c17f824d064e3fd460942ff981e110403a80a100b218ec36585411de20bfc25c8c1285ff11040138019080610041d5841f07b2302a12fc44101d6009422d8c0d1826303c25c8ff5075a097a133c2471802016407c8bfb00ea0284075802503160bfc19a86651bc6099c220845b0c7630346098c0f0d9612e47fa83ad0652113c201426785fe0cd407c8bfb048e300401380fb0a4a19946f180eb004a304c1338c0f1fea0ca460186b71ff5099e5fd8f5d00b215042a882671805199617f833501f22fec0c582471802016403a80a1014e149633d8c12866b007c15480bf24f202f422c8c1085ff03e45fd82471802007c1548c1505fe02fc93c80bd1822115c6068c13181e12e419a444f8a823fec6014335889e4b4c39b42ff982a03e45fd818b048e300402c807501424b14169cdf51be6303428e82b38cca0f9a123d2b9048d097e20183272581091e07d8025042a14942e440a184da091c60a80250142097c293821484bf02849678c0504e60bfa123c0a104ea4b2a051c3ed25a90286600827d04ee30246018335180209c460282a9003e09b4050827d181202f413b8c0304fe3054012824d1b22153c15991b3070102866008277180609f4604827f182a09b401282a90142028c1c5824d05a61ada051c277180609f419a8c08814309fc60a845b181e30341d68c1304ee300c1388c0504fa302405180a104da03ac0128589048e) (ReplayFast.packedGroup 6 0x1b8487c852b126d13860d184e107260d6c349853111ae47344a646ab919e473448b44e18d561c04270857d0a6225327fbc53512593fd629a88b49bd714d447445a788ca169a6f2d02f1bd6379253bca1b14ed3f8622c84889fb30fd42c18ec49f5b46e401585030b913e9e26685fb157d3e7e3078f858d4a3e843714f53832a18ea79ec387050e42d274bc295070d23ae1b08da091974a8c48b48bb81fe3de2453c01f0249228e11b926a9143161c76241578956055a44fc8cb0edf3d4c475836b1175055e79f835706a60d2425484a302ae1dbc84189211ebe24541dc88d68edf3bd445a4617905e17ac7c241579146128c2548f3f06ae0d4c1a48157115622dc45a88a1114a17dc2fd8295115217941ad876f0e761d1437086ad207e0e4c1de819d114e139c23d837f0c2e227a0abc35309520d5c45184a31e7e0d240ab86859f5624520abc1570b7b3eac490415782ae3cf446b41578772055c7af43b9a0021e0a0abc2c109b616f48468105020604042fd87670eca1ff41ad85e50e761d1434286e10d5a0b7481f839307220ee40678697065a0cac0ab81d11d2d228e25184a906ae0d4c1a788dd11d2228c87887fa9f0b3bd44184f5fa4e220327adcfab12993d4e1b0835d11913d0616091369e7f0d241ab8a209e7b16f479bc8cf02061fe278eced91d953c4692484a09dd709f413c8cda9db7353c10a8293242d3b667f584c09d97130c2fd85c9033203f2759c4c32442139a510cebd098525b64b68a209d5f15dc2fb4ea986c24822500c1851401304e2ec8c129d430ecc9714e4180ee442a002c18b00090ff622583fc984b039c6124ba7888a2e9a318c30b0c6138760a791fe81d3039c0744d8583264b7209fc13f1b0907660ec924a9bbb03049274daf805e36ba6c4c143248105c622b8f1c81eb05c407a4c1780e6305a0b7c19702dd29766c48a5c9b67173c6ee45c58b9e17121cac5d1072936a61f490448be736cc2f94a1384de3902508c0d71d95282e2e585d113f528160278da89403030c0d449ed86960d5c8ee49db851e154476949cba01e34c24aac11f0226414a2dcc5cb0ea23bcc38185b91fb506b60d68fab142522c614e85670b4506b64ed81ad116214ec50285cd140238744e5860f0e5227b450884671aa60d5c4aa49ed8a7628142e687330e16276c2988a0b09d627b42844e8f8e663dbc38585bf0a11399e2338e59a1b23e22723c5631f1138761a888b093db0f0425289ec93ef3f647d349e382aa131a3d1c5cf1ee113ce2798ef6835b06b42548e588f4306d427341ad9c8e06b45088e6708ba139c2fd85f70946276c4f6846313c61e8c35f87a114161b9c90347a386b606743d18ed91c3a272a3d0c45b080e27dc3d0903e9ccf17dc2ae81ad14223cfc2f24e658bf605742fb41ad835a128c4f641ad835a391e2548a12835b06b44f189db077a391c2be8a0b0f4617542ef873b0dc240fc4fb84c31162057c76d4e479c8e39668568a129c8f06b44f189db0a6e14c45028a0b1c6717342758d7d1fb506b62548a13215a0ae43d188b1035a3b6a708d0990a1138061be85f89be307c47854c058a163e6c6024ded99fa31241298d129bcf379c5cd856b173d379e2b085631731372e5ce8ba30abe2e82660c07300ae030480f4c2588b23aca60ac6610c4e3952609c4ef0ad61482608c5cd0b9e2ba2607c4eb1a2248ac8144c0d8ab6155414785988e4f1c9c2d04c0b8ac60aca35ec49f0d7930262728dec980f014494541c981c607225ffcdf31d2104ae028849f1b1204aa5fecbff17f9301616082e097fb12944a780ff12ee2ff483b4c03895a2042600c23505230a4410a4bff86aa222a5fec5cd12fa172c29d898097f713ac7d74bcb8b9e3baa595c5cd1b412b8e2b18f40955b0dac4b54a978c261a22549c7331c021c2c7734a638ba2458a4aec4e90b723eb42ab47378ba245da395ce5b0ab51c965718aef077e2caa184c3090a0a365400d81248def0b0481046cb81c6488a35fc58d0bed1af602890a107b51aee04182531f791ade00d8025024d1a8605690e08cf70144744466781ae026a332c04d1d11191e2bb8ec28c77399c2fd463183360a441c0460986ba0dac55645f188ae10522ddc44d1e6d0b5e763921e83e708ec16b41a58a8e3e1419541918ba2119c1e08fd922ba35fc7b78dab1e261bf491d81ed03e6123c24881a5033e0a74302416b9982109461240f581ea06440b545ad8092025a2b8c029048a092c14790488a87103c75042418a060902292c14f1509135e23285a0895f3f8428544858aee17e2227c57b1d1d100e1e784a087cf16ec77543e38bca04f4323874287c345142d1433588c63e22184c027003a049217fc913020622ca17ec02708290b4e27d84f50a7d0ace275872a8553400424e42a59cb20b72126c55f0b41091e11d8ad28483103c2ad421b887210f4105c0db0129081e223818f0d89057614a8f5282a7033c0a94145833247ba074c2890b5a0aea050c4331e22007485c401381a23aa2004c04d23a1001e2c8859908b6156a001c007017e2a4c5e5805701420aa400480e701c630445fe80030d6a149400992c32572301c6008301181230340c3827d07da4192034c4dd09ad004e004815d181a000c35a80070012038c5fe80e7182202fc5498bcb07da11147af921f07ca3054607851b14c6)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc27485568bff17fc7b08fa916363e048a64f91a27e466a7b0cfab16193b966088ee49d7b3eac57e45ff98223af477285e90d3a3e447d48b1509f6160c2ab82370bfe0d6c7b0832a9f5330447d44f918e661c2c38290cf1f013e164ef81f11ee93e0679f89df03e23cda7bac35713013d861608f4f93be3cfe1aa88fc9e6f2604799c35711f93b967d48a749d7b3af46bb8b069d7b28545864dcf87f2373a74cc53515d53a0e1ab897c92eb25d41ab88ec9ce338fc5534e51895a213a71fc35111e938ae1e1889e9c07023421d4deb87a63fc4250409d813a3f4402484a09bcf477c06c82ba95e32bc48ca8b0c9bb322940f888f49b9714042e44dc79cfa0a7c8a24dbb9cfa45b43944d9ba3aa130a6bbc5830bed334e8e4863a8c2b185427143c587520f1265fc4e50389317e932870498372f4c5f784dd17d92cd61f58cbe964f11141ef4adf896e105246ec35d23ce3542469cf610301233e2af81ac919b13ac7c048b9999e330c28e8cd2915b13ec2c18528913f1734849480f8b920d0492c48078aaa156c14792588ff70a3496c47f9a23242223c4c37f0bf51dee1bd84848eeb108c391477184a2309a3b7c07300f2306a194c4dd06511d560588347070d15162b085448d8f17342e78b5a8cfb295c56b835d153511c6224859f08e118f610682348c6348748fa87668b8b358c6e6830c89e3116c906433d80ea38aa194c44301a2099c72840fd83320cf407e42ff8196015c13a84531b8d0bde56f8b2707822cd217ac0ab0172122210bc89f0ede23620e9c1f11f29042e1858290820f0bfc40540a7889238fa025cc5f0005005663882db068e0d5475e8c9701da0d4c1a6801505e60b1c77c804b188a00dc08581070c7a19246f081d304c218c40538cfa83a703b468f8e9919f6358c186410b8272042c65a813b0f11042e75e8c97032635dc35081c317da3d3405f80e319f6343c00287551a3e18a43188663014f1b1c6764015869a0d4c1aa834705b631c433e80fb05e2012c6228015033639a200acebd192e00dc07680751a3e062c3b8864d1bc61904315810b014e33ec002832904f2343c3ba88b9042e08946768bed03a60bd417b80c11ce2005404384f1091e0eec2e240a79d7a325c03a8f4f1ac63d341478d0f19da09b469d80c500b222b405347719d7a325c68f818b1d32056467d876f1e9a0a3c2fe467d869a0d541a387f9027219f402c877b0eea1dc4676835d0c62347a3fcc1370336064c2fd84e71a3e32d444f880e8cfb0d341a98c7106aa0d1c75e8c9701da0b6c3fc82f10096311401b867d020e1fec31e86410c92201c05b818303363d340ac8d1f065233ea403c8071a1e094c67d81d51e9a36441478d1f1a76062c11e88ad88aa34e2403cf4f19f63a647998d1e8ff30d341a98c7106aa0d1c75e8c9701da0b6c17382cb19a200f4083863d0c86192431087f9188a197c5f692611a1e477467d8e991a3e066c79947f998e20b6c1aa83471d7a325c0768cd1007a041c320862906a619f43fc87fa8cfb030c0608cb50cfa2fb23fdc0ed1d051fe61a38cd105e2395412a82cb1a1e477467d404b86aa012c04a835501ae32d463880d517da04ec01880d91a1e02fc1a382db1d7a325c0768185020e3764321838d071e188468f8e030c6233b23c4c22d17d91d9e01880c90276018a3b2c137032632d2380c07704de37d236fc0e709111aae6f38dca8d1b0f0c8608fae8c2310ec823843889bf116c33842f989d63f6a0c8c50303c9055e1ab834902ae3eac26f87890c22064446b82c105f2245449685d10e6a1c04346893711fa35ec07f84a71e0220348da89068d1b17443a88703127e44742a5c4eb1dca128217cc19106ae3eac79f89210f12174424687511b3a0be449b90f911f90be60c8834906ae3eac46b878905f20ee60f38f9485f306441ab8fab1e7e248417c81911f560d5c1dc89071e7e24840ab892d04d6251489688fc87731e242e881911f560d5c79f874b0e32137c49f89210a72252417c826b128a157c7e98dbb1f110be61db90f4840b3de446b4191915a1fec0ab835706920d4c26f84a50c221e242e8834f049e12b40e3812903221aac3ff87f9100e1ff424685dd077204143b286df0dd21a34705860b0d160be46a884eb09de152c1028df88ecb123487c853b10091aae15f85d103463e447ba88ce832317440c887ff0c1e1aaa0c8c8cd03223e4416088d283231d943b3853d101614ec0c8880491a722e43fc8f370632068c62d48cd8ffa4a5446646ab83461a947c286aa915b18443fd8f3f02ae0d5c1a48353094a1e241a788d10582242425681c7025220040d1810322ae316c1ae8319117d1fee79f815706ae0d243c48919094a234c48583b9095a41f2308cf3f069e0d5c46f834f06ae3eac30887fa9153119c12647fb91d2129446e46119f560d5c1a788e9069e0d5c3c484ad0ba2184489987fa8f130d4c1ab84df0f1222bc29d88a5094a22b445489178b9a0f04849478986a60d5c295cfab116913866cd84bc89bf3eac79f835709be14d449044df9f56055c1ab8ff7069e0d4c1ab8fab1bd63fd42e884df0a6a1e2c3c488fd1292456440684a7122a0644297893689bf14c41a483571f560d3c6f584e111ae203447e84a7122a123429586a50dfa1d7426f857d1299137e26683611c4617d486984de8a57) (ReplayFast.packedGroup 6 0x3ddc2c7447181a611c2034c44700d106ae06881aa961f11e421f47fb83762c3a3b7c0750edd1b1e2e586c68b670cec3fd43e78b660f9a053c275014d36ce1de8db28d770a6435d4f0b819e4afa009c189002501a60c480689e0f0ecc9704ee584fe41ba305c5d10c1506ae0c481aa900b238c40281a312493b662318d529d9701248574a798246464207ec0fd098521661e083bf10b1252e1e083bf14f1231646a8943118a2264123894a8eab02cc3aa466b858e04cc33591889d33463c1658aa508061782690c29f1c45175e2e5860f0e76385c77985d7119134767a985fa8b1f1afc2fb858f1fd11ede2fd87b70bed32b668f8d1b1a3236a461e4c8f833617ea634cc8f1a3a2f946908cad18d228a625c8630898b0ccc262496192c228a274bca1b1dc10c46162831093a71a5c35688dc81fb03f42fd415f93a6057c31d43778bf63fbc1bb4a8f9f7e2a3a746ced90bed3a0e05782ba81ef03dc09345819dc217220ffc37d0b0217e20fcc1ff03f200aa239c47309cd393e27b84f91549121e05680bb090d38fe53584e69bb30e8c2734d9d89ea46ca6c6c1991d2d357623e84750179334e6ca80f6980715747f34af99b2a46ca57bc02904892bd690d855895d3010c2504aa582462a92332c4390cca10ea573ce8d04b92b761fc90cc95b704cc0924aa5822a00aa54fc1c114ef0c4c52dc2b50749289670c8f251c45286e08984a086df0dbc18990f293c70a7c8f9497ba20e25fa4bbc4fb0b91258e2468f731b4d23c647888fd11e2258c51b8b0d13be3e1487649639e7e23c677a81bb1e8a28e245ecf431ee9222e2c28587017918264458a251116182452d488b94ee0d7450d8a388d273d8c12542b18b9a3e0a0ddc2b10a7a1a4c47e835103751a4e47881bb117a0d4415881bb069e0dd41a686930c8e23e444588f71bb217546ae48ed86620fd44f148bd837623c4476834f117a0d444459107114922f61a888bc91e338fc0dd48ed869a06ee47681bb0a4523b60dd8b0d11e2277c53a8f3311d923ce7ca8a74837725dc47881bb11e620441ab87fc91e7207c6aa884e91e306ec4bb83550ff9236e11d916a8377258c54f90ab0376236c7cf88f2837706ec8558aa506ae2b6c4bd918d11e12b6e4b7918d138925ee7cf897a954b2a9c7cf8b00953f0d54257497d9f562c7a158c1bb094a25f425742ab85560ac405e4a7389ce493431d4a7194ea2aac1ae8a3694d702bc05c81c294d30b048b34a6794ce29a42118421187d29a669384271885299e6228d37084a34a24e9d1d30bf525f61a8897c937b07c437b47c38bee48043e1863a8d4f45c4353497d92fa12940dd48ed91da3e524bec97706aa258c0dd897d06ae3eac4ef918d130125f65868b0b154e2c0442785e503461d1435690331d0525e62c18d6492ef129c0dd48ed91da277a0a2c63b028a17ea4bac0df00dd258e25181ba91e33eac4ef48ed83e226023e1c0b90b291ed675591fa8dd30ad47274523869623f2242c2270b6106ee0dd848511dd06ee24281bb0a4612b445287370ff906ee1a381ba8bff14d442845438786211a291c4851f5223f2242c34b03750b861e188ec837706ec29e85fe851b15dc207854324360a3424241bb85c206ec3748eef080e17dc76592010a461652374c3510dd2288417046e985c206ec77784070bee334c90085fb0b2a12662918e8686f30b142768311847606920ddc1bb05c20d4478e85f6837717fc608837903762bbc39287510e060cb425688530e6e3c5c7b789dd01fe125418881e71df10cb62fd819b0c7506ee2ff8c110bee1574254860f0e5206ec56d84d715cd06ee60881bb0bfe0de4254874b1c161d446ce87030c1e1ca437e85fb06b60cb454f87c3154a0f0c2d38f0325323dbc24e8715019e06242e18495089a4914195432d85c206ec1bc8c110bf60d6c7a189750e96382c2fd835b07863dbc2e190bb06590de62ff8c1115ba2c2c30787290bee157425484d7160106ee0dd853d1dc906ee7728a6914de1ed41708a7309321ba453381bb069a26f41a7896303e243546bf8a71076e36347eb8ea3223d06ee90085fb1fde0de48fd847b224a13140dd816c8dd312a453683c31e0e1ca486c84d6893329cc7728a691822296c24c8fd11379126639b88f085c3126429e82e08933126447a918711f9126624c81571ec20d548c389df03a62602285c4fb23ed12be7d588fc893329d48c38a6e85c3142c1708a6915d20d344e8834f03a625da170c5ff095a25f42ff850b09321ba45358af513a625e442582c1020607c417086890e161c142574af58a161ba4246835115f129ae57a89d7252a213a374c34d0a1512be29a8af6893329bc5358963091a0d344de88f103e2040c24c86e50dd21c2c34584ae95f322943fe8103179525f61a7850a91e312b441b450b8bfe142c5348aef15d223c44e882c111de0d5c4bb81f11e163a62478cc1106a625dc8688aa08a1717fc6088ff111e225f457a8afb1546274c4bc81f10e5a1ccc86a855d0a162be24bec97d161625fc8b289dc92fb25f4601896f22ca2712601d0d10e6a1b9c246894f0932300a4becaa721a225f2478c35711e230447f8848d18220d5c45287350dce126425687fc9fe30d4c7f8835511f53fc61aa888b21a2236a7e8c35321a2258a7c0c35111f91d5e02687568a1719dc3858d4d0a16)) (q (ReplayFast.packedGroup 6 0xd1c1c1835306aa13fc7d586932552165c29788f10bc62fd66808a4a8bc73eac9548383094e2eb4463874b128a25346ab88e9227a25222e5c52f04d63b6c2e58b3b008e16e68ef823489ff0d1c1a984ff05e2171c40382cd059616e459d91df17ea12d429f8edb0b9601b411a45b9868e0d4c27f82f10b8e201c16682cb09020d341c183550a5e23c47a88bf507aa42d4297834706a613fc17882cb059a171c40388f117ea0d542dc85e29ea323c4954896d0b722fd625084a723a2475409b80b91ea113fe1a6834707063fc47d592a909fe165e7d584810b221aac5e48d490e962fd46a58d5715ae2e8c84e8a5689ff0d341a38fab255212041c183530a5e23c427e83d5149642b46a58d4089fb3eac1748353068e1724091811509fe414c27e8d810166165a7f8c34706a63fc4815853f09ea09ac02883d722560ebc88c502b9fe214fc24f826a9fe30ba44bb4f239fe229f266ac4a90a7d312e67f8cd504aa312a420d10b21e2414414982348b2f165c791438981760e22409d08d10d2204c7b688409e4701fc1c187ef0f361efc3fa87f125523c8a7f8cab1147e26248158b3e9f7f2a544d78b99173a3efc5284d039a86340c1e08a8096af43145cc4a8196c63fc4541498f95022d745ab8f23131d2d561e08b6295f72d545ae856316b11bb65908afb16061bb4577512d83fa09aa850ca91172e29344d590a116b512563998f171ede1c2c24a511f8a0244762b88b18a233303405d8b3aa21702b40578598963b164472d854f01662c7287cc50120c943c614482baa1c33c5c52050df845a272a7fac5cd1fe92bce2d48480946712d45bf85351675143e5838b0b0ff628cc8cb8aa685ef143c38283c305ed28c66088aeb15de2bcc550919714612d7e2e690c521262d7a869c96d143a182448b8960a19f2d942b08b669dcf1c0c806474392da4aa450e83c1093a1b94373870b0e863b9c2ef50b5a19e42b685690b516b5433e6a08d4b129142667d592a921312b868a68d7f1bfa28f41e084eb16bd290e5488b93159a2e5c8d18b8a8bc7290c2f18b9694873bd449b49298b9a1d448a68d7f0e062b844944a2789d62ae250eca43144e0d841b38a1c9feb173c5da8ff516ad2f1e2e687510e0637f438284ed12752c962e78b25178d252e304896d12c249944a550cd9f561aac5ce8ad1213a294284cca91149a2e3c16290989e8f1c147a38b98a00308b443e4d0187aa12046a58d411a0240048568ff5216b0ef41e08b38a15b0efc1e08b2ca14f1e6c11d87bea1433efc5c7509995223d944d54a3b94762652597cd4b17e9172e13591d1100d0f9e2e5860f0e7616e42ef8ef507ce2d722dcc5b91fa23bd4597508d8b9a173c4324bad838e17344028baca11302dc0559050995b47646564a3b96c63d94541494b89d6142417c83c1129628ec1ae8aaea10b16447d592a90d56348a837c49f07061294478906f10f941de4b68c5f12c141be8d4894ca0d302b410a4e8381763a0a5bfc53d09690b2616485e10ae22dfa6fec5cd1bf941968df8554a0bb02dc05582baa0b735fc4b64575816e02ac12285750aae085475d8234a0a30aec93b45278a4e155a7d8c5571a7f358c11a4b958ef21c145cc4b8d8b1217f25bfc5c7163217825a8c70322c12cee1228006966f104c2604a6794ce241a58ec501204236042cc4b19881a156a588c5cd0b9e2d62584cb590f062dba547cb4117262e6c3468b6494f73c5c5a84a4b936a2e7c54d8a5716ca3efc5d14a3d96122c4458c8dff1639261e53d8a3d166e261c7df8b3a9353292c4d44a47948e2a245bf89a51f622e0a525ca8f14952e065c083c116a12a3e5ca8b59151e2e32426c84d125614fa058c0a901620712426c1fd0a7d212e4258857099a21325f9d0a7004e106a43ecbf310fa0fac1f78d4497e735045f983ed1a7d411e2fb84590f6d1c9e2ed872697ef009c1ed4bf5963e2b942328b04908f214c4238465109921f65fa83e917ed217e293823490b7217c43e846310b515e62bc8414a08b41145ee4fa99c0e0e92589cb131f51217e230846710bd38ee9668e3b01823112822cce907da33b2003c0070aad40961478244a043155c2ac80811cb5407e02883daa03b333c1f68cd0a01f03040648c20a017330c614825519b509fe6858d0907d62f8213bc27704fe09f4681500196c60ef459f4ffb804e00740934e07815a3fea6e0ce0705ea37042444ffb816e07127f6c031005e000a589d05d16251c9e2b087269397272c7f6901d17d93fde1e684809feb2a0411d898e96272c4c5904ff1847626527f7c461168118362af860c9fdb402c1f48be69c0f02ec7034fe9851216527f3cd830cdd3f5e86c915c9fa30f04747c5cf1d1d3ea682d8b1c8d1b13ac3464f9f9dc246da74bd297079a3a5a39cc7390bbd3e46383871b1f223e3a7c2c55d0e593e0e29785d282370a4c2fc4111a52e3c0477b811102363b827bac1fd1e123bf27b9c36b20fd3bf618e8efc9ec30b34165851907920f440154f53855e16c279fc23715a52c96592846516993cce1e585e09e4b3c0477b8cd3823e044c7704b29812647447f64aed9b2a1722494cb5f16520be4576490599a6049a404c8f9101224a48da89049e3b12345b648a5a1be2292579c1bb15e5393e7fd834292573bdc94b8e4f1e01239e47381a3125515fe18a857e8b1f) (ReplayFast.packedGroup 6 0x28744b684eb0782430428445cb862211d65bf806a8623128c09182fb00d6172c1888a85046246ec0374311869a0d1c035853d0b963eac29c835306aa0e0c95488f102460ba418885d30b62082c304843d08ea288484a4609a28639822e9cfab0b5e41ba2e5c06b0a7a0d341a382ef06aa0e0c1a985cb2552174c32f8a85046232b22e9c34d00d614f41a385cb25520bbc29c88f1024604541c183530b71172e17d85d28b730c448108d63046a16bc43e43118b5221f217dc53300d50b2650e873d25510a5e2818a7a80d70a5c25485b9069a0d1c164860900d60d4c47881fd05f63eac58d8b13162a260451b8a7509de0c422dcc29709520d341a382c90c1201ac1c1835311e207f41358fab0b222c4c5558981163e2f2439642c9859207f40358cd5052d165e7e8881310ce21b42b1886885930a5c25482c88a4f155c6b1867b04690b26035834d068e0e0c16482fb21090f9e1e98f3285f70d4c1a382fb09ea0f9c17882cb059a172a1f3c2fb09ea01ac14b8353068e0d341f38ef11d0a303488590f11ac61164293823487cf014417d859700d60a5c1a98355068e0ebc1eb843107ce149e0a684e687cf0f9c25586b687cf13d476d85b916750bee035853e859301ac1a6834707060b247d585910d564aa46a1853f0a32171c1788d4707d60fa45fc85251a910b26035912d0a7d01ae29a806b0a5e23c210ec3b704232514862893683630ebc88d8eb3215101ae29785350b2e01ac7d583550d8e251449b8fdf122901ae17d852f0b2e0d341a382970a6a23c427d8e9307060d4c1aa821105e20b2c166880707ce0b24207806b00da27dc5198d6b09ce06c40df888b0a1501ae27d806b0a4e0874023823520ba04da10ec8f1042e150428d8383146633cc32f86c3048a0a3c3bc406b91e2085c27d8383076e28cc32f806b0e86358c10e85570aba18623a1c8f1042e0e0c3a1877989f614a23a1c55d21e2186630c89370782245230cc61923b222721f3c3470a5e165c1a6853506aa0f9a390c4fb0a4f358c29343e787aa23c41c185d7042e3462108c52f0b2e0d341a3829709f60d4c1aa83e7223a407c25584fb17021c841088d63118a292a390cb810b720bda1f3c34d068e14d429788f10b2e03fc3a1838307aa0f9c68c46c398961c8467f43e78a6a14bc47880ff07ce42b22ebc5d72159165e25182968a1f13ec4508f4d0ab50bde4628b8104690a5e1a6834706a60d5414b81e703ee07f417b824b0b2e14d425286c315c20e0c7fa85911352143c5239079095a20122cbc353052e07f417b834703ee092c1a68fab03ce0e0c47892a90b2e3fd485087331afe1c2c3bc8b548b2f0d4c14b81fd05ee0d1c0fb834d05de079c1aa84a1076e092c7d592a9070625142cb85cd176a2a4411d89aa8b2f454484c42f785ee0a5c17381fb03fa07dc1a98355068e0d3417d85971d12079c4208c110a1e1ccc385870511ed21060f386c30706400410588e5015a2cec2748dfd121a24c449c88c311c624d42e791968d8718244b68a1d0782416a2cbc29705f607f44a542f7852e0b9c0fd81fd03ee0bbc0f3834d068e0e0c1a9835509020bdc12585970b2241dc36183d5163a2f1c4d4850f148e263c2338987077a3502361c29703fa0bdc17781f703f60b9c4a5859786a60d1c125834d1f560e0c1aa853511e24aa45fa878d094249248c842f786a60a5c0fe848103f607dc17781e7069a0d1c1c182fb09fe12848698b1d0ea21c0c800850f05ee28c227fc3d924924744280911885f70b9c4bb429789fe3dec2cb82f10b8e3d8417d859705e20af427f8f7b1d3221042c8834706a61a4c1a682cd05960e0c1aa8b251fea217c02e865f0462088c14b8a3b076e011c8e8843b0ea2183c22e86c30e520fcc47c88fb049a23da51dc43f087a0bd40708de890bf165c17882bd09fe3dec74c82fb10820d341a982cd059614fc2569089026d21061a3834d1f560d4c29a852f11e21b1c85092a91fa228ea17dc59705e20b2c2e384ff1ef60d4c1aa8347069a0b2442f82fb10822cec2ab91df1a7d0bee1aa835309fe3dec2cb82f10592217c74c83470b8e0b2c16685cb057a0d3429a82fa90bf197c023806b11c90bee47889f70a16157442f829905f61b1c30787290b4634067e889129497217c2ab42fb926e0bec4614a33881e015490c887c93ef4aa44b689f714392026858843c8cf7477c462459790120ba427f835306aa0d345198a4b0a7612b433d8b810d6e165a5c0c65f150a10fa592c60912da3f4450e4a4b946620241a6834707060d4c5928fab0b221aac52592a9179244a43a5860f1f7e355c3948f570b462b6414f89b6964b0d545198809164a09ac07f83b71e2e174c48a4b25901214fa519c80909fe24ac4a5c4a50a7d2396919843e90130d341a385350a5e23c417480ff07060d4c27e874310123eac85083551fa22452404c52f101223c2462d1050576039c21f48098a5e19ec25a814f0a1621f4612885e89fb0ba44bb84fc89ff0d341a98355068e13fc29d8535146612941c1848112962c7430786fd0e96382c6ab84ad0b220e0c47288c5101218346914b1d8b9a2c945884a7b9cb62c7403f902094670d4c27f8347094a12b453d82f10b8e0b2c1668a33016e04da53dc34d06aa13fc2568535094a0d4c35b90550b2d178e5c08a7a8b2f422473044ff869a))) (q (q (ReplayFast.packedGroup 6 0x231685984e6918735946e685f8914306542fd47c3868e0f3c187806b069a1f0a1e7c353079d20d65648f7115790b9e17388348d1b26244d789950d1a26aa41acf4311350b9e43682e7106921f692990970bf121b62f48da10d5a40cc4b5835d12bd219e39688e8879f0c3c0358eaf079e0c3c03588670bed21a62ab85590a021052433c30f00d60d1c18f82e50b12372c20a82d3100d216e0cc85fa906b20f41ae8834908f216c423420ba15e01241058095087202bc84d485f858e13d42e44229806608a2424c3e70b9121060258c5c902728844038ea30ce11de65c684148ec700ac8c4820d0ef118f6163834d005608343b1830c855f0d5416381ff1d561e245108af9212a02f41578d5d087610e432f808d078e00ac8c4863c8ccb0b1c0ff8eab0f12288484a86651aba005c3a245d38246174a3bcc5af04691d8e09a8f3c8eaf172485f84c08eab0864163834d0b920c3428081330eaa4622388c3d92492474487c46e1858e3be412186e10b521c442a685c88dc31b847214711887610e40248e888d5315642f88e4284870b1c1aa8e2f0d51079677c81150246396c1638347069a2cdc552820d03ca090c388830c8e8b008c1ed807a8e87396c88e802a8e7b358c8ee86188e23428c26144138056104c39546e188f22dfa361c0e104691aa6163830d069a3be41a38e270c3104b66ff922d02591a861be820f061919ee388874a8c33415411a46159cb600ac7f985550ab6162c12246098b9212841d885048ba73ac42bac3c71fe6086a27ec4eb0a4111d64b289912346265a203cd6324d10f3e1aa8347144101ae035853906a60d5402a831f08ea231c2038055068e11d4035831f0a66235c44d8937079e24fa23ac35300d60d5420383470a663bd446488d9127222744a08db51abe1cec4e98744880f0d54203834d00aa0c7c4744407869a3bd456790d7145d0f3e27585cd0c1e17a4352869d11ba37f2188ce791aa10bee47482e7834624b2164cb8f16722e2c5cb91eb16e108760e38805161a05365ea8cbb07de2cd2097c1a30c2901ae02a831f1f560b241aa834d00aa0c7c10e834700d60d4c7d592a9025e0534173907f0ec61ab41c8829f113505367d58ad5145a05342b085db1c410b9e7d58a51219a26bc1b390028467173c396406b8a5e01aa10ec055063e08cc10e82c986aa2522119c34d068e0e0c02a8233044208bc18f821d25520b2456c82e706a626da164c34d00aa0c7c1a3821d00d614bc89681fd045e0d5416442e7853e457c1c88cdf17c6345435480cd07da184c7728e7c85930edc16492a907060d4c44d829f177e3d0a164d2a909ea2aac568856320fe1d743b086e10c263eec558892b157a40fc56482b9880e103c606421d9f0601aa10bd0fd0d4908467b5913a829b3eac56a8a2d12e6091c532412f9f5626dc54e8ba315b229648e0869480d7015418f806b0a7d01b624f85ca80d70d5403684a300d501b61a68055063e3eac1728347070623c410b835312ee04bc10e806c825f1b1c2ae8937025e2532036c6c70d2601b2097cdbd1fa2176c520406d926e25147ef90cf1a0501ae02a831f0a7e015418f834d063a12d41aa84fd09420edc17289771f56084202ac14d095a0ae40358353068e0d3429c88f10d8e0c4402a8fab21421d4438182fb22523efc1e0900c80ab0d341a3835506a601ac15c82c90a720c444788055029a0e0c299806d03ee07ec1738e8900f64004105843d081a04bc015406d869a0bc42e382cb059a44749468807005610240368575055e08d46a791ed04290c464fb88f0859305340a7806b0a720bec1a6834706a601ac15c80ff05de0b240a68119021e0ba402a838311e21b1c1888fab214244a43a88fbf07823b9a188ce8900f60c4202ac0550292053202ac35506a60d341a3838300d60ae423a853907aa23c40a6853313ee18243b983cf10fa16a42d7812f00aa07ec17385b99cb6172202ac055046a353c8104475829a01ac29c814f069a0d1c1a982b905f603fc16488f107aa053408c810f05de01ac1c185b9079f1b1c7d590991fa244a2188ce5b10fa16a42d78fb08573129c0a6c3cf00d614e42e9831106a60d5423a8479029a197c0d8c047254e10ea0a6c06b029a14e42e9847508f23e4c1a6834706a60bec1e7831106aa0ae43508a6b0eae10ec1d783db003600640fd821505e208d42e382af0aea06c223ac475079f01ac29e84a3062205342e983cf231e1864820822d015217841784619869a0d1c17d806b029a14e418883b7143e0d540e385d3079e463c1c187730bc20bc411382f10c3247542e484311b3e3c1c2424619a3aa31a22e9c31100d614e41ea84a30ba5175e75f82f08ba70534188806b0a720d341a382fb0a7a0edc50f924906aa0e0c0e385d3026e02ac82045d3a3aa366c09b80b90ce231a2188c06b0a7214f418842e191de0b8447a45439092150c4274311869a0d1c1a982fb062223c42e9835500d62dfc1c186190cbe2c3c2eb461991e2174c1c1861908f221f230cc8f10ba60e0c2ebc5d71a311826830887c8baf175c47845d3943a25b41e08a1e862312840a6c06b0a7205341aa83110b973fec80f4311893e0536035853d0b960c440a68a8509cd0c461a6834700d614e4478835506221adc07f82fb0706174c177853911e221f42d78235042a02dc73045d392c2) (ReplayFast.packedGroup 6 0x2a04188410f86a60874098810e823317240158743217e0ec410d410f94420b2c174834d1f56087400a84a7059603fc173810f0d8e046417c81e70e66184c4a4883503763a240ef89951fa226aa087c10f023212ac1748f7b0b010b2e10e853f002a3bf47ba82cb059a0f241e882ec843b14fc10e82e7002a07f449580f71df20bf65108ffb05fa082c28c42fd87a2049e079812685f324dc93d893e843b087429f41df869a00543968d530aba117421c843f0cbe441417c8095046a00a40ef80af0a4e107217cc65f220a012411a9069012908761a680151f5607f4495821c81ef07f4495912d09ea4a141e483d101ee0bc42e385e107a21462173c34d061e0cb2172c77f0a061852164c8e9101a19f417388e6843b12d42fd8d1d06b6139c44d894908ba457c474401586aa00520f2c0a900dd00561a3801482d7086417040159442005202ac0551eee2cdc08a918903c9053616386b70ead005617c84ad05ca005402a821d029a1adc0b582c905f90b8602a82ef048505ae172801500aa1d540a6821d05ca005402a81311ff61adc1a682f9095214f41a982c9246203fc121873d041e13fc274822302d6156420a80b9070e0b842e685cf175a28ac49c42e1890203fc1ea87330e16126c3ec82e082d713a424083d50aba3fac2bc85cd02d630422bcc60f0e6a1ccc37e86e70e16126c2bc872505c22324436457989020f544028b09120605ac94c8b0089373c5c284890c85f30b9400a805502620054164821d05f20b9402a814d0d6e0bf67fd850523950be6172801500aa1d5400a82e500aa0d4c10e82c9029a03fc7d582fd02623fec35b82430e7a1aa435b8ffb0e7a15e4274855d04061b1c17c8711172d0bf67d582e500aa0d4c363868d069a126c307873303ce1d7438582431486405c27f414d843a0b241ea82e5002a01541a682c71df2079c0fd863b0a7a12a425682fd038e120410c822d12520c34402835b1272053451e8c111b7e2c1a31dc2e5002a015477c821d05920d347d587550c750b26172801500aa04c4172801500aa08740fe824304060d4c16382f11f5614ec42f85c514ba14e428c85910d5613a428689491f121174355859105f20b22286c5cf15022eea17cc60f127e1c4c2ec852085932d0c8e08b231746118c682421d894a0874172801500aa0d347d5878d05f20b242e6894d127e13ac2868b1b15ca2b7457e43e780aa18f4542876285f30f9c8e5421d85ca005402a84a7069a0b1c7d5885f05f2128c2e48115024613a428085031cb60f646c080a9090601bc252821d0a1a1f52388cb43164638cc5ce463b83ce18ec346d0ad15e118ee3e182c98b7e0b2224dc6c70c1e1ccc3ae870b148623e424d45798af2419217ec219061a09840cd838701760a5481082fd0ab118262e68e488b7f293c5cb44ff841a083c59d42f985ca01541a9885f1df207dc0fd84a10e2213fa00ac353002a14e40dd82f9058e17242748fab002a14f429c89370a1b1734399870b1fb6241a17cc34d1f56005429e8eaf0a720be208ec1f70c1100561a6868d0b7e047429d84a503760f5424084ad002a241402187d889f3010c27c416b838e240c402893508c605ac65e4015823a16fc34682e50a7612940dd8015126a1c9447b40158902236400a411d8a7e047434691b10c763eac34685bf023a1e3425a8119021e3b8407f81fd1f560d3428685188c77288417281fd05e2171c08e8519076e3eac48a90f5124113e6844863a823b3eac2df878d0d1a0b9408e82c70b9213a41f38937037617346be860f1fb61ca45a08b33167a22a459f43e783fa13dc27c8aa51df10476346848114423eac2df834d05ca047417cc2f9126d04767d5878d03fa0f9c08a81231dc2212408e923117e6299a1f3c2f107ce12822dfc5bf10be21f451082e50b7e1a3442f853f094a3a8c43383d50376120486f8ef88b7f204c2df887d895a14fa2dfc87d0b7d219e7fd834d0d1a0b9440983d50376120420a886711c6272c021806f015a49642ac855d10d921f673185fa90cf204c1ea81bb0d1a12041a687d9008601bc05692590ab2157447d81c71206201449a88c508c62eba3ecc1c7029a20149218e331fa223fa2dfca210fb2204c2df834d0d1a1f6417288130376219c11682f10b8e201c43e85570aba240443688e29203231447dc8c91a01219e34687d905ca204c1ea81bb0902272a409c4f5102644b23ecc94b09ea44b494288488d1b0d3434687b7208e12ac71f468d9f560b9425488fb10be128c36382c71b9617dc2ae834d02661f648c482f101fe2a3c433868c91f70d3468e8a728b7f17342e7890c8a1b0edc75690e11e2e0af45b18b61157a2a0c5408b6509de157c1ae81a489371cd439986e70e1614342df84eb09362d8247cc70520b123de7e88b5e8fb72b345c78a91149a4a6c4d547d98fb61fb43ec8e2b0fd523662338463120121b67e88abb10da3f4451348c98b9a3f443968f89130a445c4c648c58c1e1ca449a85a10e5a119c4d247c38b9a1f0a436cfd1246a2aba33ecda110da19f217cc2f903751f0e6be8f4682370854148811a879f0d744b542ed8ee600aa172c2ed05c90c7644f8b5685f317342f487330d3a1c2c7918fdb05f213b45cc42e58f860b9418f831d096a0c3c0358347069a347446242e58f860f3c29c82e50b92128473b8e3d0a09)) (q (ReplayFast.packedGroup 6 0x6920fbc51103ed161e2c3850a8baf13d42eb826a8cd708b428c46658236139a19ac53906a212a47ee852f0946420433288fd127e25244a689070ac60cd2332c3510a5e128c25490811fba0d14510863d0cca24fc46b88b5129a24544a285d9058212346b346658d562de45ba89a10f3e2a1a31ec3451b3a06441e842b989ea2c8c58a85d9163e158c2f78e47099a162415c8afc8c772e848e08b9d0c3313bc3c743d1a23e00ac0fc83d104d5185627a90148c23173c2e889d08bc7144410d45e1840248dc87f45d7a2562cea2e9cd5d087d0f261e483d12371172e2e785d113d512562e684948a1b2024240404b8006012c12b8c648a030adc2868a9f074a113c27285b082d702bc204816b15e910562cc8af5082a00a42808b3a8b7302f42278d9f15e90b46445852883230b441068d791ec6064214bc4fb081a464a0b0c2b92472058414b459789d630122c5d10b21e116265978b891fde2c7a2c0d0c51afe424c0d681f1135915f62338c0a8af3383c77c448583e212122bac04f040115362048af4890b173424245438aba3b12293d08b0359046e3c4811a86ff0dfc6ae450d836648ba27fc37b20cd0f1e1e3840d087113e602383da893738a46d744858ea244246fe44758812116421c4407a2163f821f3c06f01c236da1bece77249200221bcc4eb0c150d4e2ae8f90835f06cc0d7432d9cee48da18fc15706b10c763c4810f0bed0c4611b91aa861f13ac0f88dfc85fb217443283bd109d0be642c854285ef49fc11a42f180de410457442ef8a022c62176c0151cd90ba60688d6e85cf1c6c2a342e59f364042170cbdb07d6333a166d2871fe50b2e0ff878901790b2674385fa855f3eec8a5855d241d090e942826b09ea07de1e981f6843b0dec1ac421b99a61282105c563128d07f61e983cb1f3d07ee19e862483ef0f2c8db41af8382113a08ec1af037a04720efd2811d3d05ae22c8610829b0fd42ae8ef0824f485c7788245017619c2091c65f14750476942810e823711ec1be85fa823321dc1fc8860822b35e4758410f8b16162405e410b84763d947e0878e80db0a7c5de406b81ce120a00ac347002901565a983c31665005600a853506aa01540358fab0f1a0054163834d061e084c099813106a619ac53c82430426186409a86a10d7e14cc05e8d7301ce139c25a406b802a01541878fab06aa3be43c6866a80ab0d541a68fab06a601b402a806b126e077c7e888f080d70d4c0358015012b13ec2c184070a51015625380150a660d4c02a8fab069a01b41aa89370b9a0b2202ac06b069a17ec734819506b600542fb85830aba128c2be8fab06aa0d4c29784e70d8e117402a889b1eda2522036c52f002901564b98acd145a29941bc8ad4802b0d541a38055095a005403680950216015418f816a802b015429d809500da01ac08585cb06a60c7c1708d63041e03fc1a6853d095200545108b81022a001c0938049087a10fc47283f50a9a11748e2810f0232238c2e687350eb2046c3738fd10f062a8a08dcfa71565046656087a31569043e2e580ff021e30445fe91270dd9043e7e7810f126a2c442f190e30b2d043e0878afb12722f2c2b18f1c8217129402a409580da01ac163835300aa0c7c29e84a90a76005408e8ef903ee07ec57c8f7b023101b609182ef00aa0c7c25684a502461adc04a8353058e1a8400a853b00da14f41a682f7021617ea04ac12305de0d4c02a831f095a129409186b70a7a14ec1a6809509f2241204ac055063e12b425281230d6e046c29d806d069a14f427c801500aa0c7c29e84a9069a025405682f68247015418f853d095214ec00a835302460b1c77c81f703f63dec099811882470d34196410f8b9a3c4c7e8874b053e355c23a4095812a239202ac34700a90246048843c81ef157c3c7405586aa0054087806b06a60b1c0a6805501ee14e408a81f703f62be43a28118822b01ac163830f002a3be4121820d0eae0b2c4828ffb05c903de087806b00aa05341878015026203dc3aa86e080ab053408781fd00aa048c08a8015094e01ac10d8353058e0c3c2e9857500420f9a02ac1fd0246045400a810f00d6086c0a6834d058e0c3c7d585b900aa3e4c3fa87ed0f7e1f3c3f587df0fce17641b0916e83fb043c03582c7061e3eac77c84a103ee04cc3c685d6829b0d34087806b06a60b1c1878fab0416164435585c5043a14340a681e703fa1d443a587031aae2e54521414d855e0874087806b041600541658ffb059a24140a682e580a23b2a166c10f055e0874165835304160bf400a42cb826201aa157c10f1f56082c355806b058e0c3c1a980151df207dc0fe81fb15f204643cd87eb0fe242dc3f7421d909a005210dc1fd1255082e087806b002a0c3c09880f70a7d047603582c7061e3be40fb81fb0b9204cc53d410f86a6005408782e7023a0b1c350820b0f123aac10d821d0cca14e4087421d802a0b1c35087891d56086c2e4812305de15d4495850500420aba10dc5770efe35747a9420b85ce047416386a1002a043c77c853903ee07ec3c4820b15f204640118eb0841715dc3bf8d5d09090476087834d1d5e04747d585390d8e1f6c0ef81bb07820c7208ec10f002a288408e811502460ba42ba85c905ca127c105411d821e005417385391f563abc10d811d05e1086e3c68e9883bf1b1c5418a41157a) (ReplayFast.packedGroup 6 0x336c2a882eb04ca41b2175c0d517ba00ac676843505d50f5e30f8dae85d7073c67341a797ba00bc0158ced088e49d4033c02b19da411467480df01aa037402d83e919ba30a46538ce700e6069c312806719e209d40098cee80cf33bc06f8cdd01aa30a4023802b19da037465381a70c4a19a4175862f0dba111405f84dd031211bc2ce806685d700ac67680af083e108c67581e3875e13c420b83d919b6150428b8f2b1985069e02381a7083e108c67583af03c60f5c24f8c62834f40bc1168cc280cf00ac676844500b6069c0338cea83c718f481a85171985019e06a8c2900e6037465380df19ba08b466180670c4a3952033c0bf1e161b14672826f19b615440338602834f0354614807301ba329c06f8cdd005633b4222805b017e02bc0568423075a08b46618039205e095c312874f0d5e3c2c13783ff19ca336c2a0859500cf16cc7c6402b81b603846148bdd00563a7c01582eb19e203845ee80e5194e036c61480e719ba117405f861d0c3e189c03386e9034e318c5ee8057005e3f34376849f00a2031466d8769082a145c20f81d5049e0222033c0e5194e1ba403341a78c42196430e86270c36015c5d890351cbe06a40d38e731986093c14d8cdb13b61d641338cea80cf33a41758cf101c22f7402b80db1852039c66e86ed0c361ad430f80c519b60f7c748921f074e339c675843109e100ae0708bdd00ae036c614802f00e6039465380e719ba02ac0548139027617d463180f319d21bb467781891016019c30d861f0d6a3c2c0628e9107be339466d8ce7074e3a1c0f180510055202e0708bdd01ca329c09c813b18c603cc7e6849f002a47c2175ccef05d6039c66e855d01c22f7402b80db185203946538455031208f46f98fcd05ef0bdc674433f867e336a3b4ce5519850bae0728ca705d61ba60c48cee85d733a422980e719ba09d40708bdd00ae036c614802f00e6039465380bf015602a411e86330c3e189c7188767027217d472a8c630266330c24f8d791d7e0bac8f8463d87b2301c20f903118c517d66538bdd02763984631425984b23e5c33a45d7a1d20c7a2e5c8a511dd161e473880a8a1f0d842fa40f789de03da186d1b90619140649f841388260d2c54a4413927e0d5c00a8a0f08262e2c8cf8f94882714e42098b9d135e005450785d10a1e2b448688b9a8827140416d84130b0e3862209c50f15a20d842098e811c163c82209c41304a226bc1ab893e8827143c56883612525059e0b384128b770edc1584587925e283a2b6c5cf0bd1091e2ed82468a1f0d4449f450b8ba21e3c2e08d7a8a03005450744fb9f563d7a23dc5dd0bb2296220ac51707a90eae1d584250b7646140434411893e47c21f2c5cd0b95012e025884087a3006c92d437380ee3a7219ac56d07fd0ae61a784f5068a04c46ce8191100e0d1494283d10a760b4419a81f9244a104494281350dd20c4c168853b002a14e4297833503ce120427a8e87096a08b47ee89cb074a067425080ff05720f8c4d9881e857314e42408589160a2f0415c4335848612d217bce9107ca34b428e8ce685a30cd41cd8501066a0dc41ba83450946142c16884f50a5e0d3c003863d1e9a175a168c34f0a020cd41b982f7082a13ec10982d0882b142c66a42f78a160c4c1a88501066a0dcc1b88375068a070427380af095211ec07082f705da006400e8169098610542f8850e8a170d3c2808345066a0dcc1b885b908fe0704273450189561da219ac34506262a7c1a78fdd09561da442e850110ca142c2c38313095600541a787690a0212a429f8fab0669142e2548e5308b6142c0c882d31675219618984ab0ed2217454f83a5055a04d46f48dd88ed300540108313069e4a1400b8201003e12a41a884a30ed20494630885f9f56497a42ec34f068a21742e3880690bb0c4c1a7850109520d1418682131ac63a1429f42d79a160b5c686484f909e25f2429cda31b4d213e427853b10ba2c2a427c4a9160612b44298aa9034614ec5858b2b0a762c2c3cf8b2110be28d41b38aa9069a27744bd879f1642217c51a8367109d217e2528aef0262214c00a873713b921761a689dd095a214c2528aef020612141a7897e90b3071c62d484f869e2aa2426cf491629212618c90f2848f091c1b58e20906b17342e889d683cb005c0f248098bbe385c404481396462aac1b08a749013175458b47f9955a257a3fad1b7026d0d0e16a83428fe3016c03c844b1be91fbe138902c8af315e48f847ed9602068c55347e7869609223edcbeb17de12e45e841d583aa005410043118b820c444ae45f58ba215842a2860f0e961d7470585f509723aa2398d29d0e611f661e583d30ff11e8e0f887a286a711e41a985b0855f183c39a87290da20aba3e1c5d120f519e60f886788f4700544dd4747903608ec41e40a3884e35c40514443815a02ac1c040c5818a1c02210c44308421d1a3cfc53b03751e3601a80652406032465447839fe642e23bfc01917ed1d8e8d3866e8eaf02b474d4287850e17e23aacc41179a0fac61f474580ae016c5f4473d88aa114c6994725984a17da170c2e11999166622c85988e2349cc40d4703804a006410046ed99d2114467746e1820e232c72392a48d8f041c4658563254916062e685808d7f429c3f746b78ba2471a2c2c585242d1aa694188868d43442c244467d8582))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf413a8cf080cf04e40158bdd008600e6000806e805b0054094402b80ba1bb4674813b18c603cc0648139002a10446738fcd006a3b1c748401380e6091412f824f19e202141408df6801b03cc2088fca8003000461480d919ba03545ee8cef00d2329c0c4802b19da111c03380bf0026195c32c861f1c82336c006878d24ba01946738cc3005a098a006c00d000230a406a8bdd01b233740158ced19de111c0348ca70312004c32c8e4119b6078407d80ab015a04e409d85f518c60b3c1638049048a023c0924013800230a406c8cdd01aa33bc0348ca7031200ac67684dd001a02fc05581ab03520e3c09c8ce5060e17d2000ccef00d2329c0158ced09ba111c03380bf00e6022423586d50da61b6431386590356021c0008039005e004c6618bdd044a337414d808a811300ac676842719ce029c0158ced015e107c211867119d501a6677800d015e02ac0568ecd01c630a466e80d718c601a43268089049e094c0628cdb18fa06340f0824501da39ba044c0690c5202ac05680af1d9a30a406e8bdd005e029c0158ced017e3adc3ba808919ce33ac20f867080d302ac05680af1d9a30a467780671be633a4051921f00d1035e0538cef01ea31f40c6800d01ae075c05580ad015e3b34614807301ba2f7401780e319ba00ac6768cef088e019c6d78e3b0c3a09cc13a826f0c4e33946788cdb0b660cec1228551049e1dd467540d7815602b40578ecd185201cc06e8bdd005e038c66e802b19da33bc2238067017e330c6d78e3b04ae187413a826f0c4e33c466d877501120bac67540a7896e029c06f8ca701ba035c6148cef034e33a4034c06919d5037e0158ced19de111c00680bf0156137406f81d519c9037e677802b19da137406b8c29039606ac1c78cdd01be2f741328ce8839733bc0c4802b19da1374039844700ce02fc329865b03961b7426a873f08d617ac2f6859d084633c48fc8ceb0aa23bac362805b19d1035e0158ced19de111c00680bf0156036406b8cdd194e13740c481d519ca0e3c0d586530396134a0eac0fb03120c1c09b84d302721bec32d81a8839b0ebc67540c5801a171c056824f04a6203c66d40a99be62e9a006c00d014f33a4051c0ab015a02bc0158ced19de13746538ecd185203745ee802f01c6337403380a319d6029c23280a919e209d433f8ced084e339c66e824f04ae094c6618cdb00a60752053c0a319d602ac05680af005633b426e8ca71d9a30a403980dd17ba015c0718cdd088e019c062824f04ae094c6618cdb13b63b4c678854104ea167c053846d09a215cc36d40c5815602b4057802b19da13746538ecd185203745ee806709361c8a051c02b19da137465380e319ba02ac05680af1d9a30a406e8bdd088e019c1d680a30eea100431440a3805633b42118067015a093c12b82531986336c769854107fe0f5c364400d99de33a40068c290146329c06e8069034e33aa034c0dd17ba00bc034802b19da111c0338e6b0153038c66e80dd17ba01cc02d802b19da111c03380bf015e02ac054841f084e0bac7f58ce719b60ebc13784170a8203143368dfb0c3e18cc6ee8229031a04e40298c7d01f21fd2062c25304de016c11f8f2b039a330c91283d7018a063407c8c7c814701a4039805b005633b42238067017e02bc0c482e9002637d431986d3014637ec2358bdd083e108c21380df19d6339c66e804703c50ba6034802b19da111c033826517ba037c66e826f19b60ba436b86d51be6189c194921f19d50ca60158ced017e02b42a882eb205e330c769824f01150bae20f842709e20ebc67342e980ce00ac67680bf08d6107c21183a919d509960c4802b19da111c03380bf015e028c36b86f508d6107c211842719d6339c96f8670814701740ce8067005633b405580a91be6187c6ee8139027617d463180f3174e2c9c67383a700a2127c502857880d3016c0158ced088e019c05f8cf104ca33740718ca700d233ac1d6842308d60ca436b86d505d618d419a406999e2099466e80df01c6329c02d8067005633b417480a30e7e1b5c36982eb039615bc03440a384ca33740718ca7031200ac676844700ce02fc05785670ad2028c67382eb0dae1bd423584d5083e0bde25b867085d7019c6f992b685d32f74653818900e600ac676844700ce02fc0098df50c361b4c6f98ddd08d604ec20f8c6305ee014424f8f0c84cb01cc02d802b19da111c03380bf04ea167c23882e90dae1b543698ca70c3e189c19e80dd045231f45ee81a7005e33ac07c8087084e339c6bc9224801b33a4677800d19d603545ee802b19da33bc03382eb04ca339a175c447006a4672132cceb075a035c653818901b2337402d802b19da111c03380bf04ca336c821870084cb013467580d5005633b4132822904c7098c0eac51703a908a65ee8229198509961d6802b19da111c0339008801b035c653818901b2337402d802b19da111c03380bf001a186c311861f0d6a1b7438082eb08d611c466d83a7083e13c4678400d81ae329c0c480d919ba016c0158ced088e019c05f826508d611c420f8cf10752336c1378701001a37cc17543a99fe613c2006c0d919ba016c05f80af001a0ea43198ce71bf601340f142eb80ce00ac676844707bd099606b8ca700b600ac676844700ce1b5c3698df304ca418c009426581b2337413a826f19e2) (ReplayFast.packedGroup 6 0x2a43144039886a01341d780131e4e3c3c1be84a70a7249f40624011802233b422b8431005a302465340118022025c5ee4011818e02246748445001a318c01b80131ffe01943218de30c36187435a862707be00446778039194e022c63e818d17b21944043872f02b2124c25b841f049e0c9c6d8912b07aa137c093403989ba00e2045cce90112031c009800d18c600dc032861b032e33bc02d8073010200040a391d50116116c05e815d04da081c672408b99d21114009800d18c600dc06380650c36016c0398cf10116339414082068117004c0068c63006e031c03286230dba187c0458e8719ba1444238823d0376134442b40978002019a044c45d00024114033c14920810106000843301aa30a4314862b0c4e01cc06186410cb2028c2448067008231f2033c0c3001a318c051801317b2124c0a48b7e808333a402d800119de1bb40c480670c6500b66748457000200b404b8bdd090633bc0448c29008202641ab8ec0812f032404b86210cb2115c00084830147004c26d86e90351025e006876718c500b6674819d001a318c0098c7d01da06140168bdd0062032404b86570caa187c325806502b6028c7e64097833a33a40168bdd019231f40c28457002600040d484db090500b663e8457001a00042418cef005a30a402088d3012d03560068c63083e10cc8188c28814712dc6b5408989b602242728ca6811301cc228805b002600040c480c31bb6019e13681971bd100b60068c63006e01cc228805b09b6004c076818d09ca329c0618a011d16376c32a824f04da192c0ad8e5d096e0c9c11c85f115ee336a015d2031c6a1082006c02b001a12ac251802c801b00340bf8c28807303040098ddd0c4233bc32c9036801b00e40bd8ca700ce2f7401780c1001a339c01584db0026280432a83550c4e021c20f81410255019e0068ce70002028a006c02b001a031c06080c319da2f746538043036a35b2006c02b09b6004c000814119de38745ee8ea719da139465381890352195c30f8ddd06aa0032028cddd01823a9201ac6b5011100ae06a802b194e014467380011c3a2f7401a8ce900ce186c35a86ed1d21019e009806681ab000470e80511f9900ae0008e1d00a23f3400980d50ffa12b401540d5800238745ee805119ce004c06a8ced02fe3a9c61440d58a4a2f74064817f00a2339c2928bdd006a004c61480cb010e18a430f8fcd1bb9032e000841f084a450c3ab8de919d500ae0158e36818b211c67640a3829e4102028c0f3005638e402884ad1c1e47c201cc17518f900ae01c8ced0056107c25284a7014500ae253803919da127c67380c50926004c00091ff17ba00d40159202818b00041f78e1d17b9028e24f8ce701fe004c00084271852392c2d68bdd02420fbc40f8edf10a900e600980010072127c0518481090633bc26085251f9a129c755884a814700e40008457090500e620f84930026149424f8bdd19ce00d401c8ce91f9a0f14359862300cf37740328c29019605e466e403999ce14945ee8ca71f9a032401a801300ca00ae30e86b1078a33a2009c06717ba00ac65380010272004c67684e5014607140e38e07007230a48a1841f069e0e8c1a28cdd018a1c8c817825319863d3466d40c58056329c0008139002633b427280a3038a065467281c700ce2f741d18cdd04e633bc0c180391852030402b80730c4a1b1422a828b19e1028e0158ca70026028c67640a78a721202051c3511b09019e0098ced0056329c09c80010c6e1494272806717ae139429e83510ec5019e27281c505ea011629e8bd6807300ac653817d002633b40158ca7027200040228cbe802704e400080390056329c0228013038501160158193194d004e02284db007233a4222801308ba00ac6538139000206cc0338bdd208a0334051866721de107c026846b19ce2ffc36b40a3800204e40158ca7007201140d98e5680cf395c32f40458056329c00081390072064c0e24039802600ac0be8ca6802730a40158ca7032604e401c8e6118c600dc022813700ce0064063845d000233a402d801319d63b240379044802700ac653819302723984631803723aa31f409b80eb004a00040518ce50316377c66d828300260d2c1a281c28147064c09b801f07423d548928388807330a401c8ce7008a028c0538c63006e031c039845d0056329c09c800120822f7402b8ce9208a33bc3768ec919d602041d780bf01163394186818f1dd6014c362900b1c49022e75a8e8709461444045841f07a902fe7b189ec814f00ac653819302721b2a051c03919ce04e400a808f81e61042022c03919ce04e400090410072339c11a851700a62f740228c290116107c21181cd07b1022e01792bd0c3a189c0638086808b117409c80012082411201ccc2900722f740e7861d0c4e00ea01ccc290072011466184270462337481786291be602265d38ce8807304e401c4067888e33ba015c02b17ba04e40338ced00d300048208ce7045a08c46748e4b1986337461482571b51019e033807d00562f7409c8001045a392c1188cc31852337403980c30ea6395467286251c2633a467786ed19e2016c0c4903c80cf00ac5ee81390002019c034801900dd01a66778c6300024104673803f18fa3d2c7258cc31852030c1d58ceb046233743a98e5519ca18940cd81371d0e33a43768ea100b6)) (q (ReplayFast.packedGroup 6 0x5e67d5883c82eb050483f416f82de05d4427416f82de14ec0bc834f10220d1441b834d00760b040a18df10bfd060e29d814282f320fc0bc879f10ae005401d85d10a6a465c4284179907e055c408829f002a00ec3cf8183106e20cc1678857029e0c640f881788307215c408883f144a07c40a7417b899a44d20bcc12d0bfd05d629e816f9f5621520b3cfe5077e0f0447f41478c1e1d7435287510d220d9c86383930546051a0b2c34d0075058e045828c82bf3eac50b415b8ef2106a0a8c3610621053e0a18151029d0566555829f130105460a8853b0a5e0d142e885390692213c7d58b2315562604426872c82a314ec0ac88fd0a72213c0a88159163629d42e887330e3e0d5c297898103e6104a0acc5d102b105462e8815102b314bc3a6880882a312bc29c82b9109e174455588131179053e0a18a390a76420c51b41439ce2050c00a814f069623d20a7ca6f0ff60d844eb8835071a368484187ed1ca22c320a3c2bf213a41d48768d8b08aa06247fe4143828612a458641439dea1fea0a0c4eb0ac61d743af87610e0e1c24309900d20520fa42d0412b93aa3eac50184a500263f4429d89fe824f40745ed411b91b63f048ed411989ca1d8a07ec86b21ea21da07ac5e718e1032e0658fab1519032e29d8a89002a27040658a8d01ea35544b48357063d03d60658a8d002a2a244e08d55069e25a2065c535151629b454484a5122e004a032cba306c22b5a008c011002a032c2eb40118bf6032c8f0834b0022130c183815e802301940088f770696163c06584c101ea046c219814481eb1304008858f1aee1e0a032c0110bee019407e8f8c802312ac00840eb92be0f3c4b940119b3600447bb86651d1a0b2206fc9891faa26aa06bc9b10abe26d2032c175098500467bb80651f4a035c0088a2081af03142fb40d590362564081899480cb17dc2fd8065032a00540658eaf052a0e0419b84c480cb17ec03281bf1b3501960ca806501963ddc2fb815d052a116c1c08163038612cc29f4065898217dc29c8f7708b603540dc859509ea019206ac45b1eee02b473240cb86a20d1451040c588b6130204cc8cf142d014604c895e807703144148051007503167d5853b105d00ee06584a50075010689c85a08077207c06a88291f5620bc4188823018a20841e1803b105a118c605804081ab14ec065c617106103160628823019620a440f80d50952209a06ac03b105a20c48ae8eed0ac213340d68eef1049032e29d80c5904620c4864882e80a33eac417881f00a212a44138fd7094a208a053c1191109027e27b8518812f25ac4db836112e5023605680ab011a174a045c08b013e025a051c141011d027e2078f77247209042ac816702ca15ec2278d5d1c0502663d18a4c812f025c260408b8116103c04bc3470665022e19c84c680fb42043c740699dde2912032c0fd0b91016e09b80fb15d9014629e882c808b07fc2d8837f0bf100ee29e803a808314d4415403b9f5620ba01cc5d50e72148200ec029003a0802015d20517e1004e0158012806b0b046f8402b807200544f4802b006900e65a9801513d235545a68ef30baa14bc5a740358a762d32015ca6303e2004e4c683571215004690081b8801b175423d4001801a00d465381930002051c2729004801b003401a8ca7007605f4614400d99d200d4653801119d600346318013007233b40158d7517ba411401880cd011500ae01c8ced006a329c26d802b028601a2015c03919da00446758ce908962f74822802a807300d465384e5006a329c0c98001028e0712015c035194e0044675800d18c6004c01880cd0056019467386230dba11ac20f8423142230a201ac039006a00ec6148ce90082415c8224041802233ac1d68df3006a2c9c6764039806a33bc67684dd01a206240099038806b00d4673801119d600346318039185210948188627008233a201cc03519d200e482b8fcc807300e46778189002233ac04c84010fe1010601c801119d633bc226818900f2016c04c86328073027c0068c63006a339c01f801119d6004c01c8bdd19d23f340454039812e0004139826f04ea339466d8cf100fe384a01ac01119d633bc226818900f200346318013256a2f7401880c9006a31f40cb8039096e05bc718807d000209b405e845919e20a0413d833f19c900e667492b517ba00d463e819700fa03240068c63006200446758cef089a062403c801300021d9c718861b0c4209b43578659017a0ff40518459083e33c424082750b5e337201acbdd001a318c0088ceb145233ba016c0a707a9004601a8c290072329c0068c630076115c0088ce7007e004c016841f00822f747e68050806b00e46538cef031201142198ced0072329c0688013006a33ba060c5511ac9011601c8ca7008a33b4068801319de062401ac4dd035200d43294045807200b46534039807230a4022845708663022022c04519d902a625b841c808b00446738013006a186c9018bdd02a2011201ac011006a339a022c0391c9630a201cc011001a00e401d815108ae1394022866e80732f740068c630022339c01f8013007613947e680cb00a1004601c80111851026606480cf17ba025e1188cdc8117393403240898182406201dcced018e00346318037002602245ee803b19d6391479c403b802200ea044c097007733b46738ce90076) (ReplayFast.packedGroup 6 0x14f40ae8029214a01cc6288c5718aa04fc23384650b3e30ec8ee828320ba006c29a909f02c21f4a050c09d0aa60d5c0608d63005201cc22b8199014214c406f878481430d5c17a84810142122204ec3570052027429e82f50aa6030408a90151e5e172208ac553090e203a04ec53d022a02742a983570052059c8ee81e10b91059e1ab807102ba4294039816709ba070c2cf8173183d070e039813f095a308c843925882cf01cc61c8c4f0bda04fc3e8829f0f3904560bb8028813b00a40bb835701820272050c0ad202a427a04ec0730bce3122014c357014203041ab80a1013a1f9c12580bb00523d7204ec0a100e20d5c03a80730aa6027460e8bab1946059c0cc8c9f0a7a379c645859f0229027604e819900ea01cc2f38c188333115c21980db0905027604e80750bce325a0b3c07103310276050855306ae01c404e815d0a6e1f842e68198813b027429e81158986045204ec4dd08ca059c04e87d10f8a133480a87c882cf1e4c3ce9015099a1e5204ec07300ee02720aec07500e601dc0e240a180ea01dc60b8c8502ce02840e1815d190507163e587e901961e5c3f28f051da23b5a0aec07700ea2ea4038815d0331070e2198457098621a20aecc1700ea01dc0ae419980ea01dc3e587e91e3e032a050c07700ea321c03880a10fd21f8c2b585350f09028603a8077182e0d5c050815d1905059e03a8077190a157460b807106ae01d403b817d18ee059c26e8c830b5205c20b3c07500e601dc3e587e901961e5c8d78f050bb21a643c286770a623b5c3f2415d89ba05f463b407186ae01c403a8077002a059c89281990bf617dc75081c5190a070c22182cd02ba31dc7ae8c1700ea01dc2bb81711bce320c63f84dd0f961e5c14f87e4838b154446141c380ea01dc1808c808333059c1ab8199118615442fb419982ee01cc03b85fb240206641c081bf863230b20b3c16702ee01e403a85e71929059e2fd807300f201dc618876f02ce3ca20d7c07300ee0c6c61641678632310a09fc7cd0fe60d843dc41278b9e39e208ac07500f201dc3e687f30f721f742708f0481bf30ac62b851d18a502c62e78d58813b3b5c3399032811b0d1400a808d06a21dda046c351011a1db204dc0150f4e02341a587bc811b01d403b8ed480b702ec2a6404ba3061682012c2e31f2a20f40818a8280430d1415b805b00420b44025853d069e0092025c7730b6206bc273402580b6008429c82d10a6604e41a882b708ba16a423b847908fe00941168fab0a023024037801b1f5647fc04d88f1074a36442ac83f505e213ec02580de804b0adc02d8533004216a423b8479004a0d4411a8c09074a09845108868804b0b446a785570a060a4460483a480433eac09c835100b614f401282b9069e0adc04e808d0042005c04081e5040202c204ec3711f51023615b802500b604e41a8853d069e04d415c84b5032202342dc809d080604cc3a1409d9e2204e41a785e1094202b4122809d008e02c451091ac81632bd42d488fd024e226c45a81f1126d0276838872a811b14f415c834f096a0adc07f83d1022a15d424f808d013a06fc05880ad048a04fc3aa827f0d76226a058d1ff046a272c10791430b7102362ce841f011a23f48ff8933139609fc17085a9038609d47e7408d822a023456d402582720adc02d83510a7a14e425a80b10a660d3c0b380ad004a0f442ba9276804b059c09c805b0a7a14e425a82b7016214cc1a784a1015602b409c8025033749bc11a4025815604e491b8025026d059e09c805b0a7a0d4429c84b5056e02c4299834f0ee61ed40b384a10336360c7038e52833704e41d2819b1c3e04dc11a8025246d059e29c82b7051a0f441d28575180102c617880e101ba3da46e183a480b70d440eb81390a7a0a2c02d816703b202c40ee84a10a7214cc0ee8af91c0e055c1248d83056e04d40e28ecd01ca0a24201918f08760e742c9830c85130cb414441d98946059e09c853d0516016c0ee816703b204e425a84e5204e23f20ecc19d07c5059e29985390a7a0adc09c8f5f254a172c4888fe50baa177c39d87071f1e059c1a984b483af0d4429e853911e204e4145805b03ba075c27284a309f6409a0ebc13906a2016c703853d051607742998539056e12d41a781d7046a36e410a41d7894217840ec81d70b9107760ee828d8a6614e415b834f06a20f442ba8235042a02ec1498e071c86386c60441dd8a6614e415b834f06a20f441848575046a083c0ee85c8822b005c453405b851614cc29c82b7069e0e9409c805b06160c1c11a801d0229016e0cd805a851714f415b8139045a392c1a7828b074a0d446e68288851708b409c8e4b069e0374037801b049614f415b835105133eac4a2889b251e235a143c35103c73eac48340b58076369c0d940b383c604aa03fc07f010202cc05a8e94829f053c4ef4273a15635f2132c3b7113d098e2d7848084bf3e5401d425385f62032120c3c90a2a172211fc4f7076908f675191fa847302b4716422985ca417a02cc05924a108961e0857c840f3d542fd41ff802a057a0f1cda701950756115826a839f0a2414341cd914248f20e5c05305d9070e13f8de50ea906fe0a18981090a277a0dcc18908aa054a0d9c1b3107605e4252816f1fa220e20d9c53b02f106ae8fe8ef0834f14f43db4195802a0c920c6ceab0595))) (q (q (ReplayFast.packedGroup 6 0xa946a640a5813a1e7c75e409d813a2bfa050c467207502767d58b7d013a14ec5b9409d8142005404e89fc8143028443c84a50a762dcc00a89fd16960f0480385350dca23345bb40a19f562df204ec09d01422df204ec09d09622d2a050c9231aaa0d5c4d1409d813a00544fe409d95fe0f046bf81f113460d5c491406b9f7a1aec12a8cc880b30ecc2944037851e1544931400f8276030c01b81891e621d9c30e86210c4e18fc32c90310352028402c844d1b66043407785d104aa003a02cc0290182029c0c480c30ece188432c81a909ba136c30e86272062107c31f8f31006e383430d8cc1053602c4074805900d602741318d1280d708bc05a400f8ece187431381890186188432c81a920623cc401b8e0d0e96028406080a709ba136c20f863f0c36378434f805708820294267844d099636cc3188109021a3b5400780f101fa02c41b682f3029604fc104860b09d2045403580df1919052e02b8f31031200dc70687670c36187431f86272062030c310865903521374050844d1b66043407e84410182029c26d841f013a01ac689413f816a01ac08acfe3194102860c480c30ece188432c81a909ba02840a5816e816b323405a8ce281fb00a42e887330d9e1d446cb80c3006e095c14d80ef05ba099c08082c308520eec30040c18052062406187670c4219640d484dd0c3a189c818841f0c7e186c79880371c1a015c06082571d720a6c718826708a2132c31880ef1b66028426d8af31a8a413c64e40ef8212043407790ea8183062406187670c4219640d484dd09b618743139031083e0304579809c818300dc0c48e0d0ece187431f80b1045e03a40c480c30ece18743139031083e186c30f80c101fa11442268c8901be3fac68b40fd8052015c02c8f2d19b202d463f40e98052062406187670c4219640d4861b0c9200dc7068e5d243a0d7c2658e30818300a4798824f1b261d9c0c480c30c36030402c845101be3222060c0e908a20302074c1891e6200dc706819d01fe33041b180e9049e364c06f40e98106060463d830302961fda06fc19701f20a12060cce1191202d61818fe2814f00a40c487670c3a18fc01b8e0d0c3e015c22a81b9016a3302050c09d03121d9c30e863f1e6200dc70680a10536029c05ac28101630e4435692930ada0432053c24f0536030c01b80a7177a344c6b4827d04f2000467a8d8f0aa20b5a053c26d071a093c07385af05750286014809d0312030c3b386210cb206a430e86272062186c01b8e0d1e62015c718826708aa114426586311a5e107c1c6824f010634d464980e91fd6406c147880e813b062406187670c4219640d48bc10ece186c3248f31031200dc706824f033a028414d8cab013a35a2050c029018600dc0c48e3108a234c204ec27d06be09e414080011cba33ec69d8d8f03b6325c8ee854f0682172204dc1a30025023616085d10ea2365c85e846504d60edc38a814d1f1101e64068025804a0d44422402582ae00944438079110a14e440d801500764354440402580f2221400a803b004a055c40d8711053e096404e4025802a00ec2e8809b004a1d446cb808d016a0d2404d408d86ae03fc7808f5e804b01e44428025002a00ec2e880a70119026e40d8079110a005401d85d10a5e0844280408d8e961c647e9807680f3023400a803b0ba2218404d88870c1e1ca403c81790692206c76c816e813714cc280808d0a7221844408e3310a901e600a803b00f202847ca407989ea023443080150076174404d81e704d60edc0b782af00f102360ab808c8137005412f408d813606cc00a803b011a026c0d98025002a00ec0588f9503ce09ac1db80fc816313d400a803b07723bda050c1570e2101e629c8886804b00940bc8edd10190096012888100f2222400a803b014222ec05840a1802a00ec0508f788163004443f8015007612841db83cd02de2184260846107ea41ac21440a1864e009444080791112005401d8f5f01420d5c05888850e8e42ec76a40b186ae206c00a803b0ba218540b1855d0e5a221a050c079111200440128881002a00ec1ab881b1ece1ca429c88870d52354a012c015007600948c68157103500962838015007617442f4868b101a0d2c01283570e2101e603c809d82f2026e1a5880c80f3005401d815700f2221c29c808d8e223e5203cc81b002a00ec14f8e23144a1a8c3888d57234601de297850080eb00a424b8491091e1812039c40908ea1552014cfab005202343be81570ed601cc29e878700ea02c43c04075894a01ce3c5802981360234254802880e3040c0094029869601c4014831900ea01e40398c4302ee3252038c02900e201d403c80730706027403b87c10f560d9c050407780e200a404e838300ea01e403980770f620d74050cc9b02ee313203bc071005202741c1807906c22f1403a80771e3d027603a80790f661f443e587ad1c2a1a6c37784bd09821f22014c07300ee00a404e80a102ee30ca050c02902ee00a404e80a100e201cc03b80c1185e0e0c0d7904b1859030608a80c101bd04561b3836b0f65037e3d683610f5503060398077037d0286038807300ee05dc06080df185e06fc05040df80e601dc0df838281831f043e8807300ee30d46c68c2f06ba06fc3d8409d86ae027434940a18bda1f443e0835d0f610276014817706ae01c4060809d0142) (ReplayFast.packedGroup 6 0x63c46f81d706923d0c44741d7802a27e41a4899f03ae45945b741d79f56444a0b7cfab02de24820dfd2851b3a13d46f58fac831f06fc7d5818e837f12b440084a503ae06fc020853b068a246c7e88f7914fd075e00a88aa837f040c484418f869e0d140c78b7b150e06fc29c8b70837f268400a81d313f5063e4d0801513f6282c0c7874b037e1c645b882b916f214bc28081f3068a2a1a0dfc7511b2e07c493d8e190a020dbc54341bb802a27ec8b289a0831f063c2de41a19c6601020c7c4a9095a24642528015031e22ac02088bf1212059415f83c1228d063e0c184a50082218c29a8b7f0a7621cc43a822510e1060e04e816f81d2059629d891a81a7034c0d084e2829709c46f24143802641f4095414181c211647db4109953a2a6c2b08a9881ef107c81840778416250a020c18300ee03dc020810915d61cdc256816e81ef01dc00a80410a6a2762020c15701ee050c0dd818f00820c3c4c14041828606fc3c8818f02ca173403b860f0e661ca43ae81d70a7a213c02085630b4641fc45882a302820da46ea814a83af1734307868f1df506fe0a1830f031f059400a81bb13c2253c8b6872900ee14f4809884e82cb06ec03b81d7069a05944f085d9030618444e880f7028613ac191916d0e661c4c394870b17f6273c6fe889f03ce0edc29e884f0ac6391c2d184fd08ba0a641018351220208d20c1c4a500ed059603b84ad03ae01dc1a6816f037e060c42781dd0f2206ec4c185d10ac617643a88dbd22da3e242f787090e52063c27e85a304fa05920eec077061e060a0ebc96f01ee050c00a830f138906ee3cf8076808313ac2b185d90376303c28f8447008106ee22284510915053e14f9110821314d403b40f78a7601de7d58f4f11fa0d5c03b40298ba2465c014407780ee050c4c081f101ed01de47e835713023e040eb884f01ee079c03b8aab05b6042458d852303b629d207bc8fd1f2a077203bc8fd03ba01dc59181bb0a5e140407b8b1b1f2a079c0a741e59dee0f3450d81f881ef23f41ab89810ba2075c427823b01ed053e03b8b231f020c9c0a78a7103761f540acc4f504d60f242e4414f9f02075c42788fd06ae26049488aaa80ef23f416d81d71f022aac42785eb06ae26040ac8e23144a1a8c0f8814f1aae050c7b9807683bb0d2c53a41db8ba21ccc38f81f300ed075e47e834b1e6e00544ef8539028607c447941c183ae06ec0098fab16b6070429e8b5883af3eac2548b5a838300541f28e66821f3eac4a24091821e154404841bd89d613bc5c7406980d2295206ec0dd0b060e742fc40dd81ba0e7c2fd41b79726057c54d91990b2d047610288b481bb047406e8015036e3eac03c80210a7d03760db811d0a7a06ec0de8481094a0f544e580dd03ca08f20dec34503820b443b9823c836f12b40de811d1f56005411e834f0f521fac92f8a6283372a440f889c2823b066c08e85f6833714ec15c8fab03ae02b405582b501ba06dc072819b139623f20cdc5170335075e942823c80d73ef40358771186d071683985750005056e1bb85fb073a11ca084c26b053e16741c681c503ae1cb43078f130aba1a94778852f0a02158c1d78b23021216241ad801102b5075e2e889de838b09ac1db81d7038a076c2db85d113ca118c6a987290d2e1b348a583f5116a3a1411b91ab0696270a0edc1d7038a1cb40ecc56300ed075e27a801503ae3bdc0ec41d7802a075c0ecd08121a1075e14f809f03ae1cb4789855d1a963bc40088f4306b6056a0ebc01504d60edc27a9285049e17444f284631aa61ca4366914b07ea1f6440341c5853e07145a191a10ba228641aa894c838b09ac1db84f51dee2d9c2e7872d0aba405473f41c3a34e394a022c5af0b5201120dfc3230041051e0e18039807214d455c4039838600e429d8ab6807300544e380391f462af201cc039157e43640df8abb0b9a2a842548146807300e455041418bb2158c275870b0e2e1c143f78520807306fc55d856309d617343e38015028205d44e38d11031e07142548abd0bca00e457190e50e8209f43098165221d07160df81471575070e7d58abc837f14cc55c853d142a2af20dccd7b0b862f2a0d7c0130256032c08182a8813f0f2c04f4197922a17dc2ae85fb06b6065c55e81af0aee371c5b241af957a00544f89081049e06bc5ad85391f6506be5b184ed06962a0c540867c832f0d4448a41479f72004a014c029028d05e60148dda82cf00a417f41538052054a0b2c029244d058e0148f5882c300a4300415d805218ca0a6c0290d89052e0148638827f00a4303411580523722086cd290a2e3342084c391155503f6935850081e312b40b240ef83e2436a074c5eb0a7a00d206fc035018314ec5b74035806a12940608b46806b00d425280c10952004c06f84ad10c5037e8ad80a481833f4405240b58a6a27d201ac4a5018203a40528015006a2acc4e48971078207c4808870d0e1e1b9c345801513922acc16e85c3092d00d600a80b513ce262c29a8345168a00d453f40b5814a027400a8fd7095a037c05a80a501de3c5206fc0a5013a3f5c06f40ef814a02747eb81f109522662074cac706a2247a060c0c1069e2b1a060c4a501820d3c0528ab3078214d4562900d0e1a1b9c25690071085037e254886e8183029404e801513ce3f5c05ac4a9025502c6160810a814f)) (q (ReplayFast.packedGroup 6 0xa32174d10705190846108828c85cb0bbc178825f25360bea170c31903e20c6a164c3f902290a5629c8c5f016109262308040843714e4058420ba18a043a0d6c0b106e243120b5c3290e6e0c62087c157021e0104164821b05d606b4172820b049205ac170834b08ce0a541b0915e835b0b2400a839f035905ae251810f06ae0b2417485cf02d60d2c14a416b8416086c175874b1c1609241b08d69002a05ac0d6439f8a720e768b280b0872714bc1c740b19f5602c2069cfab01a503f67d580fc81233eac04841099f5604220dbcfab036d01a67d5806883373eac0cd411d9f5604720cbcfab032d076e7d581da80f33eac03c40659f560192028cfab00a103ae7d580ea81333eac04c40d59f560352129cfab04a5025e7d5809687233eac3fc438f9f5614021c4cfab0d7d0e067d5863a86ff3eac6d2437d9f56466202acfab00a90dde7d5858886e33eac346436f9f562a021b4cfab0d550d9e7d592a886ab3eac8e143539f5647021a0cfab0f510cfe7d587a4867b3eac3d7433b9f561e6219ccfab0f9d0cde7d58a64865b3eac565432b9f562b5a194cfab16590c967d58a3e86373eac4c443199f562792188cfab15610c367d58b4086133eac3eb43039f5624b2180cfab12910bfe7d5889a85f73eac4e642f19f56270a177cfab13750bb67d589f085d73eac56a42e99f562d8a172cfab173d0b867d58b8685bb3eac51642d79f56290216acfab13290b467d589b4859f3eac4d342cb9f5625ca164cfab13610b1e7d589b685873eac3cd42b79f562e22158cfab14910abe7d58ad885533eac5d142a59f562d0a151cfab15390a767d58a58852f3eac5b342959f562a62149cfab14f90a467d5896a851f3eac54d428d9f56288a145cfab15050a267d587be85033eac3dd427f9f56286213ecfab12bd099e7d58a5684c73eac47442619f56235a12fcfab12b109267d58ba0845f3eac46342259f562d9210dc351021d08467d582bf1cea02c2107d0bb0049082e7d589451f56055c4d8835115aa00540d6834b15320b0487581f101623eac00a81ad0ba20d5c29c89b121a22e7a102cfab136a26c42b089b6814b3eac50c80a502bd080e20283b48297052c00041bf852e06fa01cc4651dd200e20ebceef004906f6264802483770fd40bac4c1004903de14e921281d33f4402040df877a0102058c93701ee037c49b834b01620e342df8a910ba205d449b40b181620d2c49b40b1926e055c0748eaf1522005450490ab171e0d5c4d580e9016214cc0de850082eb0b046b48f951e42382c195825106ae26aa0b5d1e51f29059630785e91f2a1a9434e88dc81d326ac5c9893706a203a208ac4c3004903de1a88acc81d32b3400a8a0921560a7c7a1835b0bf215748b440df802a282206bcd2b1a4e12e464840399e06135c2d3845504ea00e2008c0110049034e54d80cb14ca25ac14f81f10d4e44ba048c015036e026406b855f22ca2e3a039c3cd252e086c03981e5078e103482482ef05ea024460640c19c4609448d540959d260a5c4bb82d50129027605d816a80733c0c94c80d30312045201ac62701ed0096012853b008206ec04e8ac3004a030401c80350696297c1ab897106aa08144e440c1894a009205ac9cb008102861e583d32371027600a80a1013a037c4f9409d802a028401280e9013a14f44fc80c10ac602d2060c0a1004a02d401280e9013a17342ec80c1040619ec27e40c1814203044dc80250a7a27e418c80e9013a075c050835b06c205920b1d02d0cc6058a0b2d067137d030600a80a1041e27e401280e9013a082c4a8836722fd02962b081ac814302948b280a0814b037c105899b014a08444ce820f133e010401a817506c20592052c025013a03a4050c0df006a02841ab899a81431744050809d014a030414f80df16d208445b685d90ac617a47b685ef0d5a45e2108c5350049037e29d80248183083c0608024814b12a401240a1804a12a4012853b041e17ac06f829f014a2da405084ad10e1083e29e802482cb0d2c4b3415d8c4e0572012cfab02ae00544fd8025166205945b889a103e243ac2e081d90c1107762e687511f8e18220ecc3bf00810596105853916f60094598818f134214e45bd803506a22b2414f8165013a077454387311aa5059600a89a10a722dec0dd8ac9053e009459885eb014a118c5058f12804b00940b241bb86a200d2012c03503762dc41ab89a1004a0774543835115920a7c1b081d907c106ee01a83570375082e1ab8034841313a415840fd8aba158c07e402583ba00940b2c20916f500960b2802516e200548b289fa804b082c5b58a87004a00544fd80a50fbe00d41ab83cd06a2086c4d085191592079c8918a971c31082e2518025806a00544fd820b004a1cdc5a4420b895602945b5820916f6119c04e8015141600d41ab8351134245045644209806a0d5c00a89fb134214cc29c8501061e2dc2102c3c1137907761a58034831f118c0204183a34201020b7c3c1008100d62de853d123e063c46f8015115600d4468816f06c2060c49085350a76247448d81d782ea01020c1cef502df060c7d1892082cb055c4d0403582de22fc01a8f45124100d60b788bf002a22ac0c788df123e00a401a816482df063c7d5816f013a075c49088df03ba0d244478849123a158c6dd816483bb0d6c00a88ab0ba2) (ReplayFast.packedGroup 6 0x76420882e104be087420442e1a0460b82208c2cf204604aa207c3191ef20a4a1efc35102150efe20c838e80430c4c010410b807208240ab810b063b03fc12f82e19ef20a42139cdab08220b3a104c34b0a5642ac104815706960bfa104d18b016100e625282090072042e085852a8073082425284a1076e128c1a58039016204ac4de80ca8073129401c80450162082425083b7094e01e410e8ee3231e0d448c6834b076e02c41a0827f05e246e417d81a3239a1a942e48707202d095e0d188ea843b0114855810b04fe0c6412487330eb21b3c26681bb085108262528157041200e425182cf094e01e4855834b0bd21ab413986e304390826252815705fd00e618e84a302ae02c425384a1002a01e41db825704be0b0c19d82cf05fe0d2c14886f722da1bf4394803905c23b8c8c791b90412172212bc4a1076e128c18e801502ae042c095835904ae0d2c295425781621734178835506323c6487382571afd0c760ab80b105a2005420741d383a602c217bc011063a13d413580ad015e0bdc57a855b204a07dc895435586aa17340af825f04fe0b944f182fa86ab097c193806d083a097c2e690d102bd056e12f832700da057c1a08355210217dc2ae872d02b60bea1aac25f064e128c036432f82ae097c13f874b1c16107c1df8539083602c4295834b08460bc4087835522fa10b419783f507bd108e29c834b05e202c4399870b0e96382c6ab835105f605442844421952602c220dc41b083b081417d441b8a560d841a582f08833227c058441781be43d2209c2511ad110461969033056d103620680b0881f46340af440da2da1ca48b2815f05f60f2c6a9440b8ac60e3a204c5cd231a057c17d83cb224d101600a82fa8807453c03c4401816214bc1c7818f1c8d0de61bc838e82f7133425d817b0be60fd42a143ff891a0fc21f9c3771e250fc60cb82d487df0a5c0a3822500520b5a1f6c52f06d10c5622d831487d712041bb83c3878634da03bc07712750fa61688f9d02bd0f8e15482af06ce3d0a1efc15503790f66297805087af09fc177836b05e1096600a852a840b12a41a88015077a0d1408e40a5814a08140f8825885fb34b41d48d3485130a2417e43cf979e0ea463643bd89520054251835107790f2e0af818f0631096608780a5040a096408443c9804201e21e3cc451a1e095c66843c5845208ba1e1cd390972325a1c8c391058d0f0618c916506350efe18c853903b202c21dec4ab09f5053e052814e877715748ba85fc859b0b3456f404187e201021dcc3f300810ed61f480408767117c02043ab88d201021d4c3eb00810e8e1f68040870b0fbc020406180c2010202fc05f00810d662338040862b12dc20c42f9896e0e12012c40f00490bae20580248387421c0e141cd89520732173c4f50cd5008600a8020838307045ae42898a0e0be2062c4cd03ad01b6062828902be42ac84083cd09ea3bdc172911505f608ac036428982be04ac123ce67008103160af82f1021e091c2ae855f014a0e3c1448ec30bf20bbc1ad82c523b6382c062874a8513091c0af810f0abe0e3c095815f05f60a7c0208467018a3c4a123c24f06fe043c0af812b0082119c7c485a10b6a0b9c3944099849e0dfc087815f0632128c0958465048e009404c869300f212045dc8cfb1eda0c5417d424782be358438d87290b4a0a7c7ee82fa829f09fc08782f1048e0bbc1bf810f05e2053c087837f0a5e0a22062c52f215502662a0869302be04ac178837f0a560264062855d1d860bec14f81a3072e1a948b682958a5e02c2062cf7f01623df415e80c50b6a1d2c77f8e0b11d9031685d8f868133057c2a0838f013218645dd80c51fd22ecc1a8829f05f5053e2a080a504fe057c1c785910bb218645e1814f06260bea139c04506a2025a132c045058e3aa410ec351059506362e8852a82174634058408b83e236ec2ae926b046e35340538b510ce9011629e8533071e14e4058804502de227a022c533071e14e4058827304ca0d6410e810b002a0d04022808b1b6e0632139c08b06b2087408582eb0a7202c4299838f002a0a5442f81f1008a0a4416a827301fe05fc6d3843f0d120edc46642738a7202c4299838f0a96005429c8272852b14cc14a838e86b30bac29c80b1002a14cc1c78359061f0c64187831a86b314e4058853303420e3a175c357011508761a5808b802a022c29e852a811714e40ab821d02160bac045853d01620d6427581a1063603bc19243a184520ac21acc5330a7a0e3a175c53d05d50cce44a8931115e459c49d42eb8a720bac1db80b11d5e082a175c5f7002a08740858577066615742bb85a9021e009429c84390162078c0ec8dce85133dfc058421d82ae0a2410e85ab05d60d1429c80150a7a0c4c08d80210afe01e2175c157002a3e941ac421d82ae00542fc8ec304390a260ab80150ef6191c1ac42118bce32c208dc015021e02c4161828902360d02085c53d02163abc087410b8422042c174c01505cb0d44295421185ca14e40588211023707c470c86890d061c7c70582c102350b960ab810b04370d4417f410b82ae086c29c80b105ca0b040858e7504f9042e10d82e5002a14e485581570a660e3c08580eb0bba0b046cc410b8582005485584ef02150b9600a85392156055c172421b82ae0054178829105d2086a15fc2c1057e)))) (q (q (q (ReplayFast.packedGroup 6 0x540038021069e006c22e80b1000a0d1486e855d0a660e3c0068c5f00e60d442e68dbd1eb5008600a80210696128c252800701620014299838f09d600e42dd84a080731af40244021800a12940ca8007008a00542ce801b01620d9c1c18ccb02ae01442518195004200e47258231044630f40a58d0680732f941d18d1a80430764124812b04520b3a00dc015094e006c0208039004200142528195000e02c425181570ec6094c0598ca48037129401c80410036008400380b1000a11e425381c7032a094c65281570165010601c8041094203fc252800701620d3c1a2831d090a14aa020c039076e001c252834f016202cc6bf403986a2006c77184a7004200e431b83e68073001425384a5032a001c010801b02ae3b8c01c8079069602c402084a305ea1d8c0368ca517b604ec7308c60808302c41b38383199614fc028837d008208d407382991d760aec691828324d60292020cd630e42013c67b403980f20d2c2ce804508fa01bc1a8819506ce0e0c6658be50b5e16a40308d07046a348c2998d63071e33dc1288f3b0142381200dc02109461204252800702ae02c400d81d9078100862538041002a12940038005004200e40558059013e055c2528007016202ce17f81f10a55027e05883450732335c53183d680b3010400a80ab094a001401c8021000e02c40228157016617e41a28059044214fc4568979013d02ce0208021073200e2055c04106a2008204fc10f198e0dfc15f8fc880e70144058839103e2066c1b5827e8073010401083510071013e087872706a500e60278041002a0084668803902ae129400380b1063a07c41724059894a001c05884a302ae016417f404f894a010400380b109420edc1058021094a01cc2528079000a013c1e482d2807301041a28021894a0054002819519a200841a584a3007100862518005094a06540108007016201e40ab806d80b20b3c16580eb025d016602281f100d9010600a84a3008203fc02c409182560e841674059800e016478884a5069600142508e7705b20edc05890c5077e25dc0874041800e129402c834b02ae02c42e680050122104404f90c5077e0b8428d82ef04be0bc4162916d0bd21cd478c87591afe1b0434e86d104aa010421486b90661027e192831904520c6a048c007094a01641a580b103b2103a02cc4a5000e055c058800503c60bfc0ec83c50a55006e29983be800f129400d84a31e0214e41bb8481000a128425385170a2201e4003819502ae013c72586f104620f1c65a82cf03460b2a003c3510036129c2528005012212842518f010a721444944852f071e0d348ea85c9068a03ec08a82d9050a3d8c05b80ab017247ec7ad800700b10246252801b094e01e425085110a2e128c780853906ee1204002804f00e7392c118834f078e0bfa027cc7117da172409d80fb0ec9006e29c84a70036013c6c385130b91013e03992970036013c00281211d2e0d2c0f292870b9101ce252807309460ddc240801b012208b403d40918456006a039c517003501260ca81c704a632bc65883b5075200e42928bd2807306540e38253196900861c183671a3d006e00d834b000a006c25380f323aa398c7308347016e0f4409283d304d63c24727401b800a1dcc0ab809f00360f340888f2504d647547308dc501723d7421e401b813e006c25384a5000a475473080b90946045456f853907d5006e00a800501fe129408b84a50239001601c853b094e00e400d83cd00e601e40028157040a0c4c010834500863fdc1bb8cfb071207da00dc01b0092005456d84a080e7001415c803880930d4400240438b8a0784125401b8072001402182b90035010e1a280048037055c048810f094600e41e9801b000a092c039804f0092010c88184f3087a1434189838f07ea0ad40728a7700d60d6c1ba80a19ba20b1a021c4a30072010c1e9800509020ddc189807a80e701cc01c40918a7200e202cc10f03c60c0c16490f6800b00e400a8157000a128c25380910092047c050845d23d20162050c2530a7206342f486ad04e5024601c800500e70f4c25040058072129c00284a300e6469425080a10bc61722039c039002a129c00284a31e02094c29c818d03c60c0c8bd830080b314e41bb40058266129c01c801502ae049429c8059252e3c941e6834b1d2e128c03991d703f214bc113822b040608fc175800502fe47a2002c48905ea036c05682f90b2a3a1c2fb836919fa344c64c8d23000a312203dc07b1a5101ce01c84a3037e01ca02cc0390a720164942824303fa079c25181d505ce12041bb810d00f72fb41d48d3080b3129c00a8125069600e429c80ff0946055c2538079002a103c240837700b20bec095837f02be068c3498bb922f501662e88f790bd20a440658337051e1ab48b94039802a129425180b1007203fc104810b0226047c10e807b021e13b40ab83df094e01e402c8091215604ac17882fb04ae09fa048cf9d059e0b2c1489155058d01ee0ab911f1f5a01ec1618341076e408a02cc21d07be00e4085811f0226129c1048157008a016488f8f7b1f5901660228079215602c407f810f09da046c02c838f012206dc059854701a60dfa059c71d0e36365c3948409016501661098dad023e25548db919318060162204c3590b41034e7bc80d2843b055c10480b1007203fc1ef84a3081e) (ReplayFast.packedGroup 6 0x15419b828f010a0a3404885d105b60d5c1488095021e183c8768729033614bc89d838e812b0a4404a808b81160a5204ac29100da04e414682810ba20e3c30792930e5a3c4c352836306ca15941ac83ab02f20e5a048c29f06ae0a42042c337051a00a4151406f80de0d2c03cc01505e101be00a806e80eb176c3a58dbd1c1615742b08ad31146043a037c15705f60bbc02a815f21020d747a1825e80ab0054042809900aa01bc295834b008a055c12f827f2102183c35282f102560d8439a86e705da0cfc4758e23019e067c14d85390162108478b8495099e00f40f5807480df026400a908102ae02541938f670e9617a43528e0b0d1601e403782fe80f3026400a809502ae0214840874b1c163d9c35282c1008a3e5403c829701820b5203cd0811f2a14e405881ed1ef2040401e874b1c160b0402290f51ede39d424782c70676099409f88eb0c9a487202ac07900aa01e400a82ed0a7202c404290fa80f3026400a908101420084052831908f2011413f82f10a561e840488078814b011419740a18d0e14e40588045012a028470c8f5b03e20d5c16340a18132025400a90810a7202c426d859d1b4e386408181f10bd20b04356869d239a388c75491ab019e061413782a70d0206a204ac53901620214050834b06ae0a4429c8094814302140ee826103e20d2417f4099802a42042f4868b0a7202c40108337002a0bec70c826303e2023204ad0fb016102361ab82ca810b0054046834b010a0a2c176835705aa14e40e9409191d6095c0ce84e7025501be0228f5b04c201bc16080c0811b1a14042c53902de02c2037ce1904c101b603c873700d90046008834f00de0ba4008406f80220a1c0488015000a42043a58e0b002201bc34282ff1f8a3d0403c8321010a043c06e823d14b60d6c9048155082e0452042c0911f421ada037c35100230014008406d832e01560ab82d480230054008908100aa01b418c82ed082e037c0dd871480db01b408781ad01220054840801109b617ac02a804506ee01b4087806f010a1a140ed835705a902163a58e0b0e661b3c20b80df22f63ed478b8715085e0624061810507ea0fdc26c86f3037a189c0aa926d010901be840832901061ccc309824d072501b604882c10022136c0228377002a42043a88d970e66184c02a806d02d60ca46bd8e1900f203fc0f181e7010601bc0d5408381620dc4747406f81220c9c1358f0f02620512036c01100aa02440468011008a0054840805506e21c547ec853e80ab0054048804502be17443a58e0b00aa04540aa8fa124110156022830d000a105c11240118122011400a8055061a057c15b8011000a0894255806f01be258a02ac0830142043c02a8011012a02c4036835703c502561ab81e306ae043c1c9801107f200547e9871f07ba14aa02ac015025602840878045012a43140028054812b1744058852f071e157c05540838142043c0488015014a020c09582cf0166076c05840838122043c04c80b906360f747bc86cf000a03fc00883f90ba200541ff80d505fe12fc0da81550302020c04a40b9813200440878091047617441ee8f671daa1adc2f486770e3e1a941ad868b230635842a4830906220fec1af8ed7206648a43a44099802a0bec008810f06320fe4048832706fe097c022869505de1e2446180b921022edc04c83152306380482640b987763bfa052c0a1014a0054087821b05ca024411d83bd0022369c429868906b61c7c2fc855d1ac20a1a059c12b14d20b3a055c3771f1102860ab80a1040a02961a883028143028400a804505f6097c14f83cb1e26001484040a181420cb4167829f0ba201141f940a18142029418840a1814202ac14f92850ba202441938f9524ce079c03982f7064902ae18d80a5a1b20f74309818f0b41028600a80b11aee0e3c0d0830e813f417c058409182ae001c0484095831e10aa048c261002a0bc42e8815705220114147835121a20cda039c29f030501be081807880db0fe46e9405987861f6c1d1804f9a66324c25c8d2e8097120420f86df01ce02ec15d824f03bd01261da838517d101061e78c6a8043055c003c34b000d006e00a82ec800f001c12c82ff073e0c02003c25905b6001400382ff0036065c09884fb0371006e003825905b6006c01082590f860bfc12c800503ce07c4058826b076e430c342402185fe001c2ce825905b6174408787511b2e006c86580b107da17443e1860f0e524434285401b800a04c427d400784b20d140038f5b045e00a4131400785fe09641a2800704c60c0c14f85d10e664a4c309835b06b2012a006c1f10529001e2fd835b0ba2001c13e8f4305b9001e2fd835b0ba2001c7a182fe800f00140a384ab080500160ab8015000a001c6bc85e0800b055c252801b001a00540028205004200e61688359059d00860038015094a006c0068005040a0e74095835902bd00162538157000a129400380210162003400d80390946065404881c704a60d641be8ca480731294003800d0042006c05880050696128c048835906fa057c37b828e8043003400d84a5000e02c400283b709460ddc25080ff00423b8c0ab8039008213b4275810f012a0e3a020c3e906b20b3c09580ef056100e61db801b094a00841a58005094e06541da83670706346a010c005094a129c25084a30091003625384a5008a)) (q (ReplayFast.packedGroup 6 0x1424e8351020d01c65e783a318d901a60038015095a12a4002853b0a7a14d4191807100e60d44094806905ea01e407a4069800e12b400a8005095203c429d853d064601c41a88129025614d40398075055a01e407a8c730902166463a8069116d01e60038005002a14ec1f285350a7a12b43704075800e005429d853d0a6a0c8c03984ad000a01d40ce84e30dfa1bfc322813d06a2294a03ac007064614d429e853b002a00141a783a525420d441a28e1f046a079c38181cb026e010418388cb1fca4a94096810680e7001c25484ad000a3f7464785f723aa04dc07d877f0b922bb403d8ea1009f3a8c0274071800e0c8c1118001095a08b41188e4b071a01bc0328c4480df001c2568e4b0a7a12a431b806d81c21432034c0c50a4d01966688def1a1d0156038812a80a324d445989bd11a9013e89084808037006c06b403d802a071c2c3812918b500e644184cd10f500860a3809b0ffd006e3ed83a9009d004629a8006801b14f4003c00502ae006c01c859d002a0034008815b000e0bc2006c01502ae001c006801b007216740588157000e0bc41768355010500360ab801500360bc412f80390b3a053c13f9081001a0ae417785db06d61d2c6de8e0b1e7e03f200dc00d0042006c01e834f052100f61a2800c8043093c003801b0042098200dc5d10582006c2f4868b05be008400683bd0605006e01080511eb6006c0288039064e00842e8800d05fe01547ca81f101620d6415c803c80ab00e401085d1045e0dac03a40518ba2091c01c403d8a5e00e42ce838f06d2391c1c04039807214e401e800d069e005405882ed22ca0b5201ec0390a72019201cc30100430d44006401b869e003600a800d00420c7a006c00d0022006c1578051052e0a941ab82c71e36184c01c401b802a00f400d834b00a2420402a810f00d2055c14882d504be0b042b68f1b1af6183c7ca86ad0d3a1c2c082875d02a23ebc037406980360034034405580a2420400d800d00aa01a61ab831a80ab15840c78f88807b023400dc24f000e006c0a3800d0622173c0288405066e3e540f8840080370d2c028801b001a0a7c9498361052617440394039831e354a00dc34b00a201e400d82171a410036028803900d200548408157001a0bec13f89e304bd003603480550072003403f806d007a3e540f3815880df0b2c07b8df9235501b60348157001a00e4058806d03e20b5416382cb1ece0f74790875d0e16382c0a8816f0a1101b67ca8068801b055c087801500d200e41a58051007a0bcc02a806d0476053c160806f00fa0abc00680a680fb01f4276829480fb01a40288561002a08ec03e406f8582043c11d838f06d213bc0f981a51f0e1c7438d8d970e121ca470c81e90b46168489d82a107660abc6eb8c1280db043c028806900720b1c165801504be143c1a5809703761512034c01506960a2c01c805500a20d5c148806906960424119833680d30d2c148834b066e0bc404585cf05460e3c2b1872c80730d2c028803d05e600e419b8357002a0bc40368139051642042f58291053e0a04178841f0c1e3d0c35287292066061c034819b0a5e0e3c4588d5301a20d641d9817880d3061c39986770f86356c12e810504f2030c043836d0d3e189201cc05500720d5c00a815a80733e5401c835707e100e601e801521020d5c0f380510e961c6401c8339059607c4058852f071e07cc0ac810e80730054840805121a2014400a90810c1e1a9407b8f79020a01541ab806d0072019607480b080731d2c705860f0e52141c297838f095600e47d0824d1bf23a02028c05500a200540af82a900da04c401e405180aa07fc02a832b0bd608941a5828f00ca0a3c1608357024e46ac7ca82d10b9e104a01ec34b00de015401e83ef007a0d9c02a808500de0d5c048806900a2099a034c05500de0afc042803d06ce0d5c04885d1012a0a7413e829f1eca043c3a8860f0e961ccc7a083951b2e1d743758e0b0cee468c8f1838f030a026420f806907b205ec57382e28133021402a806f05b60afc01e836706ae024404a829d0ba209f47b2874b1c16478c0aa91ab046e183c3ae91a3071e043c08a840d1d0a1614166409586ce02442e8802907c60b1a048c5d106560b7415780758bb601d42058dbc807b02140378055007a099c195835700a30b442e88164807b0214037803d028e0b5c1ae835705aa0a7c34a8b91046e0dbc05892170aba0f8201ec03d011a01bc01e82dd0ba217a4345809f007a02140378051021e004404881e704d60edc87a81d6812301bc7ca808480a317443a5871906ae0b2c0f9838f21aa0a5201ec06f0ba2021439986770e961c6415f8091091a00f40ab80511f860e3c29780b102de4312028c27d0476353412781f30726014201ec48d00de174439986770e96382c30787290022107c087803d067a025411b8ed51d02062c1af809906ae09f414f81ef04b6354c39680c7010e11240ae40999a9a0d5c13e40959f2a17440ab827d00a23e1490b403d821e17442f4868b0e96382c30786a506ba43b46a88f9901ee3d0c01e82371bf249a41bc409180de174404285e90d161d2c7058011012201a41ae8e7b21da35447cc8d691b4248743278f2a812302140378095071e0a5403780850ba2055c33c8090812b17443a5871903e60d5c048c27d01d6083c73d408580de) (ReplayFast.packedGroup 6 0xf5421b8c6d001e3102004c07d002604d4045400780261cf40998d3300ae017403e8005002a00a405a8007019a1af494f83d501020024636841f1882003c658805f007605cc6858087192609d40fd401f802604cc699805d00fa001400a801f016a001c35e929f01020024912845b18da31046678157001e00dc6588cf9015600ec0e8859b1a161504509401f88b216a43504007802604cc699805d00fa001400a8029016a1af46368135003e0d2c02f8007028501e661f83a91881016e20f805d075230fc93e8d2701220ff40bb92568087110439e848901b63122013c013069600d4021805b0911007e03c82f902e9006e02f8015254a02b200cc3590ac600a405482390b3232e2009c00d00ea01f48ea8073000a004c00a8011012a04dc730801f0032009c07d877f016a08e405384810b9236540eb801b08663a842a98181013a17dc37c8342812b004403a807d23aa01cc0028013016e0bd405a929f042a045402c80c3017101e602c81bc802705248ea8015012a392c002807300f2060401e80b100520d6400940b185ea35b400c80b08027005409580131006453c46040c5816a029c03b40ad815a316a061c157013503060a085f6817726441ab890e809f0114027848080c3039c030403d802a001403e803c817300143bf83af244a13e411a40b3802a06ba058c07d026d001e26e80b10746001a010c4890dbe1b0a00ec01d0041012e00e804a800f084400340b1a11e001a056c01d248502ae00e90868153007408c40a7803a1d8a052c1a7000d028600e858a813f00740e4409d803a0c7a04dc01d20b9026600e8804812f00747134093803a428a045c01d1c11022600e88e080f700740a34065803a0e1a030c01d0575017e00e81c6809b007474140478bce001a01dc01d01c6070a01ac1b1087d00a600384ad003a001c01a80290952071a014c0070a76011c05a822d003a001c668804700be00146948289012614f401a80150076392c0e68223046231140008d0f078e09c460a8def205a2064014881c808f00d4002806118e21bc45f68031000e1bc45f6805f0a760f5420f817d0112311201ac0070952001c65a800500c231c400a805f006a1ffc0238d2902de14ec7f24047876e001c00e853b0a6a201444f9242806b32d4030801500be00ec03283b7006a01747258047188a06044ba81551a1e08b41dc8cd106961b043a9920b036500d60328cb5000a0184638805f17da01346228007019200c429d806307aa00d430e404d80ca32d45f680c9000a005403d8cd106ae001c29d804d00c231c40188057000a017c1ea83db06960e9c2b88cfb00c605dc0e8861b192e03b40b0407b8a2e0d5c94f907280cb0014694807b000e017c725843f0a760a22030c0ff002a017c01d808f016a392c1168231188a088c6688d0f0002305489887ee80bf001c00e8097196a064c09c84a9210e469c7668c450392343c002808b00ca2fb402f806100f60edc03a83d5083e0d2c1ab808703964964314862519a20f1c67d865d0cd2074479590c503e9025e00a806517da04ec63880a30169022e00e801500ca2fb409c81c7025232d409d8c7080cb001c00a808b196a04e404a8c71000a12a402a8e4b03463114111822d04620194000409581e6001491f408b800e12a403c40838446000203cc01d1b1101de00385e70422423c1d48cae80df0014003853b00262e0c0b780070a6a227c5c24069800e00742548858807b0074083803c803b001c191801c80a3014444c401d80fa001c1a2801d0a7614f40028351002a04a40378c7100d20d640454069800a01bc03980690372004a037c0070a7a0014039801101060d4403485d1002a050c95288cb020e0d64723406b876a31b200ec007003a13940068351095a3f9a00ec007003a001403984ad16fd0076039808306a2120400e806b1b820d3c1d286df013a001c29a8015000a14ec923877f253e141416c85c880d7001c240801d086210dc22e8083069e01bc36f83a500ee14b42888c0d1b9a01aa03bc3a5000a4a7c6c8807680df001c00a835109020074037834f05e610c421b82f508ba02ec2208459013a486c0b681bd0fb6403c035839b044e14d429d821f00020c5c13b82bd066622e469e8163242101ae003808306a201a42e880770a2e01ac44c889d1c8e14b444a4077876e0d4400a8005253e495403588931d1e223200ec48106a20074070848901760d3c091401d800e14d41a7848100ea025417a845d010610f42868457015a039c8858a5b07160074012804300ee08d4182820d217e172203bc34f01060d440f38219000201dc44b88931132424444e4077a03637b403b851d0c1a24f200ec08307160d3c00a809700f200740544079869e020c1a88015032215d403c8040812f020c70f8234812b0bd41a8817102da024600d81bc811b333c66683a917b5022e0038069002a001446a893512260b04256816f020e3e2a041c00700ea00141a2804506a201a400a84ad0116235449a8913020e0b04041408b81160d6403485d11cb1022e003853b0a6a01a4254834501960b041a88927124a37c41a78890809f00940274085a24a43d40ba408382de3e2a03fc0f905f101f6256800680eb14ec00340738952001a034c007002a12a4095806906b20014256853b0a7a14d450389ef141a05bc2758e11002a))) (q (q (ReplayFast.packedGroup 5 0x6e00a80b5082a145c029929f16520802007c07d0026000c002801502663cd2001c00700062f6c5f48745001a01f40028015001e04a48a9808f016a031411c82f506960d5c12280610b3201945ef8be117e22f940678453030e4b6a00cc03d02861b1c1ac8bf1080e00a2007c00700062f3c5ed807d000a005403a801906960d5c00d800f043e358c5f08bdf04a2254c05d8103102d003e001800d00fa08d402680a10136008404f8097001d006e001800d000e006c11a80a10055006e003800317b62e94006807d000a005410f8be11ac62f7c128801b1032264c081895680370054002807d0036391c40e89970e6e256a00dc07d000a01241ac80b31029006603e80050031000e03e80051c9601d400183d50c6e00d200cc0190035000e03e8e4b0026088c0008005002a04cc91f823100ea000c006801d004e342c68483b500da00a2013c07d1c96001400982f3005a333c6668c27076a00fc3168029198a03840a0848106ae009a016c27100fa392c00982f3205a19843138e55188230fc1da8ff900520504624400380260bcc63380030eb6318200ec07d000a006c00c806918d6007404c4019801a00f403e8005002a3f9446581430d8e0d6400c82b3003b05bc00e400f800e2fbc60d8bf117ca17b4037400780ba01f400a80070062003c01480b5011e01c2007c013001a00bc019803100fa0054240800f086e3fb46138f7b04821af2007c05d00fa001400a8041011a01e403a915304d20712003c05d00fa001400a800707520e8c014800f006e04ec0168041025200141a580b303463c5c03d402d801200140098015005a10dc21881350266028c00f817518de31cc92b8c58803f004c00a8135014605d400f8180806f002402e807d000a004c00a8077005a10c40478cb318b604d402a8cb702ea133425c88cb18f2007e1a5807e801f001c1d18029001201740068481083e003c031861d0c4e007c03b8437010e308200fc013000e0ea41d1802900120034240800f00c6186c09986af0472166417a801f05fa34ac0c4805b02ce012c684401f800e0e8c0148009001a120400780630c3a189c30d841f00ae021c240843102ea10dc35782390b32107c03e8c471886010c624818900720eb419a8ece801f017480780c9086e01da003c075002604cc699805d00fa001400a801f1a6a1cf40038009196200dc6928081001e01e48a4803b0081003e0c480c900ba01f40028015001e0f3c094915300bd0206006848080bf015c20f83570696021c312814d04da09ec1228cf8807706240648057002a1d9c30f837302a6003467c8d0b017e1b1a01bc009196201f400280150d7a) (ReplayFast.packedGroup 4 0xaac05e802909fe03640c0805106b204ac492808911224604808400f800e001494f801502ae48da006c001224a002c0de80010bee11640579125000e019c02c400b800e00143bf8001076e17ac009885b001617ec1bd85f71d4605a42c68357001a02140e0400d802a1602005c001000e00143bf800b02ea001c00283d500021dfc005802500220292005c85b05f20d2c92b4009800e005c0118075000a0f6a003c07d000a004c003830b0bf60002003c0010bf600040398013026613fc022800b016a03140ce800701fe000402280730012122406d82f50026005404e818105f217dc02784990149002e11682311c96020c0008073018200a400683b5001500360398ccd005a3422005c01305e6342c667875b1881001e00080730026005400380c10052002c099923e801701ac6354007808201d400a9153025202d41ab8575000d002622c85f6800f000402280730472018411a801300070c2c2fd400180e60044001822d001a001c03e8005002a003c5e780190006001400080b50036145c3bf4001800e0034004848100022f9c2188437003d0006003800917a6003411c835700c22f84067859917e209d45f48453003a000c10c834b000200ac0498a6117ca061c005401d801e000c0068005002604cc00d80090902060421b81990121)) (q (ReplayFast.packedGroup 1 0x40098009000608d2002c007000a000400984f90bf60ec474340098002004c6478007002a028c006800b00120edc03980450532081c0e78725043e) (ReplayFast.packedGroup 0 0x11c03a800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27453 : (runProg 6 (evenMask 217) (s27453,get4 s27453 0) p27453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h75 h84 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s27453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4743 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z915,Z5399,Z915,Z915⟩,⟨Z1895,Z6888,Z1895,Z1895⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4892,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5545,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u100 100),(R Z7333 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3548⟩,⟨⟨Z450,(R Z5005 u14 14),Z450,Z450⟩,⟨(R u75 Z1373 75),(R Z5687 u100 100),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u121 Z2550 121),Z7655,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨(R Z700 u110 110),(R Z5256 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1600,Z5840,Z1600,Z1600⟩,Z2860,(R Z4083 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4788,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5426,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1925,(R Z6936 u28 28),Z1925,Z1925⟩,Z3355⟩,⟨⟨(R u7 Z309 7),(R Z4938 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1198,(R Z5588 u100 100),Z1198,Z1198⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7391,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3613⟩,⟨⟨Z485,(R Z5034 u14 14),Z485,Z485⟩,⟨(R u84 Z1437 84),(R Z5706 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2635 u52 52),(R (R Z7738 u28 28) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩,⟨⟨Z776,Z5290,Z776,Z776⟩,⟨Z1640,Z5871,Z1640,Z1640⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4295⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5471,Z1049,Z1049⟩,⟨Z1977,(R (R Z6994 u28 28) u99 99),Z1977,Z1977⟩,Z3415⟩,⟨⟨(R u7 Z335 7),(R Z4959 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5625,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),Z7474,(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2342 u105 105) u110 110) u111 111) u125 125)⟩,Z3653⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R Z5050 u14 14),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1490,Z5750,Z1490,Z1490⟩,⟨Z2719,Z7771,Z2719,Z2719⟩,Z3862⟩,⟨⟨Z804,Z5333,Z804,Z804⟩,⟨Z1726,(R Z6549 u28 28),Z1726,Z1726⟩,(R u57 Z2946 57),Z4419⟩⟩,⟨⟨⟨Z159,Z4857,Z159,Z159⟩,⟨(R u94 Z1107 94),Z5515,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2041,(R Z7085 u28 28),Z2041,Z2041⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R Z4984 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),(R Z5659 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7581 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3708⟩,⟨⟨Z632,Z5221,Z632,Z632⟩,⟨Z1557,Z5781,Z1557,Z1557⟩,Z2827,Z3884⟩,⟨⟨(R u65 Z854 65),(R Z5362 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z6829 u28 28),Z1788,Z1788⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4747 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,Z6892,Z1900,Z1900⟩,Z3322⟩,⟨⟨Z270,Z4903,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5566,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),(R Z7346 u99 99),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3568⟩,⟨⟨(R Z462 u14 14),(R Z5013 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u75 Z1381 75),(R Z5694 u100 100),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7689 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3778⟩,⟨⟨(R u7 Z714 7),Z5266,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1604,Z5850,Z1604,Z1604⟩,Z2865,(R Z4113 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4793,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z5437,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6961 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3375⟩,⟨⟨(R u71 Z318 71),(R Z4942 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5595 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7418,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3617⟩,⟨⟨Z489,(R Z5038 u14 14),Z489,Z489⟩,⟨Z1461,Z5713,Z1461,Z1461⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7743 u28 28),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3827⟩,⟨⟨(R Z780 u14 14),Z5300,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),Z6245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2910 116),Z4308⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4839 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,Z5492,Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R Z7000 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441⟩,⟨⟨(R u7 Z339 7),(R Z4965 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5630,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7512 u28 28),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3665⟩,⟨⟨(R u108 (R u75 Z581 75) 108),(R Z5054 u14 14),(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5766,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7790,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z809,Z5344,Z809,Z809⟩,⟨Z1744,Z6597,Z1744,Z1744⟩,(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),Z4439⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4865,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u94 Z1119 94),(R Z5522 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2049,(R Z7128 u28 28),Z2049,Z2049⟩,Z3517⟩,⟨⟨Z386,(R Z4989 u14 14),Z386,Z386⟩,⟨(R u94 Z1320 94),(R Z5666 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2507,(R (R Z7590 u28 28) u99 99),Z2507,Z2507⟩,Z3715⟩,⟨⟨Z646,Z5228,Z646,Z646⟩,⟨Z1563,Z5817,Z1563,Z1563⟩,Z2834,(R Z3976 u14 14)⟩,⟨⟨Z869,Z5375,Z869,Z869⟩,⟨Z1819,(R (R Z6841 u28 28) u99 99),Z1819,Z1819⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4772 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),Z5412,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1909,Z6896,Z1909,Z1909⟩,Z3333⟩,⟨⟨Z288,(R Z4930 u14 14),Z288,Z288⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R Z7354 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3575⟩,⟨⟨Z470,(R Z5017 u14 14),Z470,Z470⟩,⟨Z1424,(R Z5698 u100 100),Z1424,Z1424⟩,⟨(R u116 Z2589 116),(R (R Z7694 u28 28) u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3784⟩,⟨⟨(R u71 Z733 71),Z5272,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5859,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2872,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4798,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5444 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,Z3382⟩,⟨⟨(R u71 Z324 71),(R Z4948 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1220 84),Z5606,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2284 108),(R (R Z7446 u28 28) u99 99),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3633⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5042 u14 14),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5730,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2697 116),(R (R Z7749 u28 28) u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3832⟩,⟨⟨Z791,Z5308,Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z6409 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2928 u118 118) u128 128),Z4367⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4844 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5501,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z7006 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3447⟩,⟨⟨(R u7 Z343 7),(R Z4971 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z5645,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2411,(R Z7526 u28 28),Z2411,Z2411⟩,Z3677⟩,⟨⟨(R u108 Z590 108),Z5200,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5771,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2761,Z3876⟩,⟨⟨(R u1 Z817 1),(R Z5353 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z6769 u28 28),Z1757,Z1757⟩,(R u62 (R u57 Z2972 57) 62),Z4467⟩⟩,⟨⟨⟨Z194,Z4877,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5528 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z7132 u28 28),Z2055,Z2055⟩,Z3524⟩,⟨⟨(R u1 Z396 1),(R (R Z4994 u14 14) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1338 u122 122),(R Z5670 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2524 57),(R Z7596 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3750⟩,⟨⟨Z679,Z5239,Z679,Z679⟩,⟨Z1584,Z5826,Z1584,Z1584⟩,Z2848,(R Z4061 u14 14)⟩,⟨⟨Z882,Z5380,Z882,Z882⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6847 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R Z3233 u61 61) u64 64),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4781,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5417,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1921,(R Z6922 u28 28),Z1921,Z1921⟩,Z3341⟩,⟨⟨Z296,(R Z4934 u14 14),Z296,Z296⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7361 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3594⟩,⟨⟨Z480,(R Z5029 u14 14),Z480,Z480⟩,⟨(R u84 Z1429 84),(R Z5702 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7733 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3801⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u94 Z1633 94),Z5864,(R u94 Z1633 94),(R u94 Z1633 94)⟩,Z2876,Z4245⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R Z5453 u100 100),Z1025,Z1025⟩,⟨(R (R Z1971 u110 110) u118 118),Z6987,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3388⟩,⟨⟨(R u71 Z331 71),(R Z4952 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),Z5612,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z7452 u28 28),Z2310,Z2310⟩,Z3645⟩,⟨⟨Z546,(R Z5046 u14 14),Z546,Z546⟩,⟨(R u94 Z1481 94),Z5741,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7760 u28 28) u111 111),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3858⟩,⟨⟨Z799,Z5319,Z799,Z799⟩,⟨Z1714,Z6473,Z1714,Z1714⟩,(R u57 Z2939 57),Z4411⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5508,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z7058 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R Z4978 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z5652,Z1282,Z1282⟩,⟨(R Z2427 u43 43),Z7567,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3692⟩,⟨⟨(R Z620 u14 14),Z5206,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u94 Z1547 94),Z5776,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R (R Z2769 u118 118) u125 125),Z3880⟩,⟨⟨(R u65 Z847 65),(R Z5358 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),Z6788,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3029 57),Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5532,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,(R Z7297 u28 28),Z2070,Z2070⟩,Z3534⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4998 u14 14) u100 100),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1363 u28 28),(R Z5683 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R (R Z7645 u28 28) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z689,(R Z5250 u100 100),Z689,Z689⟩,⟨Z1589,Z5833,Z1589,Z1589⟩,Z2854,(R Z4068 u14 14)⟩,⟨⟨(R u84 Z894 84),Z5394,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,Z6855,Z1879,Z1879⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4737 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4744 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5401,Z917,Z917⟩,⟨Z1897,Z6889,Z1897,Z1897⟩,Z3318⟩,⟨⟨Z247,Z4897,Z247,Z247⟩,⟨(R u71 Z1158 71),Z5549,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z7338,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3563⟩,⟨⟨Z456,(R Z5006 u14 14),Z456,Z456⟩,⟨(R u75 Z1375 75),(R Z5690 u100 100),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u121 Z2551 121),Z7659,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z705,(R Z5257 u100 100),Z705,Z705⟩,⟨Z1601,Z5842,Z1601,Z1601⟩,Z2862,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5429,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1928,Z6937,Z1928,Z1928⟩,Z3359⟩,⟨⟨(R u7 Z312 7),(R Z4939 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1202,(R Z5590 u100 100),Z1202,Z1202⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7396 u111 111),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3614⟩,⟨⟨Z486,(R Z5035 u14 14),Z486,Z486⟩,⟨(R u84 Z1438 84),(R Z5707 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2640 116),(R Z7740 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3824⟩,⟨⟨Z777,Z5291,Z777,Z777⟩,⟨(R u94 Z1646 94),Z5872,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1062,Z5472,Z1062,Z1062⟩,⟨(R u7 Z1981 7),(R Z6995 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3417⟩,⟨⟨(R u7 Z336 7),(R Z4960 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5626,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R Z7491 u28 28),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125),(R (R (R (R Z2344 u105 105) u110 110) u111 111) u125 125)⟩,Z3654⟩,⟨⟨(R u75 Z577 75),(R Z5051 u14 14),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1499 u125 125),Z5752,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2735,Z7775,Z2735,Z2735⟩,Z3863⟩,⟨⟨Z805,Z5338,Z805,Z805⟩,⟨Z1729,(R Z6565 u28 28),Z1729,Z1729⟩,(R u57 Z2947 57),(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,Z5516,Z1108,Z1108⟩,⟨Z2042,(R Z7097 u28 28),Z2042,Z2042⟩,Z3501⟩,⟨⟨(R u71 Z368 71),(R Z4985 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5660 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7587,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3710⟩,⟨⟨Z635,(R Z5223 u100 100),Z635,Z635⟩,⟨Z1558,Z5784,Z1558,Z1558⟩,Z2830,Z3886⟩,⟨⟨(R u65 Z856 65),Z5369,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),Z6830,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4748 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),Z5408,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,Z6893,Z1902,Z1902⟩,Z3323⟩,⟨⟨(R Z271 u14 14),(R (R Z4925 u14 14) u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1167 71),Z5567,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),(R Z7350 u111 111),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3570⟩,⟨⟨(R Z465 u14 14),(R Z5014 u14 14),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u75 Z1384 75),(R Z5695 u100 100),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7690 u28 28) u99 99),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3780⟩,⟨⟨(R u7 Z719 7),Z5269,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1605,Z5855,Z1605,Z1605⟩,Z2866,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4794,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5438,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6968 u111 111),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3376⟩,⟨⟨(R u71 Z320 71),(R Z4944 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R Z5596 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7434 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3618⟩,⟨⟨Z490,(R Z5039 u14 14),Z490,Z490⟩,⟨(R (R Z1469 u30 30) u61 61),Z5714,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2693 116),(R (R Z7745 u28 28) u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3828⟩,⟨⟨(R Z782 u14 14),Z5301,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z6281 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2911 116),Z4315⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4841 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z5496,Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z7001,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443⟩,⟨⟨(R u7 Z340 7),(R Z4966 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2403,(R Z7522 u28 28),Z2403,Z2403⟩,Z3670⟩,⟨⟨(R u108 (R u75 Z582 75) 108),(R Z5055 u14 14),(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5767,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2744 u54 54) u61 61),Z3873⟩,⟨⟨Z810,Z5348,Z810,Z810⟩,⟨Z1746,Z6713,Z1746,Z1746⟩,(R u62 (R u57 Z2966 57) 62),Z4443⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1125 u118 118),(R Z5524 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,(R Z7129 u28 28),Z2052,Z2052⟩,Z3519⟩,⟨⟨Z387,(R Z4990 u14 14),Z387,Z387⟩,⟨Z1322,(R Z5667 u100 100),Z1322,Z1322⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨Z1566,Z5821,Z1566,Z1566⟩,Z2836,(R Z4055 u14 14)⟩,⟨⟨Z871,Z5376,Z871,Z871⟩,⟨Z1822,(R Z6842 u28 28),Z1822,Z1822⟩,Z3211,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4774,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),Z5413,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,(R Z6898 u111 111),Z1914,Z1914⟩,Z3335⟩,⟨⟨Z293,(R Z4931 u14 14),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5576,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R Z7355 u28 28) u99 99),Z2136,Z2136⟩,Z3579⟩,⟨⟨Z473,(R Z5018 u14 14),Z473,Z473⟩,⟨(R u84 Z1425 84),(R Z5699 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2590 116),(R Z7696 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5274,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5860,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2873,Z4211⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4801 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5448 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1954,(R Z6979 u111 111),Z1954,Z1954⟩,Z3384⟩,⟨⟨(R u71 Z325 71),(R Z4949 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5609,Z1222,Z1222⟩,⟨(R u108 Z2287 108),(R Z7447 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3641⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5043 u14 14),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u94 Z1474 94),Z5736,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3833⟩,⟨⟨Z794,Z5309,Z794,Z794⟩,⟨(R u65 Z1704 65),Z6449,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2933 57),Z4371⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4846 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5502,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z7019 u99 99) u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3469⟩,⟨⟨(R u7 Z344 7),(R Z4972 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5646,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u43 43),(R Z7530 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3689⟩,⟨⟨(R u108 Z592 108),Z5203,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5772,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2764,Z3877⟩,⟨⟨(R u1 Z823 1),(R Z5355 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z6783 u28 28),Z1758,Z1758⟩,(R u57 Z3019 57),(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4878,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5529 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,(R (R Z7134 u28 28) u111 111),Z2058,Z2058⟩,Z3528⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4995 u14 14) u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1341,(R Z5671 u100 100),Z1341,Z1341⟩,⟨(R u121 Z2535 121),Z7597,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3752⟩,⟨⟨(R u94 Z681 94),Z5245,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1585,Z5827,Z1585,Z1585⟩,Z2849,(R Z4064 u14 14)⟩,⟨⟨Z884,Z5391,Z884,Z884⟩,⟨(R (R Z1844 u44 44) u52 52),Z6848,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R Z3234 u61 61) u64 64),Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5419 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1922,Z6926,Z1922,Z1922⟩,Z3351⟩,⟨⟨Z297,(R Z4935 u14 14),Z297,Z297⟩,⟨Z1184,Z5584,Z1184,Z1184⟩,⟨(R Z2161 u46 46),Z7364,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3595⟩,⟨⟨Z481,(R Z5030 u14 14),Z481,Z481⟩,⟨Z1430,(R Z5703 u100 100),Z1430,Z1430⟩,⟨Z2613,(R (R Z7734 u28 28) u99 99),Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5286,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u94 Z1634 94),Z5866,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2877,Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5454,Z1032,Z1032⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6989 u111 111),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3390⟩,⟨⟨(R u71 Z332 71),(R Z4953 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,Z5614,Z1232,Z1232⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7461 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨Z557,(R Z5047 u14 14),Z557,Z557⟩,⟨Z1484,Z5742,Z1484,Z1484⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7762 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3859⟩,⟨⟨Z800,Z5325,Z800,Z800⟩,⟨Z1717,Z6489,Z1717,Z1717⟩,(R u57 Z2940 57),Z4413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4852,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5509 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z7072 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3475⟩,⟨⟨(R u71 Z364 71),(R (R Z4979 u14 14) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R Z5653 u100 100),Z1288,Z1288⟩,⟨Z2454,(R Z7568 u28 28),Z2454,Z2454⟩,Z3694⟩,⟨⟨(R Z621 u14 14),Z5207,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,(R (R Z2770 u118 118) u125 125),Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5359 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R Z6796 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3031 57),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4884,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5536,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z7321,Z2071,Z2071⟩,Z3545⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z4999 u14 14) u100 100),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5684 u100 100),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 Z2544 121),(R Z7647 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩,⟨⟨(R u94 Z690 94),(R Z5251 u100 100),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1592,Z5835,Z1592,Z1592⟩,Z2855,(R Z4069 u14 14)⟩,⟨⟨(R u84 Z904 84),Z5395,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6885,Z1885,Z1885⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4738 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z5404,Z935,Z935⟩,⟨Z1898,Z6890,Z1898,Z1898⟩,Z3319⟩,⟨⟨(R Z268 u14 14),Z4899,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),Z5550,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u100 100),(R Z7340 u111 111),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3564⟩,⟨⟨Z460,(R Z5008 u14 14),Z460,Z460⟩,⟨Z1378,(R Z5691 u100 100),Z1378,Z1378⟩,⟨Z2556,Z7681,Z2556,Z2556⟩,Z3775⟩,⟨⟨(R u7 Z707 7),Z5258,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1602,Z5846,Z1602,Z1602⟩,Z2863,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R Z5431 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,Z6941,Z1931,Z1931⟩,Z3372⟩,⟨⟨(R u7 Z316 7),(R (R Z4940 u14 14) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5591 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7401 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3615⟩,⟨⟨Z487,(R Z5036 u14 14),Z487,Z487⟩,⟨Z1443,Z5711,Z1443,Z1443⟩,⟨(R u116 Z2643 116),(R (R Z7741 u28 28) u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3825⟩,⟨⟨Z778,Z5292,Z778,Z778⟩,⟨(R Z1657 u128 128),(R Z5989 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2902 u54 54) u64 64),Z4305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4836,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5486,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z6996 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3434⟩,⟨⟨(R u7 Z337 7),(R Z4963 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5627,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7502 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3661⟩,⟨⟨(R u75 Z578 75),(R Z5052 u14 14),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5763,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7777 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩,⟨⟨Z806,(R Z5340 u100 100),Z806,Z806⟩,⟨Z1734,Z6577,Z1734,Z1734⟩,(R (R u57 Z2948 57) u61 61),Z4427⟩⟩,⟨⟨⟨Z163,Z4862,Z163,Z163⟩,⟨(R u94 Z1110 94),Z5519,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2044,Z7107,Z2044,Z2044⟩,Z3505⟩,⟨⟨(R u71 Z369 71),(R Z4986 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1315 94),(R Z5661 u100 100),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2498 108),(R Z7588 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3712⟩,⟨⟨Z641,Z5225,Z641,Z641⟩,⟨Z1559,Z5786,Z1559,Z1559⟩,Z2831,(R Z3973 u14 14)⟩,⟨⟨Z859,Z5371,Z859,Z859⟩,⟨(R Z1790 u43 43),(R Z6839 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4749 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,(R Z6894 u99 99),Z1903,Z1903⟩,Z3326⟩,⟨⟨Z286,(R Z4927 u14 14),Z286,Z286⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z7352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3572⟩,⟨⟨(R Z466 u14 14),(R Z5015 u14 14),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1389 u123 123),(R Z5696 u100 100),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2585 u54 54),(R Z7691 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3782⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,Z2868,(R Z4116 u14 14)⟩⟩,⟨⟨⟨Z35,Z4796,Z35,Z35⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5441,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6972 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3378⟩,⟨⟨(R u71 Z321 71),(R Z4946 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),(R Z5597 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7444 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3619⟩,⟨⟨Z492,(R Z5040 u14 14),Z492,Z492⟩,⟨(R (R Z1470 u30 30) u61 61),Z5715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2694 116),(R Z7747 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3829⟩,⟨⟨Z788,Z5303,Z788,Z788⟩,⟨(R u1 Z1672 1),Z6313,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2914,Z4319⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4842 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z5497,Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z7003,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3445⟩,⟨⟨(R u7 Z341 7),(R (R Z4967 u14 14) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5641,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R Z7523 u28 28),Z2404,Z2404⟩,Z3672⟩,⟨⟨Z583,(R Z5056 u14 14),Z583,Z583⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5768,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2757,Z3874⟩,⟨⟨Z811,Z5350,Z811,Z811⟩,⟨Z1755,(R Z6721 u28 28),Z1755,Z1755⟩,(R u62 (R u57 Z2970 57) 62),Z4459⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4867,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1129,(R Z5525 u100 100),Z1129,Z1129⟩,⟨Z2053,(R (R Z7130 u28 28) u99 99),Z2053,Z2053⟩,Z3521⟩,⟨⟨(R u1 Z392 1),(R (R Z4991 u14 14) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1326 94),(R Z5668 u100 100),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2512 57),(R Z7592 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨Z649,Z5234,Z649,Z649⟩,⟨Z1579,Z5823,Z1579,Z1579⟩,Z2838,(R Z4059 u14 14)⟩,⟨⟨Z873,Z5378,Z873,Z873⟩,⟨Z1825,(R Z6843 u28 28),Z1825,Z1825⟩,Z3231,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4777,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u67 67),Z5414,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1919,Z6900,Z1919,Z1919⟩,Z3337⟩,⟨⟨Z294,(R Z4932 u14 14),Z294,Z294⟩,⟨(R u71 Z1175 71),Z5579,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z7356 u28 28),Z2145,Z2145⟩,Z3589⟩,⟨⟨Z476,(R Z5019 u14 14),Z476,Z476⟩,⟨Z1426,(R Z5700 u100 100),Z1426,Z1426⟩,⟨Z2596,(R Z7698 u99 99),Z2596,Z2596⟩,Z3787⟩,⟨⟨(R u71 Z739 71),Z5275,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5861,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2874,Z4223⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),(R Z5451 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z6981,Z1957,Z1957⟩,Z3385⟩,⟨⟨(R u71 Z326 71),(R Z4950 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),Z5610,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7448 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3642⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5044 u14 14),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u94 Z1475 94),Z5738,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7753 u28 28) u99 99),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3840⟩,⟨⟨Z797,Z5310,Z797,Z797⟩,⟨(R (R Z1706 u99 99) u105 105),Z6457,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,(R u57 Z2935 57),(R Z4376 u100 100)⟩⟩,⟨⟨⟨Z87,(R Z4847 u100 100),Z87,Z87⟩,⟨Z1082,Z5504,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z7028 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3470⟩,⟨⟨(R u71 Z361 71),(R Z4976 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z5648,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2425,Z7531,Z2425,Z2425⟩,Z3690⟩,⟨⟨Z599,Z5204,Z599,Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5774,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2766 u118 118) u125 125),Z3878⟩,⟨⟨(R u65 Z843 65),(R Z5356 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),Z6785,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z3020 57),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5530 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z7136 u28 28),Z2059,Z2059⟩,Z3530⟩,⟨⟨(R u65 Z418 65),(R (R Z4996 u14 14) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R Z5681 u100 100),Z1352,Z1352⟩,⟨(R u121 Z2538 121),(R Z7633 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3753⟩,⟨⟨(R u94 Z684 94),(R Z5247 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1586,Z5830,Z1586,Z1586⟩,Z2852,(R Z4065 u14 14)⟩,⟨⟨(R Z887 u20 20),Z5392,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z6849 u99 99),Z1871,Z1871⟩,(R (R Z3235 u61 61) u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),Z5421,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,(R Z6929 u111 111),Z1923,Z1923⟩,Z3352⟩,⟨⟨Z298,(R Z4936 u14 14),Z298,Z298⟩,⟨Z1191,Z5586,Z1191,Z1191⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7378 u99 99),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3596⟩,⟨⟨Z482,(R Z5031 u14 14),Z482,Z482⟩,⟨(R u84 Z1434 84),(R Z5704 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2632,(R Z7735 u28 28),Z2632,Z2632⟩,Z3805⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨(R u94 Z1635 94),Z5868,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2878,Z4251⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,Z5458,Z1044,Z1044⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6992 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3412⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4954 u14 14) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1235,Z5615,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z7463,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z5048 u14 14),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1485,Z5745,Z1485,Z1485⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7767 u28 28) u111 111),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3860⟩,⟨⟨Z801,(R Z5328 u100 100),Z801,Z801⟩,⟨Z1723,(R Z6493 u28 28),Z1723,Z1723⟩,(R u57 Z2941 57),Z4415⟩⟩,⟨⟨⟨Z141,Z4853,Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z5511,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z7083,Z2030,Z2030⟩,Z3491⟩,⟨⟨(R u71 Z365 71),(R Z4981 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5657 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2463,(R Z7578 u28 28),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z625,Z5208,Z625,Z625⟩,⟨Z1554,Z5778,Z1554,Z1554⟩,Z2825,Z3882⟩,⟨⟨(R u65 Z851 65),(R Z5360 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),(R Z6808 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3033 57),Z4639⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5540,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,(R Z7322 u28 28),Z2072,Z2072⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R (R Z5000 u14 14) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u75 Z1370 75),(R Z5685 u100 100),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u121 Z2547 121),(R Z7651 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩,⟨⟨(R u94 Z692 94),(R Z5252 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1597,Z5837,Z1597,Z1597⟩,Z2856,(R Z4071 u14 14)⟩,⟨⟨(R u84 Z905 84),Z5396,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z4739 u14 14) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z5405,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,(R Z6891 u28 28),Z1899,Z1899⟩,Z3321⟩,⟨⟨(R Z269 u14 14),Z4901,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),Z5564,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z7342,Z2080,Z2080⟩,Z3566⟩,⟨⟨(R Z461 u14 14),(R Z5010 u14 14),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u75 Z1379 75),(R Z5693 u100 100),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2560,(R Z7688 u28 28),Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u7 Z713 7),Z5262,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,Z5848,Z1603,Z1603⟩,Z2864,(R Z4111 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5433,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1937,(R Z6949 u28 28),Z1937,Z1937⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R Z4941 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5592 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7413 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3616⟩,⟨⟨Z488,(R Z5037 u14 14),Z488,Z488⟩,⟨Z1447,Z5712,Z1447,Z1447⟩,⟨(R u116 Z2646 116),(R Z7742 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3826⟩,⟨⟨(R Z779 u14 14),Z5296,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,Z6029,Z1659,Z1659⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4307⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4838 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z5488,Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R (R Z6998 u28 28) u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3437⟩,⟨⟨(R u7 Z338 7),(R Z4964 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),Z5629,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7507,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R u108 (R u75 Z579 75) 108),(R Z5053 u14 14),(R u108 (R u75 Z579 75) 108),(R u108 (R u75 Z579 75) 108)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5765,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7781 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z807,Z5342,Z807,Z807⟩,⟨Z1743,Z6581,Z1743,Z1743⟩,(R u121 Z2962 121),Z4429⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4863,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1116 94),(R Z5521 u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2047,(R Z7118 u28 28),Z2047,Z2047⟩,Z3506⟩,⟨⟨(R u71 Z370 71),(R Z4988 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1319 94),(R Z5665 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z7589 u28 28),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3713⟩,⟨⟨Z644,Z5227,Z644,Z644⟩,⟨Z1560,Z5788,Z1560,Z1560⟩,Z2832,(R Z3975 u14 14)⟩,⟨⟨Z864,Z5374,Z864,Z864⟩,⟨(R Z1791 u43 43),(R Z6840 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u116 (R u108 Z3117 108) 116),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4750 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),Z5410,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,Z6895,Z1905,Z1905⟩,Z3331⟩,⟨⟨Z287,(R Z4929 u14 14),Z287,Z287⟩,⟨(R u71 Z1171 71),Z5574,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z7353 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3574⟩,⟨⟨Z469,(R Z5016 u14 14),Z469,Z469⟩,⟨(R u84 Z1422 84),(R Z5697 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7692 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),Z5271,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5858,Z1614,Z1614⟩,Z2869,(R Z4120 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5442,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6973,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3380⟩,⟨⟨(R u71 Z322 71),(R Z4947 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z5598,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2280 108),(R Z7445 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3620⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5041 u14 14),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5716,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7748 u28 28) u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3830⟩,⟨⟨Z790,Z5305,Z790,Z790⟩,⟨(R u65 Z1692 65),Z6329,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2923 116),Z4361⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4843 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5498,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z7004,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3446⟩,⟨⟨(R u7 Z342 7),(R Z4969 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5642,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2409,(R (R Z7524 u28 28) u99 99),Z2409,Z2409⟩,Z3675⟩,⟨⟨(R u108 Z587 108),(R Z5196 u100 100),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5769,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2758,Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5352 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z6738 u28 28),Z1756,Z1756⟩,(R u62 (R u57 Z2971 57) 62),Z4464⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4876,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u7 Z1132 7),(R Z5526 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R Z7131 u28 28),Z2054,Z2054⟩,Z3522⟩,⟨⟨(R u1 Z395 1),(R (R Z4992 u14 14) u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u94 Z1331 94),(R Z5669 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2518 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨Z651,(R Z5235 u100 100),Z651,Z651⟩,⟨Z1580,Z5825,Z1580,Z1580⟩,Z2843,(R Z4060 u14 14)⟩,⟨⟨Z881,Z5379,Z881,Z881⟩,⟨Z1831,(R (R Z6845 u28 28) u111 111),Z1831,Z1831⟩,(R (R Z3232 u61 61) u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4779,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z997 84),Z5415,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1920,Z6920,Z1920,Z1920⟩,Z3339⟩,⟨⟨Z295,(R Z4933 u14 14),Z295,Z295⟩,⟨Z1177,Z5580,Z1177,Z1177⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7357 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3591⟩,⟨⟨Z479,(R Z5020 u14 14),Z479,Z479⟩,⟨Z1427,(R Z5701 u100 100),Z1427,Z1427⟩,⟨(R u116 Z2602 116),(R Z7712 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3789⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5276,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5862,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2875,Z4227⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4814 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5452 u100 100),Z1023,Z1023⟩,⟨Z1963,(R Z6982 u28 28),Z1963,Z1963⟩,Z3386⟩,⟨⟨(R u71 Z330 71),(R Z4951 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1226 84),Z5611,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R (R Z7450 u28 28) u111 111),Z2295,Z2295⟩,Z3644⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5045 u14 14),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u94 Z1476 94),Z5739,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2703 116),(R Z7754 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3854⟩,⟨⟨Z798,Z5312,Z798,Z798⟩,⟨Z1712,Z6469,Z1712,Z1712⟩,(R u57 Z2937 57),Z4403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4848 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5506,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z7035 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3471⟩,⟨⟨(R u71 Z362 71),(R Z4977 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5650,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2426 u43 43),Z7534,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3691⟩,⟨⟨Z615,Z5205,Z615,Z615⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5775,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2767 u118 118) u125 125),Z3879⟩,⟨⟨(R u65 Z845 65),(R Z5357 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R Z6786 u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3022 57),Z4545⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5531 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z7295,Z2064,Z2064⟩,Z3531⟩,⟨⟨(R u65 Z421 65),(R (R Z4997 u14 14) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5682 u100 100),Z1359,Z1359⟩,⟨(R u121 Z2541 121),(R Z7643 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨(R u94 Z686 94),(R Z5248 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1588,Z5831,Z1588,Z1588⟩,Z2853,(R Z4067 u14 14)⟩,⟨⟨(R u84 Z892 84),Z5393,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1874,Z6851,Z1874,Z1874⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4736 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4787 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5425,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1924,Z6935,Z1924,Z1924⟩,Z3353⟩,⟨⟨(R u7 Z305 7),(R Z4937 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z5587 u100 100),Z1197,Z1197⟩,⟨(R u108 Z2177 108),(R Z7389 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3606⟩,⟨⟨Z484,(R Z5033 u14 14),Z484,Z484⟩,⟨(R u84 Z1435 84),(R Z5705 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2634 u52 52),(R Z7736 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3806⟩,⟨⟨Z768,Z5289,Z768,Z768⟩,⟨Z1638,Z5869,Z1638,Z1638⟩,Z2888,Z4256⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4826 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5462,Z1046,Z1046⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6993 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3413⟩,⟨⟨Z334,(R Z4958 u14 14),Z334,Z334⟩,⟨(R u57 Z1239 57),Z5616,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7469 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R u75 Z574 75),(R Z5049 u14 14),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1487,Z5748,Z1487,Z1487⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7769 u99 99),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3861⟩,⟨⟨Z802,Z5332,Z802,Z802⟩,⟨Z1724,Z6497,Z1724,Z1724⟩,(R u57 Z2945 57),Z4416⟩⟩,⟨⟨⟨Z156,Z4856,Z156,Z156⟩,⟨Z1103,Z5513,Z1103,Z1103⟩,⟨Z2036,Z7084,Z2036,Z2036⟩,Z3498⟩,⟨⟨(R u71 Z366 71),(R Z4983 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5658 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7579,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3707⟩,⟨⟨Z629,Z5220,Z629,Z629⟩,⟨Z1555,Z5779,Z1555,Z1555⟩,Z2826,Z3883⟩,⟨⟨(R u65 Z853 65),(R Z5361 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z6819 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4887,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),Z5543,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z7332,Z2076,Z2076⟩,Z3547⟩,⟨⟨Z440,(R Z5002 u14 14),Z440,Z440⟩,⟨Z1372,(R Z5686 u100 100),Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z7652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u94 Z695 94),(R Z5255 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1598,Z5839,Z1598,Z1598⟩,Z2859,(R Z4072 u14 14)⟩,⟨⟨(R u84 Z906 84),Z5397,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1894,Z6887,Z1894,Z1894⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4741 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27453 ok27453)
