import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s28076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 9150449846254446313516) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119008) (lf 1103472077786349576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175128805) (lf 6272631656766815633428) (lf 16175128805) (lf 16175128805))) (node (node (lf 352267) (lf 963864887317676076) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1117015864970772532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 134701180977188) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713584) (lf 8191075029336124031002) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898621072) (lf 6493929528659879837704) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248936127) (lf 936849888971980842) (lf 17248936127) (lf 17248936127))) (node (node (lf 120407194837147) (lf 963872585308356666) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 8855491107652069310536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 666609716570521612) (lf 123710025195679) (lf 123710025195679)) (lf 3309861))) (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 10773348927599370608674) (lf 8634040091381441675308) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 909808494495481876) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774704907479523466) (lf 1080962874132037643) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 134702926594110) (lf 129207314800843) (lf 129207314800843)) (node (lf 811059) (lf 738678305724858400) (lf 811059) (lf 811059))) (node (node (lf 3556941843) (lf 1117010364392734806) (lf 3556941843) (lf 3556941843)) (node (lf 3959857203) (lf 981894682815037504) (lf 3959857203) (lf 3959857203)) (node (lf 565269) (lf 7231844327605877866504) (lf 565269) (lf 565269)) (node (lf 17249018081) (lf 936845485422542896) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321998758028) (lf 15436316774) (lf 86321998758028) (lf 86321998758028)) (node (lf 11584834533905444192282) (lf 15436873830) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 141302345490593) (lf 6493947545257412608012) (lf 141302345490593) (lf 141302345490593)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 100067638165556) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103503964429336596) (lf 1630279) (lf 1630279)) (node (lf 15906726117) (lf 6272631657866327261206) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302667) (lf 119859250815034) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 123159933534262) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 134703731114058) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 909828290805055524) (lf 2007221) (lf 2007221))) (node (node (lf 3691241495) (lf 136354475335800) (lf 3691241495) (lf 3691241495)) (node (lf 169328347856932) (lf 8855401031261475225664) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804116066455) (lf 882806691161735176) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 130854232637528) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 131956428996720) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 1053965472469172310) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 7674611223571009454092) (lf 15772459235) (lf 15772459235)) (lf 3440955))) (node (node (node (lf 1105927) (lf 14631010443) (lf 1105927) (lf 1105927)) (node (lf 1368229) (lf 14631206964) (lf 1368229) (lf 1368229)) (node (lf 8486430125394151096454) (lf 1103473178908606496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090855) (lf 882806692101259286) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 123158725189704) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540187664) (lf 5682263782215928414216) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577650871) (lf 909828290939273254) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972959255) (lf 1053936881274535980) (lf 5972959255) (lf 5972959255)) (node (lf 11437512784544503578646) (lf 15034024008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 8191291192222633558024) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 123705863938193) (lf 7896026213243641315372) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819292319) (lf 1080992568060018794) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 8191264172823892541452) (lf 15369543845) (lf 15369543845)) (lf 3195211)))) (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 747678907909849108) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 1026915279751708683) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 981886985562439734) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512009) (lf 134702523793446) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107185) (lf 6272640667264605274138) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570256915) (lf 16107044875) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 1117012566838542394) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 675614716802023432) (lf 5839151123) (lf 5839151123)) (node (lf 16577716415) (lf 8781505956480817807402) (lf 16577716415) (lf 16577716415))) (node (node (lf 120409073901723) (lf 1053944577855930426) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 15034138710) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 6051207673089068548108) (lf 15101321423) (lf 15101321423)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 1026940573351444524) (lf 12148056227) (lf 12148056227)) (node (lf 6778560579) (lf 1103486371706159116) (lf 6778560579) (lf 6778560579)) (node (lf 13355938164155175485482) (lf 6272586621870053474326) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253963) (lf 12214919222) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 14631223350) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212746) (lf 134704134553680) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007267) (lf 792721501253402656) (lf 2007267) (lf 2007267))) (node (node (lf 434197) (lf 126458468032614) (lf 434197) (lf 434197)) (node (lf 3691405331) (lf 117660629778496) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 891820490707484740) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 119861130002518) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 126459138850916) (lf 104466155454634) (lf 104466155454634)) (node (lf 140752589668512) (lf 693631314334793740) (lf 140752589668512) (lf 140752589668512)) (lf 3260721))) (node (node (node (lf 4630683653) (lf 117656804573195) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1008908583192444980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1103473178237517846) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 828753600967917590) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 1053944574500093963) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1117012566570106934) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 5460866824533992112136) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 882795692824231972) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 1117018061242564708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 1053962172457893952) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 7231979435594699227144) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 891817185730150462) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1053968767111741542) (lf 12819095703) (lf 12819095703)) (node (lf 12953575611) (lf 8855464093750886432854) (lf 12953575611) (lf 12953575611)) (node (lf 15504007363) (lf 792710506137124876) (lf 15504007363) (lf 15504007363)) (lf 3375425))) (node (node (node (lf 581639) (lf 125354795688036) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 128654940913716) (lf 1368201) (lf 1368201)) (node (lf 1646665) (lf 1103492970118201376) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1071957876451164182) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 1117002667811340360) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8633941019886220738618) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 6272559592575707807752) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161176) (lf 1071957877524906022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5972860937) (lf 12080873524) (lf 5972860937) (lf 5972860937)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244826) (lf 5682263784414951669772) (lf 122060489244826) (lf 122060489244826)) (lf 3227927)) (node (node (lf 1008894837821505680) (lf 8486322023603420708908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926223028272) (lf 1080992568462671978) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 6051207677487115059220) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 14631141420) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 1103492968507588616) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 828759098391920660) (lf 2040037) (lf 2040037))) (node (node (lf 1206973497100812292) (lf 819754097556504628) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102816082649251) (lf 7896071254737473241142) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399305) (lf 1103503965637296166) (lf 14027399305) (lf 14027399305)) (node (lf 16175177937) (lf 828755800259641370) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 1080987068354396218) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 6272586614173472079880) (lf 14698569923) (lf 14698569923)) (node (lf 140753998954686) (lf 909820589123387434) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 8043618172539944263818) (lf 1026926278626541632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 131955757547606) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099679) (lf 7305586270103599759372) (lf 122610245099679) (lf 122610245099679)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 1026943871886327852) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 1103469879568367636) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 8191048005539336503318) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 1026920779927552054) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 128655075131446) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 134702925807678) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 891800693055733792) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 131956026204272) (lf 85771907383428) (lf 85771907383428)) (node (lf 12148170899) (lf 126456722931776) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 108863999901766) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 15034171548) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 7010501415318493364236) (lf 6913040483) (lf 6913040483)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 100066028249142) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1008911881727377460) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 1103490770423824406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 828755799991205910) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695919) (lf 963875882433953856) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1080987068085960758) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 828755801064947750) (lf 2040055) (lf 2040055))) (node (node (lf 963857191810515078) (lf 1080992560946429963) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098979476296319124) (lf 1080987068757049408) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729175) (lf 7674728314962298044424) (lf 729175) (lf 729175)) (node (lf 3178765) (lf 936856480538820676) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 7379508371979579588652) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 125359359737956) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 1071957875780075532) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567))) (node (node (node (lf 1630343) (lf 131951865421936) (lf 1630343) (lf 1630343)) (node (lf 1515685) (lf 8412679166894570913844) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 1103512761327796256) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943823) (lf 882787996242837526) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 1785995) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 9150485882748046737466) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 7674512142180183867400) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 7674737338654227218470) (lf 2105589) (lf 2105589))) (node (node (lf 1261056276323024904) (lf 1053941279321047092) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015642841239) (lf 9150548940839411433544) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 175926222913568) (lf 8855491123045232099428) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 7453160227091591118868) (lf 15504007335) (lf 15504007335)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1103512759717183496) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 855765298966937620) (lf 2040009) (lf 2040009))) (node (node (lf 95118293049477) (lf 963869282075574283) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 8633941017687197483062) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1486246156383641610) (lf 134702523875376) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 141303419117745) (lf 7453277323980437848090) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013756563) (lf 1026938369496236043) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 8634112156672061128762) (lf 132504104607889) (lf 132504104607889)) (node (lf 679957) (lf 8781343808202534502408) (lf 679957) (lf 679957)) (node (lf 2105585) (lf 1071957878195994672) (lf 2105585) (lf 2105585))) (node (node (lf 86322065875085) (lf 1117002669220626504) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 15705260138) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038111) (lf 8781325796003048243212) (lf 14967038111) (lf 14967038111)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 8634103141776224976940) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 134702523645972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458493610) (lf 6493974572352735019030) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 12482723851) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 1008923976489680950) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 1103503967650562116) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7010528450110397169700) (lf 1728691) (lf 1728691))) (node (node (lf 98966516703364) (lf 125359358771211) (lf 98966516703364) (lf 98966516703364)) (node (lf 12550824099) (lf 981902379396546624) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 765686709349597192) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 999910180299456586) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 136354072854648) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 1035947775424774230) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 7453232280287582666764) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 1277963) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 981894682009731124) (lf 15503646887) (lf 15503646887)) (node (lf 127007486173379) (lf 1103512760656707606) (lf 127007486173379) (lf 127007486173379)) (node (lf 110620845065368920025317422) (lf 7453277321781414592534) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 13422911560) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 8855464076158700388406) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 630578720528236552) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7674638259462424887334) (lf 2023639) (lf 2023639))) (node (node (lf 2214780949) (lf 11544002604) (lf 2214780949) (lf 2214780949)) (node (lf 1499191) (lf 9150611986836148224064) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 891787498916200456) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 999907975236354118) (lf 3293453) (lf 3293453))) (node (node (lf 106113677910173) (lf 8855247897879028072492) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325111) (lf 136354476015736) (lf 12819325111) (lf 12819325111)) (node (lf 1603336999258325028) (lf 7453376395475658784780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260743))) (node (node (node (lf 900799099506311300) (lf 810742500255236140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515657) (lf 1053962171652587572) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 1103486373316771876) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855513644349823500462) (lf 936831191771381782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879587985) (lf 1835147) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 125356808634426) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322158224) (lf 5903633718300100444168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249001711) (lf 828759099868315690) (lf 17249001711) (lf 17249001711))) (node (node (lf 1270031589404983306) (lf 123157517402166) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925158) (lf 1117012567778066504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312102153994270) (lf 7231790286609372577804) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3277089)) (node (node (lf 2886000675) (lf 9150422824656682041388) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 1103458883646619656) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 6272586620770541846548) (lf 15503777959) (lf 15503777959)) (lf 3211615))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 7896107278036934131756) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620231053472) (lf 1103473177297993736) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16711999717) (lf 6493992585651732906004) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 963864884028997643) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8855464075059188760628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1103503965503078436) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723467824) (lf 6272631660065350516762) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1812111379) (lf 15436177510) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 981902378993893434) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 101166478983210) (lf 17248805055) (lf 17248805055))) (node (node (lf 102814874558611) (lf 119859250954298) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 9150639012831959007304) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025162959) (lf 8191020978444014092300) (lf 123710025162959) (lf 123710025162959)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8855401020266358947884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8338874188302428700867) (lf 1103473177566429196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 936830092259754004) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907278172292) (lf 1116991672963498036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131685) (lf 8855337975369133785142) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 134703329247300) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 172051) (lf 1117010364661170262) (lf 172051) (lf 172051)) (node (lf 3557187603) (lf 8486403099391829803072) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257321074708) (lf 7305631303900850290696) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17249018049) (lf 8781587024572645507120) (lf 17249018049) (lf 17249018049))) (node (node (lf 87971467526284) (lf 15704752234) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276715) (lf 15705309290) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345375905) (lf 7231817308207136849932) (lf 141302345375905) (lf 141302345375905)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 981884786404933684) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 1103512760522489876) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 6493992586751244533782) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433739) (lf 123157785698362) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 1026940574022533174) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 134704133767248) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 101166076330020) (lf 2023543) (lf 2023543))) (node (node (lf 5838725143) (lf 1035953267681312868) (lf 5838725143) (lf 5838725143)) (node (lf 169328347856916) (lf 9150548936441364922432) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553951430) (lf 891813890416492552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1035953269090599012) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 1117015867252473942) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 765688908372852748) (lf 15369789635) (lf 15369789635)) (lf 3473723))) (node (node (node (lf 73735) (lf 15033663499) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 15033860148) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 1103475377931894816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 891813891356016662) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 1035937874518523976) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 981890284365807674) (lf 12819243183) (lf 12819243183)) (node (lf 1513271052884099088) (lf 5903624711100845686792) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2039929) (lf 936849888703545382) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 1116987276057837612) (lf 5972877321) (lf 5972877321)) (node (lf 11437512780695877238806) (lf 125357748158536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 999873890375893000) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 123708011454621) (lf 981884785868062764) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084410014100092207262) (lf 1117021365079048298) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 8781559983183671934988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244363)))) (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 8855337969871575646252) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1103486371437723656) (lf 5033730115) (lf 5033730115)) (node (lf 1892553) (lf 6494019607249497178132) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 1035922481355735084) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 8412553067204515938358) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 1103489671985922086) (lf 14027399365) (lf 14027399365)) (node (lf 17248952559) (lf 6494001596149522546714) (lf 17248952559) (lf 17248952559))) (node (node (lf 10134659219) (lf 16107266160) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1026943872825851962) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 5903651732698609958920) (lf 14698602707) (lf 14698602707)) (node (lf 16040845503) (lf 7305793452179133595690) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073868947) (lf 1116994972639232058) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 125358687682646) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 6124994649384040972300) (lf 15101321375) (lf 15101321375)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 1053962171115716652) (lf 15369281699) (lf 15369281699)) (node (lf 6778593349) (lf 1103489670241091596) (lf 6778593349) (lf 6778593349)) (node (lf 131407546245291) (lf 6493947550754970746902) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 1351106279510458404) (lf 15033876534) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053962173196812426) (lf 16443179096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007251) (lf 101165807894560) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 126458468065382) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 14631305280) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 738665111585325064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 936856486981271620) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 1035945572509204566) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 136354743648356) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564843680) (lf 8781343810401557757964) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 98966516588596) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 105565196386356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 1103478675795738646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080994218402152620) (lf 7674593214670058078230) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695879) (lf 1080966172666970123) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1026943872557416502) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 5534653800828964536328) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7674737337554715590692) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 1053968765702455398) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 1026943873228505152) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 7305766411889671651336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 1080990364876013670) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 8634112172065223917654) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 891813890684928012) (lf 15504007331) (lf 15504007331)) (lf 3408193))) (node (node (node (lf 1122439) (lf 126454307283046) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 131953475846196) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1103496268653133856) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194319) (lf 855766398478565398) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940489) (lf 14362402902) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595529) (lf 828743704423596040) (lf 132505178595529) (lf 132505178595529)) (node (lf 25233924184) (lf 855775194571587622) (lf 25233924184) (lf 25233924184))) (node (node (lf 5972959241) (lf 123157383184436) (lf 5972959241) (lf 5972959241)) (node (lf 101717107859607) (lf 981902379933417544) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 5903624713299868942348) (lf 122060489179290) (lf 122060489179290)) (lf 3277079)) (node (node (lf 1008911880453079196) (lf 8633895976193365557292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 175926223028256) (lf 1117021365481701482) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 6124994653782087483412) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 15033794604) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713411) (lf 1103496267042521096) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 936849887495585812) (lf 1876169) (lf 1876169))) (node (node (lf 9887652990688889487364) (lf 900818890580885556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129205167055019) (lf 981890284097372214) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 1103512761730449446) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057660081) (lf 7453250302382673575962) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 119861129830486) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8486529196882861523002) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 6493947543058389352456) (lf 14698569875) (lf 14698569875)) (node (lf 140753462083774) (lf 936842186887659562) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 8043618172539877081226) (lf 1053947876390813760) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 1835226) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 7453160222693544607756) (lf 14967070927) (lf 14967070927)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 1053965469650599980) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1103472078591655956) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411765419) (lf 8781343815899115896854) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 131953610063926) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 936836689329520672) (lf 2023603) (lf 2023603))) (node (node (lf 98966516703378) (lf 136354072715384) (lf 98966516703378) (lf 98966516703378)) (node (lf 12550856883) (lf 128655746220096) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 747672310840082440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 999907981276201030) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 125358956576868) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 738667310608580620) (lf 7181475939) (lf 7181475939)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 102265051471930) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 8412580087702768582708) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497987) (lf 1103496267982045206) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856897071) (lf 7674611229068567592982) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7600842271574581133446) (lf 119859652853767) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1117015865104990262) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 7231754255613330292744) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 765703202024013862) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 1117024658312331376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 8486529200181396406336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 882780299661443080) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 1071964470836396100) (lf 3195149) (lf 3195149))) (node (node (lf 4362346527) (lf 98967589650476) (lf 4362346527) (lf 4362346527)) (node (lf 12953575583) (lf 126458871365734) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7453340366678639755276) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 4899020805) (lf 136349911933048) (lf 4899020805) (lf 4899020805)) (node (lf 1351817) (lf 8855401024664405458996) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 1103473179177041956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943791) (lf 7674737329858134196246) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 1835015) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (node (lf 132505178546321) (lf 666607517547266056) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105581) (lf 891803991590617126) (lf 2105581) (lf 2105581))) (node (node (lf 1261056276323008520) (lf 1116991674104348724) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105015642742935) (lf 123159933681736) (lf 105015642742935) (lf 105015642742935)) (node (lf 192420910907422) (lf 6493920523659648335884) (lf 192420910907422) (lf 192420910907422)) (lf 3244315)) (node (node (lf 2617548835) (lf 981886984891351084) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 9150639028225121796196) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911047) (lf 675621313871790100) (lf 16040911047) (lf 16040911047)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 981902378054369324) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161600707) (lf 1103463281961631756) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664420122824) (lf 882786896731209748) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 6346382602072256233604) (lf 1026919677798285323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 8855301946572114755638) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12175328513094792527882) (lf 1103489672657010736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107209818288) (lf 8781442897289941483546) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 8855491099955487916090) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 729157) (lf 6051252706886319079432) (lf 729157) (lf 729157)) (node (lf 2105569) (lf 7305793455477668479024) (lf 2105569) (lf 2105569))) (node (node (lf 88521223348365) (lf 1786012) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 16107913328) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8265145767599913156766) (lf 6051225687487578062860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 9150611975841031946284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 1103489670777962516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062978719843958954) (lf 828750302432985110) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 963872583899070522) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 8412679167994082541622) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 1103496271203270726) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 765702102512386084) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 126458870685798) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8412679173491640680512) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068487) (lf 7231916385199915925512) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 114361558040656) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 125359359230052) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148527) (lf 1053962173934288982) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 7674593209172499939340) (lf 7181459523) (lf 7181459523)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 1278091) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 8486403092794760036404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 1103472078994309146) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143666798638) (lf 7674638250666331865110) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473613) (lf 963880280480464968) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 8855473083357955145782) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 8190984947447971807240) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023607) (lf 855785095410728998) (lf 2023607) (lf 2023607))) (node (node (lf 1543675913) (lf 963864888726962220) (lf 1543675913) (lf 1543675913)) (node (lf 30239992635415) (lf 8634112159970596012096) (lf 30239992635415) (lf 30239992635415)) (node (lf 729161) (lf 8191246156226359771144) (lf 729161) (lf 729161)) (node (lf 3326221) (lf 1071965570348023878) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954589) (lf 9150395803058917769260) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 1053967671760863332) (lf 12819325103) (lf 12819325103)) (node (lf 195719848296484) (lf 891789697939456012) (lf 195719848296484) (lf 195719848296484)) (lf 3293511))) (node (node (node (lf 1138699) (lf 819749699509993516) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 1080983769416859700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 1103489671851704356) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974385) (lf 1071939182068957206) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360086160) (lf 6051207670890045292552) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249001695) (lf 7674638261661448142890) (lf 17249001695) (lf 17249001695))) (node (node (lf 1270046982567772170) (lf 1035927980323160118) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653869361651925142) (lf 1117015866312949832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 7305577262904345001996) (lf 123710025195735) (lf 123710025195735)) (lf 3178789)) (node (node (lf 3422871587) (lf 105564659515436) (lf 3422871587) (lf 3422871587)) (node (lf 141300197630113) (lf 1103463281693196296) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 6272613642368306118676) (lf 131407143526599) (lf 131407143526599)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 981894681472860204) (lf 15235063971) (lf 15235063971)) (node (lf 1153027619828400288) (lf 1103475376321282056) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892581) (lf 738671708655091732) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 119858311290924) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 9150666023434607001652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027399367) (lf 1103512761596231716) (lf 14027399367) (lf 14027399367)) (node (lf 16175194349) (lf 6493992588950267789338) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 15704342539) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 8412679170193105797178) (lf 12953460911) (lf 12953460911)) (node (lf 712787) (lf 7231799291609604079624) (lf 712787) (lf 712787)) (node (lf 16577847519) (lf 999900283755282474) (lf 16577847519) (lf 16577847519))) (node (node (lf 120407060603027) (lf 123157785837626) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 9150666034429723279432) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 8781316788803793485836) (lf 15101321431) (lf 15101321431)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 9150548925446248644652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 1103478675124649996) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 1071938082557329428) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 900819990092513334) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 134703463465030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 7453250305681208459296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3556941843) (lf 125358956118023) (lf 3556941843) (lf 3556941843)) (node (lf 3959873587) (lf 8855337980866691924032) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 720650713075810312) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 909831590682116158) (lf 17248952545) (lf 17248952545))) (node (node (lf 1302559) (lf 16107405424) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 16107962480) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668560) (lf 7305604284502109274124) (lf 140752589668560) (lf 140752589668560)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8855256909476329340980) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1103469879702585366) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 738672808166719510) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1026922976333217803) (lf 1695883) (lf 1695883)) (node (lf 1062944631225090188) (lf 1035947773277290550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 134705073340504) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1071957877390688292) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 1053967664244621323) (lf 5838921751) (lf 5838921751)) (node (lf 1387137825643986964) (lf 1026940574693621824) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917328870719638) (lf 936849886690279432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3383707) (lf 7305793463174249873470) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1053967667600113764) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 8486529212276024311894) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 828759097855049740) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 188423) (lf 15033663627) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 125356405981236) (lf 1450151) (lf 1450151)) (node (lf 8486466157489772093574) (lf 1103478676466827296) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192090831) (lf 909828289865531414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288604689) (lf 1053952273028038728) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1008911882130030650) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540187664) (lf 6051198663690790535176) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 206716307161176) (lf 101166210547750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214764553) (lf 864790094971142196) (lf 2214764553) (lf 2214764553)) (node (lf 101717107957911) (lf 126457259802696) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1071931485487562760) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 123708011454609) (lf 1008906383632285740) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1117024663613931632) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150485875051465343020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 1103489669972656136) (lf 5570601027) (lf 5570601027)) (node (lf 16175112393) (lf 7453250299084138692628) (lf 16175112393) (lf 16175112393))) (node (node (lf 1155085) (lf 1053936877918584843) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 7379562420672666271798) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 1103496269055787046) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194321) (lf 828753601236353050) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 1035951072080609338) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 6051225685288554807304) (lf 14430134467) (lf 14430134467)) (node (lf 140753999085790) (lf 882798991359115306) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 6862900449933387776138) (lf 12886179904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 126458199326806) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099727) (lf 6272568601973985820684) (lf 122610245099727) (lf 122610245099727)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 1080983768879988780) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715013) (lf 1103496267310956556) (lf 55530236715013) (lf 55530236715013)) (node (lf 130307900137643) (lf 7010456384819777716246) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647179) (lf 119858982346806) (lf 647179) (lf 647179)) (node (lf 1351106279510458380) (lf 125356540198966) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 134705074077790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 7305793446681575456800) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 128657491288170) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 15033958464) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 107764488273988) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 1053959971018719318) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 128658296356966) (lf 104466155389082) (lf 104466155389082)) (node (lf 140752589553824) (lf 7453205258689818394636) (lf 140752589553824) (lf 140752589553824)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 98966516621364) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 7896071253637961613364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 134702523662358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 747680007421476886) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1035951071812173878) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 5682227753418909384712) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 891802892078989348) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 1080990363466727526) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 1035951072483262528) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 855758701897170952) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 891820484265033796) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 1080992563899269226) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 9150621006130030886998) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 936849886958714892) (lf 15772442819) (lf 15772442819)) (lf 3440961))) (node (node (node (lf 1237127) (lf 128653330300939) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 136351522422836) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 134700912541728) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194287) (lf 8191210135125922136086) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 1785863) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 981894682412384314) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353743) (lf 7231790284410349322248) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018041) (lf 7305793449980110340134) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261056276323024916) (lf 1026919681556774964) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 135802102669463) (lf 1008923977697640520) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 6051198665889813790732) (lf 120410617757850) (lf 120410617757850)) (lf 3490073)) (node (node (lf 1008911880453079184) (lf 8855256905078282829868) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047604256) (lf 1117024664016584816) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400238163494748198) (lf 6272568606372032331796) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 134699301928968) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 101165002588180) (lf 2040049) (lf 2040049))) (node (node (lf 1206988890464952330) (lf 12080021515) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 129205167022243) (lf 8412580088802280210486) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 134702523826218) (lf 1663051) (lf 1663051)) (node (lf 17248952529) (lf 7674611231267590848538) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013723795) (lf 119861129863254) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 8634103149472806371386) (lf 12953460881) (lf 12953460881)) (node (lf 981902380672499858) (lf 7674539163777948139528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 135255903944894) (lf 936849889374634032) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 88521223397525) (lf 13423050824) (lf 88521223397525) (lf 88521223397525)) (node (lf 1116998273120780468) (lf 15302606948) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967070879) (lf 7674521151578461880332) (lf 14967070879) (lf 14967070879)) (lf 3260715))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 1080987067414872108) (lf 15369412773) (lf 15369412773)) (node (lf 125357748953282) (lf 1103473178103300116) (lf 125357748953282) (lf 125357748953282)) (node (lf 1071986469458690250) (lf 6051252714582900473878) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 1080963973643681803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 136351656640566) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1103496271069052996) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 98966046916740) (lf 125359358771207) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282388643) (lf 131954281152576) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7231889363602151653384) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 1071965575314260038) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 126458468204646) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 123159933796438) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 6272640659568023879692) (lf 6778806339) (lf 6778806339)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 102265051504698) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 8486367063997741006900) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 134700241453078) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833871) (lf 765694405930991638) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 8486529194683838267446) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7305541231908302716936) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 8781415882289246978086) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386419851398) (lf 810742501396086828) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1098977826827436180) (lf 8634103152771341254720) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 8781532959386884407304) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 936857580050448454) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 7896017206044386557996) (lf 4362346513) (lf 4362346513)) (node (lf 105015911309487) (lf 128657894621290) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848542276) (lf 7305793435686459179020) (lf 195719848542276) (lf 195719848542276)) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 136349911965816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515697) (lf 123159933517876) (lf 1515697) (lf 1515697)) (node (lf 48933166964745) (lf 1103475378200330276) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 891795195497594902) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 1835143) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 14631256122) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 8781316786604770230280) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 936839987864404006) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 12215091254) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 1035947774485250120) (lf 135802505322647) (lf 135802505322647)) (node (lf 192420910841886) (lf 828743704692031500) (lf 192420910841886) (lf 192420910841886)) (lf 3277083)) (node (node (lf 2885984291) (lf 1008908582655574060) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 9150666049822886068324) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911015) (lf 8781325800401094754324) (lf 16040911015) (lf 16040911015)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 1008923975818592300) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1103464381473275916) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 1026919680415924276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633913990596238000266) (lf 9150449851752004452406) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439491) (lf 1103496269726875696) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 101165405241370) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1053959969609433174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 729109) (lf 6493974564656153624584) (lf 729109) (lf 729109)) (node (lf 2105537) (lf 882802289893998640) (lf 2105537) (lf 2105537))) (node (node (lf 87971467575444) (lf 1835164) (lf 87971467575444) (lf 87971467575444)) (node (lf 1414164371814629402) (lf 16644784248) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345490641) (lf 6125012663782550487052) (lf 141302345490641) (lf 141302345490641)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8855473077860397006892) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357547602052) (lf 1103496267847827476) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071985919098699946) (lf 720658409657204758) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 119859250782266) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 8486466144289054965814) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 134703462678598) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 7010555471708161441828) (lf 2040053) (lf 2040053))) (node (node (lf 3691175955) (lf 128657893703691) (lf 3691175955) (lf 3691175955)) (node (lf 1482805) (lf 8486466149786613104704) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 1071971072872398928) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 126458870857830) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148511) (lf 1117012568717590614) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181459491) (lf 828755799320117260) (lf 7181459491) (lf 7181459491)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 117658214293590) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 8855337974269622157364) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 1103473178505953306) (lf 127008023109831) (lf 127008023109831)) (node (lf 13503521126143398363182) (lf 792716003695263766) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957261) (lf 119860190306376) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 9150666024534118629430) (lf 7449600047) (lf 7449600047)) (node (lf 62127843385361) (lf 8781280757807751200776) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 882806693175001126) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972877333) (lf 123156846313516) (lf 5972877333) (lf 5972877333)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (node (lf 991321) (lf 8781541966586139164680) (lf 991321) (lf 991321)) (lf 3162383)) (node (node (lf 123708011454623) (lf 7379517379178834346028) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 1080989269525135460) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 8781541968785162420236) (lf 15369789637) (lf 15369789637)) (lf 3342663))) (node (node (node (lf 106507) (lf 837764092583575563) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117012566435889204) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1103492970386636836) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202705) (lf 15301640203) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 128655343566906) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670224) (lf 6124994647185017716744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249001663) (lf 792726998811541546) (lf 17249001663) (lf 17249001663))) (node (node (lf 10404224882845061103626) (lf 1080963976596946998) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076626847213796245654) (lf 8634103157169387765832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (lf 3195173)) (node (node (lf 6644097059) (lf 981890283426283564) (lf 6644097059) (lf 6644097059)) (node (lf 869299194036617376) (lf 1103464381204840456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941383) (lf 828750302298767380) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1103478674856214536) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 828753600833699860) (lf 1974503) (lf 1974503))) (node (node (lf 1269899) (lf 123156845395979) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 1103475378334548006) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192107217) (lf 738675007189975066) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 8634040099078023069754) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 7305586267904576503816) (lf 5839151171) (lf 5839151171)) (node (lf 16577847487) (lf 1071957877793341482) (lf 16577847487) (lf 16577847487))) (node (node (lf 120409073885339) (lf 1026922980091658298) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 14631485526) (lf 12953526455) (lf 12953526455)) (node (lf 123710025162911) (lf 5682272791614206427148) (lf 123710025162911) (lf 123710025162911)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 123159933452332) (lf 11611185315) (lf 11611185315)) (node (lf 4899512387) (lf 134702523580428) (lf 4899512387) (lf 4899512387)) (node (lf 1630361895557480490) (lf 6051225692985136201750) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 134703731900490) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023669) (lf 765699903489130528) (lf 2023669) (lf 2023669))) (node (node (lf 172037) (lf 125358956437604) (lf 172037) (lf 172037)) (node (lf 3691405347) (lf 9150485886046581620800) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 7231862342004387381256) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952513) (lf 104465953390654) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214846491) (lf 16644276344) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 16644833400) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 7453178237092054122508) (lf 123709957996704) (lf 123709957996704)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 109960223064075) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 102266661453876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1103472078725873686) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177901) (lf 6494001593950499291158) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 1035930177937129530) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 1053962171786805302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 134706147213400) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7305793448880598712356) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 1080989262411497483) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 1035947773948379200) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951382) (lf 101164197281800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 882809986475393086) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1080989265364385892) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 8634103164865969160278) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 7453277316283856453644) (lf 15772475619) (lf 15772475619)) (lf 3350935))) (node (node (node (lf 319495) (lf 125354795655268) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 126455917625396) (lf 1515687) (lf 1515687)) (node (lf 8486466157489704943750) (lf 134702523744288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090799) (lf 101165136805910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 1080973870792310856) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 8412580091001303466042) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884049936) (lf 6124985639985762959368) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 25233924214) (lf 999900283486847014) (lf 25233924214) (lf 25233924214))) (node (node (lf 5972959253) (lf 900818891990171700) (lf 5972959253) (lf 5972959253)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244874) (lf 5534689831825006821388) (lf 122060489244874) (lf 122060489244874)) (lf 3326223)) (node (node (lf 864779649745649808) (lf 8412535047308448284716) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 1053967672163516516) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 117659287601196) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 1974501) (lf 765693306419363860) (lf 1974501) (lf 1974501))) (node (node (lf 9887652990688889487364) (lf 1116987274916986924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129205167038635) (lf 105565330604086) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 134701315194918) (lf 13490495625) (lf 13490495625)) (node (lf 132507191877809) (lf 6494019610548032061466) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 16643981323) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1053965470590124090) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 6125012661583527231496) (lf 14430134419) (lf 14430134419)) (node (lf 140753999085758) (lf 891806190613872682) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 8043492070650799079562) (lf 119859653607488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184565) (lf 128657222615126) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070935) (lf 6493929530858903093260) (lf 14967070935) (lf 14967070935)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 1117012565899018284) (lf 12148121765) (lf 12148121765)) (node (lf 6778560517) (lf 134699570364428) (lf 6778560517) (lf 6778560517)) (node (lf 131407411962059) (lf 7674539171474529533974) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385031) (lf 119858982379574) (lf 385031) (lf 385031)) (node (lf 1351104630041640972) (lf 126456051843126) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 134706147819630) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 882793493800976416) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 128657491320938) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 936857586492899398) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 1080981568782991446) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 131956831289446) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859683) (lf 720652912099065868) (lf 1859683) (lf 1859683)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 100066028216374) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 981890283963154484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1103489670912180246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856929895) (lf 6494019608349008805910) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1053965470321688630) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 6272523563778688778248) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 936838888352776228) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1117019160485757030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319140) (lf 1053965470992777280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901719) (lf 7305793433487435923464) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 8781541999571487998020) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 1117021360918298730) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575607) (lf 9150666042126304673878) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 101164465717260) (lf 15772442787) (lf 15772442787)) (lf 3522881))) (node (node (node (lf 1368199) (lf 128653330571370) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 981902378591240244) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1103503965234642976) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943847) (lf 7305793441184017317910) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456909) (lf 1785867) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8633977048683239768122) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353737) (lf 7305577260705321746440) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153058410315284664) (lf 882796792335859750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1261056275651919880) (lf 1035926880811532340) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105015642841255) (lf 8486466154184659615816) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 6124985642184786214924) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162395)) (node (node (lf 1008911880453062800) (lf 9150404810258172526636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1441187619047604256) (lf 8634112179761805312100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007367) (lf 828744804740546580) (lf 15504007367) (lf 15504007367)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 128654404042796) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235326147) (lf 1103503963624030216) (lf 15235326147) (lf 15235326147)) (node (lf 1974473) (lf 1071957876316946452) (lf 1974473) (lf 1974473))) (node (node (lf 95118293082253) (lf 12080734260) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 8486367065097252634678) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1486230763019452426) (lf 134701583630378) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16174948529) (lf 8781415875692177211418) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 123159664713814) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 9150611983537613340730) (lf 16174817457) (lf 16174817457)) (node (lf 680005) (lf 693629115311538184) (lf 680005) (lf 680005)) (node (lf 2105593) (lf 101166881636400) (lf 2105593) (lf 2105593))) (node (node (lf 88521223397517) (lf 963880281889751112) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 15436824678) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 675616915825278988) (lf 14967038159) (lf 14967038159)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 1117015864433901612) (lf 15369281669) (lf 15369281669)) (node (lf 109964384813188) (lf 1103478675661520916) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071986469458690218) (lf 6272613643467817746454) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 900822189115768890) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 981902378725457974) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 134703328460868) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 828755800930730020) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 125359359058020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 7305676339897124077576) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 936859785516154954) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 128657491460202) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 1026940576170016854) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806307) (lf 828753600296828940) (lf 6778806307) (lf 6778806307)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 109961632866376) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150449850652492824628) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 1103503964563554326) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076833839) (lf 7305703369191469744150) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 13422362635) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8634103147273783115830) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 7674476113383164837896) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 828759099599880230) (lf 2023655) (lf 2023655))) (node (node (lf 7896026205551422750854) (lf 837764099160358956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098979476296204436) (lf 8855464081656258527296) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901719) (lf 7674737322161552801800) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 8191291226307494019142) (lf 3260685) (lf 3260685))) (node (node (lf 1297071879269629968) (lf 981883686356418604) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 105015911309471) (lf 131956429504624) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542244) (lf 882782498684698636) (lf 195719848542244) (lf 195719848542244)) (lf 3227975))) (node (node (node (lf 13490069641) (lf 810742494416699403) (lf 13490069641) (lf 13490069641)) (node (lf 1450121) (lf 1035947773143072820) (lf 1450121) (lf 1450121)) (node (lf 48933703852101) (lf 134702523777060) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 909809594007109654) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940553) (lf 1835019) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 15033909306) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670280) (lf 5682272789415183171592) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17181868268) (lf 999890383050309670) (lf 17181868268) (lf 17181868268))) (node (node (lf 10404224882845061103626) (lf 963870386285101110) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7010591510958326464662) (lf 1053962172994764872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576312102153994270) (lf 7010429357724455305228) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3178785)) (node (node (lf 3422855203) (lf 8633913990591875072044) (lf 3422855203) (lf 3422855203)) (node (lf 141300197744801) (lf 9150639029324633423974) (lf 141300197744801) (lf 141300197744801)) (node (lf 16577781959) (lf 6051225691885624573972) (lf 16577781959) (lf 16577781959)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 8412679162496524402732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1103469879031496716) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 891794095985967124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774698310208405636) (lf 1053941278180196404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913991695749628042) (lf 109963377180726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461699) (lf 134701986283568) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 8191210137324945391642) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 7896107289032050409536) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 828750301493461000) (lf 5973254165) (lf 5973254165)) (node (lf 17249018097) (lf 891809489148756016) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971467575436) (lf 15302099044) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414162721943142426) (lf 15302656100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 6272586616372495335436) (lf 123710025113761) (lf 123710025113761)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 9150666019036560490540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357748953220) (lf 134700107235348) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177963) (lf 8191075027137100775446) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695889) (lf 119859250151435) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 8855401025763917086774) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1103503967784779846) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 792723700276658212) (lf 2007269) (lf 2007269))) (node (node (lf 5838659603) (lf 131956428857456) (lf 5838659603) (lf 5838659603)) (node (lf 29140480991253) (lf 8634040102376557953088) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 792708307113869320) (lf 135804653068439) (lf 135804653068439)) (node (lf 3482023) (lf 122058139484248) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 128657894113386) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 1026943874704900182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 14631010315) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 117659824472116) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 1103472079396962336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503516619794991923246) (lf 8781442895090918227990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731785) (lf 123158724673543) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 7379562422871689527354) (lf 11879702699) (lf 11879702699)) (node (lf 1513254010252492816) (lf 5534689829625983565832) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214780937) (lf 1026915283510263852) (lf 2214780937) (lf 2214780937)) (node (lf 11437512784544503578662) (lf 14631370824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 936823495189987336) (lf 8120901705) (lf 8120901705)) (lf 3211535)) (node (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819292335) (lf 1117018066544164964) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 909804096448970764) (lf 15906676933) (lf 15906676933)) (lf 3162443))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1026943872423198772) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 1103496268921569316) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723713616) (lf 6272613645666841002010) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7674638256168252833928) (lf 15301959780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 131953878499386) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 6272568599774962565128) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248936159) (lf 909828291207708714) (lf 17248936159) (lf 17248936159))) (node (node (lf 102815008792731) (lf 12483526714) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 9150611991234194735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (lf 3227941)) (node (node (lf 3422904355) (lf 1008911881190506540) (lf 3422904355) (lf 3422904355)) (node (lf 1153027620231119024) (lf 1103469878763061256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 720657310145576980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p28076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129e04584a68957022c255425b80de096a14fc089053d0a5e04482968533022414c429b81120a6a7b8c0891ee10a76044829c88c301c4230414f80da053a0aac06d02a9055e036815680f301ac03c409b810a026a050c0850141054e036815282a301b40a845e38d7e178a1a8c6c106a10d5e3608356869f1b041a746ef8d7a1bba7b3c0871ecd063e043818e831b021c0c6446380e2118a232c07108c9117e038845e9f271b047c94f9188323e427afc06f1ebd02760cd809ca0db1c6c37b506b85e2406a3c7c78f050541a60de878980da1e22833c5cd0069419603681bd029d3fee16780e507ce0bea3c8cffb0f213e2e2cf8f8aa0c701340758fee813b0214076809ca0c3178421c502b80fe40aa73bc1691ced119e0388466a05705f43ba82849fb3198c3e2c7190e251dd681587748f0f03ec27d43bf85b2019c0d883bf0f0e3f621e0c3c10f0f1e1c41787c49ccb3b841ae8e648fcb1f1c3f2476f907e1dba82fc07d01b60aa4021808ea02f06f40694f73a02e0a123b1c0891ee51236029848c8493019c12440b58ec602d282ec04d01d63fca82dc0fd098e034a82cc0fd20af13240695055806210f2829c30501a5414633e84e0a09f1f4c3a34fa580c63e92826c67b09f5412e24584faa09317a4416880c9fef3fdc05a504785a63f62822c7d50fc321043f047d781120b7c069475d80c602d43ae883f0e8e01d40038fdc86270c4c0694761816a1d743b0883f105e1d1c3eb9045089512b604584aca08b002403a44a98116133c25440938072024a821c74b0f253e9617f8fa51fb140fe2588063081e40fa820c063207f11cc226503d8f16023a7f1cfe301691d9e3b380b4a07702d43ae883f0e8e01d281cc75d016940de18b84029fbb3f74124482d908620b435243bf87320efa81ac74b0f4d40ce1f382fe9fef3fdc1264fe9802e02d47f4872e8f2f1ff43cb4feb821640623eec7c70fb91e2e3c580b48ebf1d7c05a4177873202d47f581769eff02d47bf84dea06302d42728f7f9efe1d72817c7cd07e140b63a587548503020414047bf90861efa815c81b0f2940a63f787c70eb525c63cb87fd0eb11f3641a87cc8e6f1cdc3f747f3825225c239ac797002e1ff439a47418e821fca7e3c48509f51ef67e387bc906b20dc41a47658eca02d23f8c8430fe13e8e19083428f1f1e3c7d182faa04f09d41bc502587d21d163a287bc84bb09741bc50239f960d02810c1e30805407e1908340a03b09d4201501b8996034a3c1c0eb0f05209605d80c11049406603681c906d2053a80bc0b51fd21e4280ac83f0f1d404e41787868e9720bc3a5476980ca02d43b48148a02321143de500f9f961b9a7ccc04f1f311d4e42087529fab3f5417e409f810a027a7f2c6a51fca2002800c08100ce07e48008283201b1e1442087909fef3fdc3c3500b83c6101204fc0f1013d402603390009feb022c254478b8eba20fc3a84783810a013404d473b811613142544737816a1cec3b3472d8f061e2c39687370e8e1f6c7fa50078ec202d27facff500e9401641787d6a0071e2c3fe87daa00307e41244fff811e0bec7fec7531ff721043d24ff98116131406947698ed23fde41787608f571cdc3d54ff5801211327f9c085013d3fc640d877488ff11fc21c4fef810a02727f3cfe70f053fb641f87828ee321043b847d3907e1f4a7f5c7711fd321043af4fe39fc61d920c8c08703211e26085814e8ed71dac40d87889fcf20fc3a34fe5908a20aa7edc0891fb53f8e1238fe18e6e1e2a7efc1e30b55204e42188129fbb1e2c05a87370ec93f6e174829a9fb307e41234fd785f63f5605a87a3107e1d72412c05501351cfe39f88249fa708d47d34193810e064a3ddc7190cd21c3a3a1c7430f751d063a0883a9fa31b143724fbf9f7e1ef27e7c3211f9b1ba41a18fcb90661ec642187b09f931b047e4473d906a1cf43e683e89f930cac1a843898daa1af439183890ddd1f2610180348e8b1d143e44fc78e8a1f241f547b9908a1ee27e2c31f06853f0e0a283609f831b44387476d8e821db27dfc84510613ef627a85ac9f77078c2d647f5908a1fd27dcc3ab075a0ce414c47b3906e1eca183c319060e034a7dbc6850ded3ed601780310ba13ece10582eb05313ec617482969f5f0be40ea83f08a030b9c14c44f789ee02fc2804fad803a00c421b4fab9bae0aa478e4fa987560ebc044820105d20a6208ec53d0a6a04722a5c4190a953e9e360838d069d3e963c18fa3907e1e8a7d0c0bb017e166c36c85489f3f1c7437b4f9d817e033c0f44f9b80e2118436e845e9f3301ac07980789f2f11847cac5ef0bee1aea7c9c32d069d081606280cb0069080e10182050d753e4603884cd08bd3e3e26b80d29f1b1abc35a85469f1713247c4c1c10b353e1e07981bd03d11fde41f87f683df042c09841eb83de02ec0f54f858d7a1b443774f838b3e132427f4f8181f20c6a7bfc83f0fcd152e04584cd094915162a586b10a89168e2d186f69efb079c0f48f7b8e521bda7bcc4c700e211fc2088460891b01ac07b848d00f13dde286850f0d721aac1a78f75847a08b401a4f7385d60a6a7b8c207052d3dbe37385d71edb20cc401c84310053dae27484f101a53da636385570dd13d9e08d818e9ecb1b243744f6385ee1a0a7b0c325076a0e6a7afc20705ce096a7aec2f70555) (q (ReplayFast.packedGroup 6 0x3e41f1839707460e946888d13054a0b2c04a89711a1d343635986b907e606fc8b483a3074a344483785470e16167c13a82711a3234546898d0d05ae037433e80431ff9126625e861f01ba02443a887d1093145d6816808ea2e7022417480d2a2e304640c9516f8e5e1d22687d16b050234340fc825f1a1d45b602f8034a2d707d41538280a2d30f8c178858522cf1c6c38651658b921b7c35d479185960bec3c88280a2c70b2c0fa82a305053ff6154808f1ffa0bf28b0c67d05fd457e0e1811302ad45762698464900b1334402515b838a0e9c17483e2a2b30e9c7d85157857603bc7f95155880a41642d651538b62175a8a8c22f069d453e39186f6a29b142c2b44139821a0632099c139003a04ca8a5c63f0ded201620c84608e3f201440a443f8e3e1bda21ac435004210fa8a4c059082610da8a3c7b70681451635b85e2a2870cb41d7514184760d5289fc23506ad44f639286f6a2771c9427785ac8f37202c3cd5139851e0eba89bc5c10c6944d60f18400a267061c2b451318e4e0c5c202512f90661ba2896c7270ded44ae2e285c30069189635885668627020c040862486070c0c1895129a24616aa893c66d0cd6034c89184f50b55449633680d28f9b1f341f5512383c2076c069512183a216aa156c2f70559447e1788678a23b08d41a7511b87660faa88cc28f0c6d445e14783a8a22b0c841cf511384020a62888c0830102441a887c8351029443618483fea2171c241d55109899213d406951078b66189a882c4d10cf1440e36c87149d3f019c3ed90051fc2401c00782489cdb021407680d29c6301647f74e2d9c5a06bc7364e2d9c6238b40db8e9e9c6306d40d881b91c6139b60d981b11cd944063a987d4a1ff1134827d04f00e9415e0e080fb20ad43f62e386349e3743f478f847b1e3543f623784751e39378e6f185e71bb11a3e172868f21f7132c33c50f9822641922c6c58d21ef142c2b350f58386044c0c64f678ac63d9a879c50b0af6159a878c10d037606540c650a5882214f485250a98c8242a2877c18d0322046c2b34fe380fe019c16c81b11fc5429e3bf90a70e6143b60de83f503d943ae01e8074a0cf173c83345fd8bf617f435d50e98db61c3220ec5850b49106e20e841b0d75439e3ee844a82ef020416a81769ee7020416a83991ee543967f382489e4b1df42bb4e659cca3c92871c417086d0fee1fd86f6a1c3131c2305093837e424a86fc66b0e19437603880d2a1b70cac1a750d989a6119a86bc5e708e61cb480450d589021182869c4b71bc5434625a87dea19f01b40e480d2a19b01547f950cb8b3e07b2864c6d90e36161438850c78396053a862c6710e19430e31f90c18cc618e2847c2d303f2020403390070eca404c3cb908ea17f0c243c1501780da405a34cc6990d261bda85ec71d0e1d42ee0e683e2a1730e640d8817ca16f191c16250b5878e034a82cc2e3039a41627c7c1cd1f1d40ce0fa82832066088a859c1310272043c1a750b18812112a857c66501a541ae0e4806d20d542b620b843a9f1f0bc47c750ab89a614f423250a98b8218ea853c42904494296269845ea0e30a9c83850a386420e6a850c4c708bd427e1a087b10f960fa284ec4c709f11a5634a86910ded0af615e86f6a13700cc21c5099805e08fa84bc12b045200d284ac7030ded420684083e2a127066c0f3509183f23fb480a908f848e0a141ac839707c5423629c8836a117080c11f4e7780ea3f9c8234df19be2056c73b4e218e9601d26f8cdf102c63882844c4d508221182843c6c10d7a0e52842c6a50f5d420e1f186d921030bc4386506f86d241ba83fc7e709bd41f60768ff2a0f700bc08a8351047d41e61cb83e507c541de07884faa0eb190c161478f81020a8c0fa878ea0e703ec0f45043a08601d2838c04303ea0a0c3cb8759011d105e20b84150d753e1638b8f84a0df40640aa8115075e416e1f182f120831c6c36c85850e1940e63dc87aea0671dfc3c95003859a210e06d80430552210a800c0fb09f13ffe1bf81509fef1d4c0484fdd8552023a7d2c34d1f2f016c09a409d80aa02721bfc6e106f10dde1bb86b306fd2116801844c8f1f0b2c3c7484380fa3ffa420c0671fb920fe0338ff6906f01c47cb482f809e04d2415c2cd1f491cb6034872c904f0b3c819481f898615e240ec07120b5206e2599040812701f4049481785a6400203ac06300e9091e033824685070204141417980fe05e20bec07f02f9113e034844e889b01a4226408f80fa023a225c0690895114603484508497019c125424f80ce093a126c067049905260328148892f020c24b449981061262048c07d0121025603e8094850b0204142449b8106126a0bdc07f02f5201641b88048f3b210c3ce4731905e1cc23bfc82f0efd1f7e41f90388e5720fc39547d1907e1f7a3e7c7d10f9d1ede3e887b68f431f443d04811904e205a407c827101d201e41388068d4b2114352480b908a20423ffc84510151f1e3e3881e8ffb1f1c3ff47ef8f8e1fba3fdc7fd10391e063fe87808efb206c3fd477990361de2397c8410e5d1ce6420877c8d4b20ac35240178e72005a399c733002d1cc639880168e5f1cbc00b472b8e56005a823c067208d3ece0448fb28a0302242804fb181123ec27c1c0fb1f05129604584a48147021405143538d820d4a1aac6c106a9) (ReplayFast.packedGroup 6 0x83c1c688690dce20cc40187b1203e227c72f889c90d31a7436488911162407c432c5d710c3201c3da485d810a021c0d047af8f5e214242ac085010e3a5a428c8551c96078c46147af9d061eba3e0c65d0ff61d923d7c38d07263a1474487af07f20fcc0428089010e2144426832510ba21841cf8d9f1d1e1f0415487b38f66407a430c2a10116006c044802b04fe36844378d9b215208fa42ec0c1016e07a40458089219221742ab814510ca09fc1cc886f21522182432c0891ca9218642682a1010a006c044802b047e21a410c8db11d711ebe014801b071a04bc1c98e851d12022c0448851109a1b241928df71bda09fc1cc886f215221a410c901f0f5e1ee41b0814510ca217487988609bdb00a400d812f011237e46fd8ded02c2383a6fcc0891bf238dc0ae8ea69bf305640b38e549bef022c04480871bee42a4437827f1c5237e40ac8e7e9bef2134150801b0056021c11f8869043237dc73e81591c4d36860428087054e0a8c6d04db19b620a9475e4e998116021c2bf856a9d2f078c0cf4e9582522132745c6cf1f853a1643a8e83810a00a400d8087071a04d40d04d9b810a02240438d9b1d060a947424e89818200a40a74e878e3a1c423e1c8110f851d0e1b087430dcd39ee04580892181397e2d985d69cb708bc1624e598d920d8437487438e8620f272bc6c10ded394e3648325068640e41b04e4b810a021c0cf4e478da61bba719c5850b5138be331869a9c571b4c39186ee8413082410586ba9c4b1aec10583ae9beb020416587649be303f427e4de580ce07cc3954ddd882243526e0c4bd081e179c2284dbba29a12b26dac08309761f7a6ccc1f3043d365607c8d93837e034a6c8c0f91b1707040694d879e5a11e479d4d1989aa119268bc697098e13ea68ac1bf05c60fd41f14d1380a201e2688c5db1a1f3db43734d0d8e3616923ccc06d0f3133fe285913299a316cc2ec42d7a2e6034c04383ae800b00141ca82d7037e079c0f6905b04e20d547f58195075e022436c871b19a13386887862299bb1a04667c73f1071332e3e68f6485af1acc1968cce800b06fc0f381ed0da61c8466786ef05ae33fc35c86b7000a0cb41d2833b20de09d430c86090a8e152440284d30e1615ec31e8461004204d40d0808d199633745634ccb874a09e46658d1719ee05746704cff85ae1b4c66781bf03da1c840f383af010e060c8328cd099bb37c466e815b02d239ec30f8e5499bb33740b18ded0c3e37d266ece0f0c3e389266dcd8102c6359a66bc4a50c7933461ed85850e1a16942a284cb21b90b5e0df81ed0e421b4c04485850e1a169483582d70f3301c42a242d78e2e1b4c0df81ed22e616142a284d50e1905ee07d80ed1afd00161f981bf06b21ae43598ccf06764194002817b05ae33423abc2a305010b5e03f806307e61ae43598ccf065a0cec8328cd707460e5c06a80fb01da099c16b85470e16163c3ab8e5b1db23c8c77d81af020e33fc16981f90ee63fc405a902b2026195480447578f3233fc7f881630eae37244b8c03901211e667278d8f1c8e397c01c82d3096e126472c854b21ae395a16bc3f3072a03b407d80d5017e4194667839705ae1c2c2c7879912e206bc66d49719c96365472982cd12e1336e0318cff1fe2058c3ab8cdb0072337266dccff0ee6404c7f8810700fe37946dd8dc119b607e480480b50caa40aa66ec08f054a3c4a3ccc799007233746878cfe99d30b4476a4cdd8072152430c860908c2104466680751fee1d22666c47d08f239c23ccc063199a06bc3cc854b0a9133366668cdb00fe401c3af90130ee233fc6c68d8b1b321e64804854b0bce3642666c4b3096e33342a58ddc99b70b2c1668db4999b12c486947999b1a362c6cc8d93059607e425b867d0c3e0a1432d87c70f310b5e832854682f700141ac83f30d721acc667833b20ca335c1d283a3072e06fc0bd81ed01aa03ec07682d70a8d25c601c82a503f2023c4b8828085af1c2c2c785490a9609c413382d7199a368474c8e8f1d163a6c74282d30c3e41c2666cccd05960b347444ccd99b6367c74b8e951d0600e46664cdb99ba00e466d4cdd82c636a266dc2a5011e1d4480a916b02c63a1a16bcd871c6638a47158e2f1c4e00e416b8ccd8cfa3ff20bdc35907e61ae43598ccf067641940bd400586b20fcc35c86b3199e0cec8328cd7074a09e40028ccb199a33dc076909319c2057468b4cd7837e03e4668c17b03d9333e0df83e322d202f40f64ccb80fe09e435986b907e606fc1cb83a302f607b406a80fb01da332c6688ccf19ae01940d78cff05963fc405a84b5096e336c3858cdc82f716142a340058d6e1acc35686b907e606fc1ac808d1a1a05d4002916907460cb483783950e42151c2a4870b0af609d413886110c2a152c31e86f7057e192a002c3591a1a09e435986b907e606fc0f680bd01aa03e41f1839707460cb419d833920ca05ec67480051a0234ec67f80451a1f3fc43ab8090800b035415282cb012a0014140916b0ea207e43b78cff19f6097c67e4ce981aa0d6405e83e3072e05ec674803700be02443a890150ede33fc6808cfb059645aa67fc1af020e05f2674c0b7017200d4208854882f733fc0d7810702fa3fc43ab8091006e010409a8ce8800b03543ca87971fe21d64047800502f5343613c8d0d07e606fc0f680bd01aa))) (q (q (ReplayFast.packedGroup 6 0x1b40358cef19be33cc297846d19da13ec035806f19ce01c4677802700321a3421c8cf50c02398a678c07119e2388c70e4cf180e201ac6788cee9cc7179c48d4cbb88d2032c05c807100da01ac13a87c11976350c6818d47181211b434c8d4109fe3a6c2d181611a3d32ee3e08469019602e4038806d0d2e13fc65d8f31197f058c7314cbb8f8211a4036846f08ea10ec7968e9b0b46467a3e0c0710f8232ec23a84731e7532ee798847d1e5d21e62b8879900da01ac684852f122d16762ce8cbb197e21e2691c1f91081176e10c834710c2176a65fc46908de11d421d871b227632fa21dc43b196d32fe23a846f08e611a401380191986348c7a84cbb90f2167438d846900e2009c00c8cbf1d5a11ec23e8f4b1976348a756c07108d2009c00c8f55197a11e46918f4c9cdf0b4c8044cbf8b3a01b40388e6f1cea21e465f859f23053a6e06580b9232e13ea737c59d08f621e465f859f1ab63a6c2cf807100da3ab40af8e6e9d37183c74d4d3d817234f26adc0b908d234f606584fa997f11a406580b900e23d6465f847d235a3d5a2cec87908d201c4035859d1ab635646ab84771a9e1c6c0358071181e34f26adc06b08d2009c00c8d5b182a357c2358d530e36348a6adc06b08d211c42368d510e3601ac6098d3d804e0064691d18d0ded1f06038806b1a86351c2388d448b3b21e46ad859d23561f023d2c7390f491f062cf87c09a4311b469e47c180da01ac3e08d0502c234823e0c06b00e201b42368d0702c2348a2cec0b908d2032c27d867b0b3e1674038806d00d6356460a8d091a4a06a48d78cd900fa03643468d6509821f028d7c019013e469632386f69ac31b2448fd00f1f89234648f88d105ee220221dc02700321afc21d4d5b80d601c46ad8d6308e2358460b913b88d2032c05c91ac9283008c00c86c1026924de0c383330755238636d913a90f346cc470894108d2032c05c806f00d615648d28d332356354c235842b1abe24dc27f88790c0245f449d51a591c225042ac91b308d2009c00c843708de11cc23480cb017201bc7a88eef234a46bc27f51b391c2250423480cb017201c403591ab0ab235647a6847908563d5449b860f09fd46c606380b900e207a40f6819b07ca400c6ed518190661ec47e24ef180e201bc77991811de13b2e766847d1d95387670e847d1c3d46be2f386071275388e23a84731c4546b634a84faa35711a40fec027003210da0fdc1fd03f61a928d4c6a5106133c6679847119e1469e35a86af0a9104f616680610eca3f8409e8246a34b3d4443c8f52a3471ec41a351a19ad606a46b3519f9cce057c7554f2b88de3caa8cec46922d1466e0af8df2a33307cc86b5197804e00643228438a317032c013918aa32b103c24b47c180de01ac69980611aca45f416d87c0a3271ec41a051918b621752428c8510dd5463e10c85daa31b177c21c518b8c7e129a8c4d1851a8543fe00a800721fd461e1888404827b050409e8fe8a30b11cc23c8f28a2f31d1c3e9844aa20344040484deb8c921bda470d1791bd623847c28393018e02e40f6861900e201ac01380190c2246146ac846b0876354a8c2c07100da11cc73a918382be3ac2470c61911c145e630c9178a13f0c7c84f518180e201bc035847108fa34c28bfcdb122a545f6038806b1aca179c6ac4eb3a06a0bf26f5d1770196031c05c806d00d607b430c861509fe45e46af8e7902be3aca67ec06f00da01ac8be8cfd02d237aa8bec06f00d6058c0ae8ce6a2f7245c2aa88e0a2f3156c470517787263e128b5cd4702c2340a6fec1591a051dae3b5815f02ca37ba3b5cdfd02b638ea0a4c24f0ed605228b4c0cb017213e28a3c187033945163d88342a27701bc03683d906660e02872c6490476437e8a2834ea1bb01bc036832b06f921e606580b910f1435e16688408e5b1cb412450d58d6a1ae410650d3881211b422550cd83e6430616d82489c43137c71087ea809b01340758078a1270814230507189aa1182837c71921bd416e20984a4a0ab1b6c38750398e621e4c14145638ac6064a7fec50d1fef108435d4139833204e276cc7cd0dd53b5676c8aff1daa432436483d90b0a25f467f8b9a9f9716943cc8f6a9f87034c89180f11e47067c0d1810d03253b661cb8b9b1daa1b0c74c850b0b0a453482090f309a23b6277dc4d10c5e10842534ed9a192410417885850e3638cc2a38799224643d276ac6c717213af61c384009d7305d41ce4ea7825225b274dc027003244ec21c4e978252212a747c06d02a200a40694e899066200c2ea4e878b6616e45d44e858cd23a0e36b870c9cff1b8435d4e7d8daa0e2c3774e7b885639562d985d49c6f1b6c1e78e86868b38dc40385d70d3a1a843738fcb068938de3da8839068a1a7c3734e298de64082713c1bf22e5383e0cf90cd033937ee37085428867193c2dc8620886310c421980349bf3007482a4df79da23b8430f8ee89bdb16cc2eb8db1a28e20226d0c0850112192411d82c49b3f021404483091b3708bc15f48f9845e0d5a461d0e500e91eee36b87ba91630ecc387489f855236f244ec08b010e15aa43cc68d09fd216e43c885a90f718fc73d487990aa23e2434c219203d214641987b11f451ebe1c98e850f5e2144434887b071a21e4448c3250d9221be2ae81291f9921a6184808501120b0c15f86430c92) (ReplayFast.packedGroup 6 0x61c90a42058c1e0812432c865242d2046368870c8c431b347b74205840a20448e589a3092a1c6490388111d0a487438c899f0b6625644ba89a704320c7c3688621068148764cf921d0d8a26828e5c9691023443c8e5918c8c431ed4408870d0c9a1882910ca67243f1b14373521d92b2486e10c85b31edd486610c9217863e0d027fbc41f1fed2efe2a78bbea42b15a435586f6a3930ccc1e183aaa38f1b7c85e51c58d6215a2102c2050e3247148e486f707b61aac2b483a7238e26727f7c0571fdd484e17982c0a38f022c8e584a7004e034c18184f5058639b48e35211898a16922e8c4210ba1483e1d983e8a41b1314268869aa417144c0c58568a4131314253520787b21b6c3885205883213342534205830e15a487f86ab0a26107c145912d0dee129c39280bf019e081404c920383da067a860d0c10e21408e18f9022a4031b6435d51ff8dba17fa8d1d1a30dd147f63508626a3f70e1c1bb4ccb876a332a8fcc717236547de03988e891cb01cc47244ad805e00c414f80d10959475e06680cf23ad44560ba9114a3eb00c40108134a3e700bc0c951f183a20faa8f7c6bd0e421bda8f6c50d006940be81786e8a3d71c942d251e98d921b9a8f3c0fb033d479638d8e82a3c70c0c34d51e189b219fa8efc71d0e1947762dc86c51091476e26882eb23ad476636b85fea3af0a7c01984ac9fbb1b147ee8432a3ab0dec8e9c1c30226063a8e8c0fb09fd46d618491b4a347468c41951cf8a1e1aea8e6c6d120dd1c7e2d9871f1cf5472e8378719238547261ee91c49b0f361c6a3443f8d7a10fa8e3c7250b55471638c871123871a9c37b51c1861e0b1a8a7c6bd229d1c7e38f8626a37f11142f451bd8402178a8ddc309058d46068c08f64a37306ec06951b7862239ca8dac231058d215e0398856840f081c173829ea3671b4438851b186160b1a710c0e31c41425e119909682ef06c40bb4f7383623dca83dc10b20f5458607491608aef12d42bb482b81c220aa8d7c6b70755158e36385629a0b190c68250ed81f243b243cc06710f146b60d9817c9b3300f46cc51ab81ba024268bc0fd1a2d36561718d949c671c6c719482781ca209a40fc1b9103d398e2588e6281b3010406c51878e4e461a8d4c1bd02a144fe1c6913ea33f035c04950618e3a418289bc32d07513f0632091368237071c08d4e478e42391a742c7191d093d9e0e38f669f6718c47d94f718e2e3f02255c2e71ee1028e323863f2306028c05f80a11fe6443c01084aa8147191c31f91831fea129c88780210145460e87091831fe54676303861708c1465e87488c4a31b3fd42538033083e44cc14e5183803e008414c80d1094d45ee379870d0e261ac41d38568a2d3179c396513b830e15aa887c18721ff15a435c83aea1d301fc0409114a1c302f405f82990066129a86bc4d705d6034a860c6b30751223610c82ae911343044448641111943063248643128942f61998378a14f13642d65061879e415281ec6d92179402620d90e09fbb443c3744f5781c21cb2002c3f300093ce619683aa9e0b0a8c7fd4ef589a20bac31986788e5b43fc3964ef18db2142c2c785429d97163c8a64ead8e361c422b1c54f0a0a14ca08dc11b0ac53a6e0f982d9048d3a262e580349ce71c9c34d4e638816125a711c5f320e1387607b849100f1140610385009ab743a41f14d438226406269ec7252349341e0108ffd065604d2682c28f058108960f98247044a33d639c878499e311dc06e84b30aa2434c677d0050fd6137a024c049214d33b6029848f00f1339e36285b11d121b9a65fc0cb017201c403580270032184c30b843d09fa124a424d1a90dcd07f62f390c080e701cc424806d03fa11d423791ab1ce107f6036806b08d2342423681fd1a0925062b484ac92430a043cb8df4827b145435d407380e6056c039815d027923ae38c86f6827b01ac09e884900e611a406380b902b234948d58d5308d6357c49081ed0b3e1e646b1852f11d524864909168827b01ac4a08849235604f46a34cbb9e863ce430f8f04922f0aa40f982cd10863f741f287550efe404c6cc8247067a0d641ca48499092245c0394c5185ee0fc2490c1e3071a3a5a48bc07100da05a40ad8e74909301c403580731092356243cc08103f21cba06cc0d901212126035807100da057468347c1999e19fa3a0c8390dd51cde1ac883e8ddb1cdc271460183e6091a2cec27f1ec1110e3a086ea887704f46a1847b1e5104f623a846d1a8101ce2ce8571197610ec3e08cf100e6110c09e8d0d10f104f622185710f3211a4293917b0f3204f2221c07100d615c43cc806d1ab2341c2948917027b1694376855f124101ce3e0807100da01cc09e847d02c639ca09ec0711de215c40368f551e3e39d407184b5059a06dc1388ecb007a04f48d89182827b031c05c807100c216942d3872903ce066c6ed807d055240f2039c7c10ae21e64037806d097e11d42398ef51cf23c8413881b70a5e0384767884900e607cc86b8443027910ee6288601233a11a423a846f087632fa628c469019602e4038806d19ce31448d64ce78c0211a406580b900e2058c65e91ac997f1c6c37b86911a7925060388cbb08d201bc035802700322504798846f1e5a418413d494180e201b423a8cbe8c0318046ad89410d2918062ce85710f3211a406580b900e2)) (q (ReplayFast.packedGroup 6 0x29e20c1d1650b8a2fac0c18b9915523d9441988031cf6185c5af45c597d649ec8b280250b8a3b545168be1243629ea2e2cbeb24f645944fe85c514f236c451545c5942216cc17b927f004a1c6c2e28a770b0a3a249038a59148610ac3648d0e94ef009438d8a6f0d8e1b9441c883d0e7e1f3c340864d0c9e483c53b527f84321d02907c6d7241e1c3a4fed16517d649ec5278b4913fa0864381527b804a49de360864b20d949be519834ea4bb0ca47f452438a0a2ce20c1c02507b243240c14fbd83c61c940c38fbd1c1d1a261e484030d121c3a914c01b026a2172911c57f226546fe32791bea43b0f248644e898e3616148708e891f95107638d841c99ff15ec67f4a3f947e08645424fab9f563b228e5c0250e52078c8f5819f003e027c2d6517b84c20df28b2cbeb24ba2e72870c3dd02fe0eaa842c42b16d13ea638d91270e193a261ed83a905d61c4a712c3db24860ea25f5c0250e3615fc89d917b23952f56563922314551a7e34f85d6977f1b7435d8bb58b923a22560c18707551d063a085d695030e1c53ac727245128ce1148233006908162869164804b00941028b9e943b40a426f47518fa21d423a0c8070e8124862cb870c90c308cc1aa4025804a498c5c947038e061baa1f8c2cb1241009601284dd030e2ed4012818309ba061c1f8854f0a0a218456089e50b662f52430c02509ba061c4308a7493cb1b245df4861804a13740bf818707920cb489b926f04023e9a012c02515022fac0c1886114662f0456782190a9e408a430cab90b66218410c8a1d13ca153c2828bbe90c3487428d851d10c12fae0128a62950349dc5f58a3717862a0410c908503062b4a5bdc6e50e073db472f43f1a4ee2f62012cb93065a17143609277040a061c79c8fa9075e47ac1ed8f9306aa007c0128033023e389428190e1087a1c0c2c983f10dee192c13c8617233a153493d84431aa63d447a6847316f538960c38f39065a1b047128709226549f633683072472034a93dc42b16c1421618f85b30a0a421293ccf25016948561999215217942163679085242d49de35e820524071c5c9014343863e04a41a1527582ea067284cc05b2131463e2d986229c4b38948f547a18432463c15787a1101146ce38b8f7109ae46ca92ec7170d7a480e30a918d8c961bda8c1c19d033e3ee602a813487e3027c82b819e840b08141f84b6d8ab615445b6420597462e4c0c3832d1d9608147dc86130c0a2e945c48ba717422d84363925ca1c315ac8c6918321c2033c90152738ae214c2938c0cf09f149be1e4913724de0a62102c6450c1a0812937c0d105d640f2936c4d70b3540f638e903d0b361c4a935c6d70e1d49a61d98f70a23b14349004fcd865a3f4a7dcc391223923de28686ba91e701640d048eb85ee1a021f8c61114c62e4c0c383f109bb0f247dc43f187e22e9a26dc4cf094d08161d783ab05d208121f8cb93030e48c476588eb0c26153455c86e910721cfc41e87cf10661ec447b8ba3142623cc5b08b2d174a2e2455582f70a0a0c7c90b8f630d020fc41f4882d1f9a085c10884db09ba0b740d585bb024a3fa2933c839101e17aa83ec19d20fa0682102c2050532499600f8033086d498e2c78cfea4c30bdc39e4ce199c21b9a92fc55b16f5110e2218522a4bb16e43278552a49f0094106829101a51536927854c8b8b021c01591ea8a9b2dec2a68bc28457171411585e2a4b701cc46a5259899e48ea7facff5099e134440852578b72193c311426b880209ac2015255a48e0eac929c1bf033949461d583ad01120ce2920c08701120eb2725c0b7018207b47254183a462060c920524f8aae157c5b65241a46249040bf815086730ce419d8034a49b1ba4925c6c90d8e2a427dcc3ad075602243598fb8a4930f242005247833a068407681eca48b0bdc1f44fb98e3a0f247dc83ad24870bac3874ab98d8e1b2455c524186660f6436d9215070148fe379870e9f670ea47d986baa47b1c741e4871091d71afc32288eaa477104c253523983be100a91bc4d508bd48c619983d9075536c610c8db10a420d12408c7171021464e17b8219213d3dbe7b788330d42464a6d8c2191a22463c34fc69f1b6148ae0ca818ea443172c35d409b80aa03bc04d52158a020ea28f5c3af07560ba414c51cd9eda1b928e3c05d087146f636e86ba90c321846684205840a0a628dbc647236d1cf639e86e687630ccc1d84d0f9a1e39528d1c5051779462e9088ff4a25f04a48d142058b8a46f2051c0a3040a1cec8f54bbf863e20b4897462184b2471a102cb9301470814323917b13460814323917b0de61bd48e69221242a269c37992071d0a028c8c5808b177e16cc10c8620a2f7443c8c684d122f518864d0862112e92efe37992070c8a2efc4cf5215a316022c32389592456284a5dfc18719fe0684915811f177e4852910c6f30dea47347428645092a4882915c6f3246a443c893917aa44329b453289692442443c419827d2455473636891b3239a1c342538efb083e15a41d286ba8aa711142a99230a46b06241ee85690d621c42918d2310dd148ce3ff8830a46320e440785e8a237074488d522f843248b62d886c51edd48ae4099106a4530c5c1ff486190c20d1a913c6df06f9489606681e6a4470864811d0231ec94876374883310061ec46688521068d48568c08acaa397) (ReplayFast.packedGroup 6 0x43c01a510d8e3a0f3c886536587920ffa9b1c3d90c4122c61f4864d1161426e00f909aa6c319bc83052c389ae4b0a9afc6d90b321c429aec50b083d38fe0d781a7036638fa9adc1af034e33e29acc0e1059607d401e82a305f61e9410f53579cf615648e646618b8e19829aac055013d4d4e08681110ad14d461c290daa69f022417592ca979b15445e6527b8d6249ea9a6cfb105324a9c7e0823ea2d313048b4534b81ae01d29a4c1ab01ce1d9a9a3c67909ae1c429a2c2eb053d4d0e2638464a04b3d841da902492931c7496087109147169407d85a8908b1304204846d1089223e26088448d07333c34147a99292223c10c88a28ef3075c3bc87a8a2d745ac0b5815f1ccd3406680816b02be3972680d3431a014bb63b8817899f733ec0b592eca687058469f4cfb9a56058467d534184120a5a99fc4cf20b54cf615282cb05f54cee1048fb0a06b40d417d5339881e12e422653378176033c27d5335898a48ea1cec32507394cce0e581548f2307d41518790a663020416582a31fad4cbe32191eea65b03cc0de81eca6571c842d65329a48e06f40ce52ab82264aaa993c15502a602ec00e8078a64b133420c8466a6473a7c226801180224c8600a8840a63f11c426f52f18c824bc298ec4c30cbd4c6e032806706c54c66026827aa62f191c16053158afe15a2989c10b02a54c460e48154a28b04a48a2530f8afa48442b34f6fa16a44dc3eb83fe8d3f3dbc34e869e9edf3dbc3734eb381c23acc03a530d80be08fa210c6b50ad215b421084daa617133c252520d8d721acc2a34ec18aba3b02332d20d0cca18d2984c23526054c1e2518566a60b0e0c7e453038706436a980c0e9096a3f5a97fc58f21ed3d5e1668f56a0af415c263854285270a4c1438024a5fb06ec0c652fb81d2414229dc53b0a6a082281dc06320754be607482fd09c21eb63f787aca5ef4a9c7d850d3897e434a97ac08905ce034a979c4b9081e112a105c29b052e082c31a43f787ee1bda978c5c10c6d4bbe3318636a5db057c72252eb81c201d2974c2a1011d14b629686a4a5cf171c88c52e5830e1ae41d5510b8d661ac40c3910b2265091612285eaa5c713040f98844a5c318cc25352df86420e72667cccf0dcd4b7621284d909253db68a98f6d1fa145be8b78074a5b71c6482a435f864a0ed41af51198c8644628b0c2d122c1492638e92488cc318fc3304fdf8e523f7a8edc63323b5345e2428d16a353042c8d4491781ae245a893c719224d42461699090908b179c42281fca57f1c6c95f52d980ba3eb409852d7809e01e296ac6d70cee1c3a969c71b0b511a3e3478712a5a3017421b52cf86620d42966c1bf05e21694965c0fb20354b2638782eb1c4a0eb408c818ea58f079496047cd8f9a1b9a892c66b22494b161ff92c385ca3642960c3d307a2034a95fc57f0b554af670a8d4702b6399a8e0c0972381400e78b8ec31b9e400c77252bb810e022c2b652b98296152494c8546a56f078c89852b58d6e1abc1bd52b384a20832958c1e3034516362b3856d0b1a071c06952938376064a8f9c1a3033e04347cb51cf80ba04d247bc6e111ed08f611e92929bfb199c957869a855709fc155457b8af645323b5c76b1a3e37f46754ef985460fa2330c6610c6d3afe36e91ce9d6f021c04483ae913f3be444f8eb69bff47cc14b4dc9811637fa6d9cdb31dfa37241538ebe9b6736cc15182a91b8536ce6d982a51d7546360c2918c9cff142c73f52af85be0b9431b52ad85be0a5a938c0bb24e14aae0e18150a35701148d552a984020a72953c32d06a14a960e18113029d4a8e200919b838a064a6ffc413006933ce71e8dff233633ca950c311058d38f60ac8d0902ca38f20acc15902b6349294fc2e9053d107e20f84a4a53b0df41bc81c902a14a6e40284db0a854a6626984609fff3ffc1bb5297830215a2949cf75250e4a4a94ac6df250a1aea949c12b06a14a462089286a51f0df4946c1170d754a2e31d8667052d4a260958034a50f0cbc1988034a50b0cd419b8034a507132427c520fa41e491a762c55d1d894a06370850f066e1aea93fcdfb0dc249ee35c8378a49f017421b81350656105a914c1810ad9043e08781110d75486e05f80cf03d9483e0e0819c9ee707e47b951cb812e067a8c7d12301a6025c791518d8a2615a27cfc6bf1f3d42d61e290b4a2cb0064013806b00e210f424950378a22129a5b8c55b0aa22dc27dec551179d3b162a88b4296d700a4914454f8ab2153c5b54ec18aa2289275ec549218e150a54cca99028a2cfa744c46f02dd2fae0c3856c97ab1c6c2d286870e191a262d285ad0b12448a2e2ceb71d8a187c76045018822118a16bc4ed09ea0b5a0c1c1830d1240dc0c1868917d62f5428085c522c92f567de80248d13060c75e8501004a060c394916517aa463474485c48a0300940c1872903c6140435686b30dee1a2401281830e5214048c6c6ad231940de012872903c60f0c81b4ebd804a1ca40f183c31d791406012818310aa1ca40f1916521c20f241d4840304fa140416f82990dd6082c10088331026463c32687130b120c549274e89830e472a5f5c0250306078c5ea8be1871a44c25eac183004a29de3948a2b8c96395a0c1c18306660cb48b28a2b14c2290c52cc2191421290e8118aa89457009435c922293fb051473345c597aa)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c6b78117022a02bc0178c1b0d76171c3cac8191ae207e41cc8795050a187c6be8d23006212bc253479582021e547f8817c90330eac14f436786d60d9a2f8c49b072e4f8a1b3c117022a00bc12d8c1b27f6055436e85f10d7502be16488191b0a00bc05783670bea096a1b3c0af27f235cc1678366903302bc16888188ee71c2c6c140af9ade0b646bb82cd1ae64fec01482c9015e4f8466480231b2a0ac69f38d6a815f35bc16d8d8509a235f426a8d7b081e135c6c182d31ae20b346b982d91aee02bc05582c9020200bc3388299053e0ac41cb83a71ada35a40f991ad0ee61cc401e93fc9b7713443178dba8ff34fec6c08cdb02d64f3c6ba8d6b1ad20da41f9901902aa04042928005017a0f8c1cb85770ff21dc48d6452980c601c425a940b27f6306c3ef87e72822336c0458419099a152c93c852508ce14a40aa85ef003a144c94a452980c6502c9fd92790a5250560a88d66a06306b48185413896e0b748035411a81635f425884dea0370b9480d540f804201e2a06c7ef09bd502e07193fca81337746bc540788d642c2a02c35d1d350826104829ea8070a7c1cb817ca803336c66453ff81c24ff21b3c3671aed4fee9fd93fda78233223ecc77d0fb14fee6c08cdb02d606f46b553f984c635d29fbc4d508cd4fd60e48156a7e703e480b53f18962102c24d481984ca35ca3b4cd73049f09d46ba4149873205f2009cd850cfa12dc07485e50592034429284551032359c03281b5001a35bc1738d711bea1fec32e400d836a01941ae800d200e1da48098013049d0036006800f0291206622d8818a51b04549464fe79fce01d29f7c14f1acd3f8e292852f1fc5097e12f8cc8a7db14f46c15031896a40c29f5cd7f02f603dc6b593e999924f9e0b58d80a7cb19f417e53e38c3a0a7a9e9d3d31ad94f8603580f501a54efe0d582cf0fbd09367f3824ca2db121485050f9882e45b270ec1f3059a12cc03480e909ae13446c18d7d010638746b581ad200e40149ee93be9c3b020c259806927ba38743ed90051fc2401c12381b703660d646b390f91ad1097e9ee8d7301d200f403a87470fa6097c6c284d709a2360c6be93bfa7b64bca7f1c1571acd3a3e9df85e70fb63f848664e1d881e12e4979844d1c3a36142f382691add387629293e11d1e359c0de8e1c9d1f14ac6c04e1d81e6054495581551d1e00746b4835905ca0bc417582ef1c3a35cc6bb8d711ade35fc07481f91fc54f8626b93db1b054f7e0718074a7bb11c46c051a585d613443198ef5094e1c6401991a505310dae1b58d74a7b7149c6c0436786ce35d2420c0670ece21043f280150935348e0408d22a7b33f549ea53d78bce13048029013089a456600a81fc9fab03a416d847322d107c6166806710821d947ea81f103f21fec1508d710cb245647d8861d074647aa9eaccc927a709bc6ba53d18ff61fb2210c5c708414f3e6a18d749187000c00788c2a79b49546ba425f9ae60b44074847322d235bc9e6825f1ae94f366b98473096603a46b6803d00ea1d3c3f792faa797099c6ba53c98392053c00e8d8108e211d46bf8e1d19914f1e66493c588ea360292ac1a5278a35ac8328115022605546b481b30362360c6bb83f3000a02f41f1858524aa07aa9e2c1a7254a35a29e1c1fd1af54f0613c8d7490330b7425b845f08c2149429e85e51b0606e432e85770efa20629dfc5e70812130422847799ff60f9c0d58778a77b120471153bb812e068a92fc71901a6449483784c90d35485636d871907b21c3c3319214a46748cc6a984731ea148ce235846f1abd390e2ae925e9c770d3c7e4805b0261379e90f92331bcd347e7558d1f02c638ea6f3c5b10bd9363e0b1816902d6379a6c4cd89054e0a8c6c74d899b120a9472153b9980e0f9c6054a378aba28da9dbc5410d7525560948954a76b1c649af53b38b1241ba9c5c0590d7e4e2a9d2d3a505894ec628e8bfaa75f40a4270418983123ce24b7c12912dd046608c818ca75b03dc96b53ab8d7215b27dfcf651f7e3d8272dc0850112396a8dac64923694ea61e49240a16f021404490b6a74b006c01593a4a74f02140449074a74b0c3411f4e03854e0a94701502584fe40929d1c0c30182216c1f1489f84fe227a1d8c089010e0f641d853498fba4d223d7c089010e0e1c1d687aea28702240439142887f191c21f52218dae48828e6d1cd1ca94e86044808b21514e7e11782c0a73b1bc42d64a858d7a1b040948a84a73703cc68953998bfe186a9cbc0e301c232729cac1f30495403e364900f242d4e4e3508340a36f46dc012539181e2131427d538f81d20bea9b8d37126e607842c1538d83c616a27f2cfe50ba9160e378858301a54e2e209843c996b11ec23e8cb4a7130b341244cb388ea10d46595387886a328a9c2c2711811440606e910125e54e0e12d827aa6df00b49b745878b0e16a29c0c6ad01863adc1f1537f839a16a29bec6bf08694dee8929040a6f31b243e653778b2e41ba9bac43518194dce35386ab038206f42a345838b063f2a9b8d3710de216a42d685871ed525ce09489729d2b047c360885d1d294dc635386ab00da01c42a4536f8d7e006c21e536d8dbe0e029b5c32104fe0e7a962c6430b8e18da670c5b90c9e33828d9c38f079246cc8fc8f710e3a4b149245213876a3d841f4827d24254da604b82c6a6cf) (ReplayFast.packedGroup 6 0x1dc40be4257889a35bc9e08cc900c6044c6b4811d05da35dc1738d7127fe040412b93cf02ed11369ff8149023a03440898d6900fe00c42268d83098612f466485291af6136c2f2848908c1136e9ff84da8a534ffc2f384dba3324f4a25ec14900ce044c6b4807f015e401c80287651fc24fec25e8d7b0bce07f441f801506b211442928154897b05240898d6900fe02bc08e80d1022e04540188c1b08ce11a441b44678eba40ec2f2803f28111136018844d096e13046bf85291af511369ff93fd0292019c0898d6900fe02bc803811d01a200c42268d7b278a4f5a226c53d08ce117c2f284690eb9052608e80d1017a044c6b48117022a02bc01880230052029c0d981b11b0635dc7c793c105da36146648d6f029235ec1b3d3c522d1052660d8148823b044c6b48117022a00c460d844d0a8235ec08e81b31b06052629e8578823b00a401193fb089a034c25e8d6b02f6136c6c293f31ae619f425b80d5029235dc1b38d6f022635a403f811d03e112f62a08d7b09b6361401884bd098612dc6c18d7f0a5314f48b644bd822635a40d3811d09b63614014802327f6113406980d506ce35bc033807f015e040401780b50eca3fc43fd8d230cbe35c430e9402823b15046bd84bd1afa11340898d6900fe045405780310bca4c94230811d08d212142448d811b0635fc2948cc88a83136c6c2802900464fec22680d301aa05246bb83671ade044c6b480af0bce13042a044bd89b63614014802327f6113406980d5029235dc1b38d6f022635a405784bd0ade35ec2f385418be235ac0d385408be303549e0817b27ba45a4664456f889a045c08a8031183615bc2bccf9508cd15be26d8d85097a00a401193fb089a034c06a83671ade019c0898d6900fe04540578525023a360c0d992788a8301fc41f932306b24f2226dc02900464fec22680d301aa05246bb83671ade019c0898d6900fe045c08a80af020200c40178c1b0e0e1c2c35d8d830366136c6be84bb1b6a02d43b287670f463fc43be8fe10fca46b42bc83970a4a150414f8d711a46411c2f283590cf20f8c33d83e5060e0bfc6b945418c3a171c24d93f7081e35ea26dc62f128111361b38d6f0bfa136c6b881f9095e05246bb8067022635a403f8117027602bc08093fb089a35ec26984cd09aa360c2b78d7d1b0a06cc30f87650ece17c4815908f1fc21f948238541227e184453c8e5317c511363188d7f06ce35bc2fe84db1ae212bc03381131ad201fc0578101089a361426b8d83036602d47f88178889b07e425781131ad202bc0fe85e70f1a348c3ee81b3089a360c20784cf1af918c62fe84db1ae212bc05f81491aee0d9c6b781131ad202bc01484c720d613246bd8d851b06179c0d98d228bfb4f0466480e10ed1136e0a48d7709b635d41b4925489b712bc1b38d6f00ce044c6b4807f015e02d43b290070ece3fc47f090050fca136c6c285fd099a13146bd8d7f0bce4564226c4af27ba11322fec1131ad201fc05784af06ce35bc03380b51fe21d9c3f284db1b0a401c80280bf029235dc080801d005e35f42f8829f072e46b46c184d3099235ec6bf85e7081e40fc2268cc908d201e22f8cd7d095e01fc05780670ece1f9430e8fc10a8312bc018801d0936103c2058d7b1af2134c26384391b0635fc24187f91991136e2578101005e135426b84d11af6360c6be91ad081e17c20a4c3671ade019c0898d6900fe04540578101005e0ecc0d887370f2a207c7f88149095e135426b84d10ece35ec6c18d7d0fca46b420783990fb2126a0a4c81f1fe21cdc3ca81131ad206c41d983671ade01fc08b8115015e00bc60d84db0bca17f46bd81491ae220642a0861d0c66360c6be84bf108105260d881010291150640c86311b81136e01887370a821e540898d6903620d9c6b78115022e136c40f8ff1076604040178dbb103205246b84dbb80ce306c30e87050d7618c46dd45418e6e1e540898d6900fe02bc0d883671ade019c0188115022e136c3b387e5103e3fc41d98101005e306c6c18f731afa46b41cc8d71103218c430e86bb0936103c6bd854127ed3dce6b4894100ce18743198dbb9ee635c226dcc1b09b6360c25f84bb1af635f49fb8dbb276d136e60d92951af6136c25c8d7c89b7436433184daa52b14f49fb481f8e6e1e540898d6903620d9c6b7806700fe045c08a80af004600a49fd8c1b016a12bc069881f1b064a5425984b11af635f429e85fd26494a5639b81131ad206c403f80af06ce35bc0338795016a00a401193fb095e4fac06950d98cf218bc6e0c7050d75207e25a93ea8f2b008c01493fb01aa502c06984cb1afd1cde1b38d6f004600a49fd8d850e6e0354a0580d31afe131c26484c51af6360c6be93db0f291f6630e88191ae11e566e087d9103d1cde6c281131ad206c41b38d6f00ce01fc0579295279e02d4803877d200a1cdc29287951af6179c99084508f2b149429e881f1b051cde0898d6900fe02bc0d883671ade019c9e787670fca1d943fd80310e6e360c3ca85e71af64c94231916d1afa12046bf8e631af11e56057931d0c3a1e5239bd3cf006243646bd933306ce35bc2f381131ad201fc05781b10e6d4f3e08a81130986130425e8d831af635f408e9324a52b1b5c94a4795822635a40d883b306ce35bc08a80af005e1e5294ac5e51b0a044c6b481b10766)) (q (ReplayFast.packedGroup 6 0x15ca001cd73002635bc166800d0a4a000c3a387d31fda05ec05781490492005422740af801a149400187470fa605ec6b980131ade0b349e080071fda02bc6bf80ff0966112c00a824706b241920bdd3c1278d000e05793fb029e4f046648d73002635bc0068525000e035405c80b7015e306c1ac86e10006360c29b8d8108ea18c403a8d6d007e0d9410190f91af1000e16693c11992001c25f8003035a35ac0bd93dd0cbe05f400490e70f19000e00380d5278233240318011029235fc2398002802702bc9fd836b029d000e3b080030cbd001e9e08cc919b6001c006c0af27f60542003c0071aee4f042fe8cc8800f00340038d7b036a06e412f400d801a35fc1b380071af601c43b493cb1ade0b349e08cc927fe02bc9fd84411ae2004c6bc803f08f2093c81d87470106003c7f68d7d048e13341ac91730e5a35da009c4411ae202240068d7f06ce001c6bd80710ed24f2c6b782cd278233249ff806327f610440f89007010635f4266917301a635dc17582570bca004c46184691f21095e0038d7b010635f42668ddc83e311046b88089001a35fc0038d7b00e21da49fd825703e211848b980d308be35dc175801283e3095c0068d7f06ce001c6bd8769279635bc9ff84d5099a36146be867d0106119c23185e50eba07c46bb44678a4a1da49e58d6f059a4ffc9e08cc900c60d9c0038d7b099a35f404187670ffa134c6c1800d0aee35fa220c00d1afe0d9c0038d7b0ed24f2c6b782cd278233249ff80630102348c6fa90070bca1fec3a5824f1af2104412b880520e235f46c2861f0cfa196a12bd3c119921da49e58d6f08d217c2127c03f08f24f7a006c24f0882001c6bd84c7001a17949a18257183613ec84e869108ce360c0d685a31ad5119e29e859f234100360068d7d1b0a001c6bd84c727f601c422082570cc245cc6b8861f279635bc1b38769059a39bc3c687c7209a196212bc00d1afa020c0038d7b098e0d9c0388769279635bc16693ff27f6119c691875d04ad119e3b493cb1ade0b349ff800d1afa020c9e08cc906ce001c6bd84c708ce17942a08d808ebb0d9c3b493cb1ade0b349ff80af27f620fc1ac872d86ba4fba330cd77036a06e40d58d671b0635ac85587bb1f05110600384851af500360038d7b0882001c6bd85e5090a19846bb80071af63e441b3876927fe4f2c6b782cd0a4a00346b385390832131c60d883706cb02bc9fd814f06ca35d2330c0071af6131c03893c119921da49e58d6f27f645cc6b88485100a17943308e6f1af23fb401f874725d611ec6c04441890a20121b3d3c11992336c0038d7b015e4fec0a8853d1b0612d426183671afd05262f38366800f001c6bf814906cf093c6c24149a78233243b493cb1ade0b349ff8366800f11043b493cb1ade0b349e08cc927fe4fec7ea814908e612cc6c2872d0bca1d746b8808905d6034c0368d670ebe001c04188471afa185c77a400780c6401c81d87612026001c0a282468ebf06d43be8d768ebb4f2c6b793c119921da47ea8d85088205243ae8d7705e21d7c3be8d67219e021c6b481b30ee51df60db87728ebf4f2c6b781f9010212cc9e08cc908e61da416693ff00c602bc9fd90070ec2404c2928247028a50523aed3cb1ade07e404084b3278233242398769059a4ffc03180af27f61d74803876120261494123835d28291d7625993c1199211cc3b493cb1ade0b3405793fb036a359c3ae82470f1a3fb43a392eb0012054429290e68ebb06d46b3835927991986825866126691cde15082fc8cbf11cc9ef457983e600f49ef8223095f1e043a6440fa72a00f47f3425fa7da359a0a4cd7b1ade05246b6825f1b0a3f549fe4149859a01a4a0584af015e4fec9ec8d8509a2135c6be8d830106103c9ee85790eca1f7c8038fe10e8e40142258fe306b205249ea4579815e4fec0db8d6727824f6c66492f30fb61f747f0874f0af2052212fc2f31c3a097a318c03d01aa01d22fec0af19b640646ba45f1859a02bc9fd874b202605f466d857986b2053a2b7c41127fe139433e93bd1b09150623a847b1af63de46bc436d8b82178a127c24f1ae635d41b68d6b04f24fa21b6cd8101f64ffc34684cb0ade0db46b88747202a15e46b782ef0a810db69e08cc9099602bc60d85f100ea336c01b803f007a41946bc8d6d06da0d9424585e1215917c623d84751af235ec2f98ddc8af302bc9fd8fed1cde411c2f2835920ca359c1ae8d7705e20fcc33c861d212115be9e08cc901f6132c04482eb202e336a2a0d3fb00de17d497a82610cf235c46b6861d22c514a620893bc89b7190c16344bd835a36d2228c0fd203511368ad871d1d050e66319934480233a7c008845084af35dc8b98d708293052403a417da5d605260038246815f02bc08ed3c12801044e1ae8246815f04740578d8505de35bc0a482eb1ae202f41728d7305e235dc8238d7506b2044c6b4839927fe4fec0aa82711ada1e441f283e7219207b46b54149823a02bc6c281131ad20bc46bb82eb1ae20e640a4810102fa1e12057c11d04ae35cc16f82e11ae235bc2268785015e179473740af889a1e1408e82571ae60b846b782df1ae207e49e1811d04ae35cc1708d6f00ce05240898d6900fe02bc22693cf0ebe502c6bf80d100621214230444d822635a408e82571ae60b8c6bb82df1ae20e640a4810102fb) (ReplayFast.packedGroup 6 0x79c2d44f73837e4d7a1cec3b5073937b61908dec9e9b142c2c78ecb0db243d42a34f4b8b1e3b2c36c87111e3307143be4f0784ca081c15f4e9f85b20b547684e7d9ebe096c17792f09ca73bec2b34e4f8d661ab435c820899af19bc66b4ccf81f6333a089c2d90225390606d933c9c3b450c8d94dff8382432a6fec4b725f5199631f86648307174c0c14df58972465234ec6a90d3937be394938c9bd712cca0346318e3218c26e0c0c1270136ee1c3910c9b270c4498b4d8d80724d2a6c5c52721a5362631f92ee9b0b191c95048418e3621026c1c6d926ed3606393927c9aff3eb49274d078dc2341a6bec3db25911636285858c866f0cdc9474d7b8c7e4a2a2a9c6c70aa5355e0f0800496e3007483d415982ba05623e4c63f1bf91cde2ae8b708873165491a43a381da38c2158c05b0f9107f603680890402042c02d803505d23ec40e4911307461e2415881508087010c21c8dce808707cc0fe8fed0e8e010c32f8d47177209dc78b443983e607f480987a705b6083c1208d571e2e09ec074867d0e6e417202cc059082610e26abc5e7219a3fb43a38d7b0012197c6ab4d7b8bce43343c687dd1036355e13b8d469aa30bac319911286cb0d946a7d23308ea11c42368d5086cb0d946a7847b08ee355a6a7cf4b08fa353a1b2c3651e9935e68c48f2e9aef1c842d2469d8d5e1adc34e447f882211fa329c2f50ca61a026bac3b51ad535ce1c3892a8adf05142b74d71862a077c202492b8e3a24aa6b7c59320dd35b61e783fe9ad70c947454d698e5245542204d6784aa096433c4d238db648c419983d923a9337666e86e69a3f047c93a4d03828604fc7f44ceb8d7e37aa66dc3b31db1333e26580ae9993155c4fe4c1b87be41521b2c3651ea90d9e393836697af228c27d85a497a73c1c6e882a51e312ee63c2875320bd2ede7ff814e968f2d1c069859512912d1e2c9867123bd2ade2c684a101a616462c8929695131b6c94e4a79830e41f23fdc7fb1b123632537c54902163af250dc295041926d60c391ea93531c5c73e494184f624be176825a8ddf1c8c1c7834f0d661bba496c3cf04b924ae4148710922b0f24414923c86db19041b649138e3a4d92461c325105922f63628ccf0cfd175e10c88030f624e4c2eb48af862a1012456c15f02c23362423d2c1276a4492420c6d70b1220fe33a870c90531c7420083ff25861c3a40fc07125211fee0468d891c820aa472747f98836117a3f3c01f005e04c23f2c2ed21751f7e05e92248fb304b40958bb48f8f017485647c381da02823cac6d70e211df684087108ee713142524769890a42723aec46f0eb9125e25d84968ec3197c25991788ebf016c02b81a08ebb413c979474584fe495a396c11123d90e6e31187c30735080e895823b04051a7620d84628cd31c948a546678db21c6438743ed876a3d843a283ec8cc3160494b411b874e046a32dc643051e0b1211cc12d0471196609680068c63198c38745fd8cce42ba2f8d28706a915de981805b260915ce5c983dd8d8e0f74820857314de1b2455b86c30e361b145dc870d0b1609641c2832b06fa05440858fc88ae70f7482086c70d8a2ee43648ab70c0a2edc361871b0e1e0f64386858b0b120f7c48a89131b62286c8c789a88adf1bac0b6876d10751546117935087bb15cc33485510ade0f745c9425d86564c0c1c1825d07fd08e611c800687bb0f743058b5e8a9f0f3c86443dd8e3619d433b86c70d920f74497892d17762b1c2c290c907c2228c06943dd8d920f742a78aa90b0a38dc595454f87ba1b1c3648ab716720f3c2a784411351153e36386c9070e2ada1eec4690cea19dc32686c70d921a742bb83dd21922adc58183330be2153c37545f19066204c311827d07510f7636386c907ba2adc1ec8b0287bb1c2c38d85a507661934364869d09b219fc410882910261f3c311827d248a193426c867f1042200c2f883d907ba22bc45689e301a6114473d80f10586192456145f1951222f446083e1259638ca2bbc6750cee193436386c90d860e5c2bb84d90cfe20a43e785fd0be2446c71945f1956e244c48a83e10be117f675690c90b16244c48a85f19f8626a22bbcd0d0b0a1b1c5c345738ade1b1c36286c912562b145e98bb90e3616148648e3707660bc45a385730cf2132c2bb8b750ab216ac0e88ed88aef43241f085850e363f2a2b9c6c50d922b143638bb90b0a1c6c86483e1125224ac9bd84f50ae515be337856e8ae716ac0f089b48adf1b145cb45519daa2f5a233c55d08cd150604584cf1b15135637983fe88cf15445e1444fa57a113c6f781691a05113e0b1815d19d51106394913486d70b44421436786220ffa1b2d23308f23562158c5cd11ed097e8b58d1e84af0cc40959140848f193c33f42038c92178a0f8c64d25e105f6321863482f70c7c8a288331ed105260dd8dff254e0434915411d8d6e1abc1bc40af85e2364a009c0e721a1003602c8dc8800f0cb41aa4003823a001c9e08cc9000603e41584003801a4f046648d73000635ec29e8d811b06004c3a387e7015e35fc25a847d049e15bc6bc40af800e4f0466480fb02d635aa009cd8127823324009847d015e35fa009c00d000635ec29e8d83278233246b980131ade001c06a85f10fd602bc6bf84b509bd02be3fb800d000635ec29e8d830a4a001c07d8d6b035a))) (q (q (ReplayFast.packedGroup 6 0x1ac0118019026a1574679406f90e616d42d7802709b20054037806b004600643e6820f026e3a5c13d8073070e185c30585d5109601ac107806f04f61b9c4198803002a0e1c038887110ce21ac427855d07de464445e817b1d1e387a3e6c5af0032008c09b806d00d61f341388e9719ca38140b18de88f9b0064011813721e916be00a806d00d60e3447a85af089d1e6611d82c68bab1b24362860b1165009e92d807100d616d42498027003210f22dac61324b516be00a80230032110c0984073802a01cc1c3838d114a224c2ae86c9025205ec7e788db11ba215c45b8cff11e9110e394900a881f04a47e74141828206e472c43ef80de33f470441439b1e337c440413f865a4112065cd1d1c72058c75440c98c9e23aa063cfed0e8e4baa05cc2f5115101861388006802b01cc06580b9002a214c09f80c911c6031c27d8060819323340648073002a214c09f861904e2182c4a7806109b2050c48d86c71ed2155c341883905ea0be439f867f081e0fbc221440f80e201b4035840f1ab214bc684440f80e201bc03685af1de639d47668145081d16be037806d22d214bc726444380e201bc0358d631dee45a47ac43ef91ea15fc49441438f32161449d413f91ce182c4a640c78c12182c474406180e6005409f8061018e050c3cc858511e9050e30588da818f01cc038806b11c6246c24984250f32031c05c807100da01ac36c85850a9207b42ae85031c7a110a09fc6050c26238a030c6e310a6234446a83ef00e201ac24984250c161b1c37388390e7e20cc401801500e601c4037806d00d624044a187cd0aae1754340867f0b6e16d407480611ab234cc68484b302864662030c07100da018401e93df22de1d1c09f87d3103639d21f7c8d101921b1c373883d0f9e09d4038806b11c2124c212855707de3d5432688cd01921b9c41987bf100609d400a807300de01b4035806104e2182c480894311161f344a585d50c8634142d786a10b6e16d431b88c725c609f41cf8d331c9a037c083803d22dd2386371885311ab186c86b88e491a31b1c00a925b00e201ac24984251a1e182c4a14853802a01cc303861711c5005600a885312192206036806b1b1e33e40ae8ce290a7186492d4015a4b6184c00a88fa87df2334036806b05ee34046284015802a0fba296c3b51df23d821f7c07311aa185c4834015919a032490f8833100616c42e986e30bca01c4035867b22a61754025842510a60e5419e83ef05f20bdc30d849309b222f432686510c9e2204326921f106216c4362807311a2238403a87470e921f4c39c821f1b3200540fb8de70a5a112a470c06f00d645f469948d180e201bc03690d11c99220647a85570e364104440891d0c86395a1f7c67b0ba61b1437185e507de186a429c67b0ba61b8c2f2861b0192487c41988030b621754212867b00e201ac24984d9070a22f432688bb11c2214a45dc0cb017213f2429c07100d6124c3d88019004604d406380b90db61c6c3868dff0afe064c0ce8e9710a63e8c42548a98d8a193c66e47cd9a22250a2d0c64923dd0fbe038806b19ce4b7434143af8e3649aa0b6d1a50acd037e06f80e1205d0326064806d00d6008c00c8135089d0326036806b04be3e1448680c70172079c87a8195023e07b40e886c1119a03243e686c90b4241b42ae86e9115220ec41e832d1f260eac1d7876d0f9e0ecc15b911302da0fbc31f814511a122a636486e910761db40b68145199622ea2d0c0c7017207b4360925b00e201ac3cc8dff0b42124c37b85df22c91f360e888cd00de01b4454837721ba0ecc36187cca1eb01b4035844e9a7701b4035825e9a4334ec6908d3ea1cf191c72b50d98b62499a86bc07100de434e2e3866f23b143462f38e74a19f077c8e542958d7238fc14a83ae91e7017447950cd8c860a3c89c83ad0d5a1adc37b87012231432e1e49241122942ee960892aa15f09849cc509d8c6a18ec175934082e7075481780e102e5211e42392c10ccd42461ec8630a11f00c40118fe7212e4d42840cbe704fe2c2a78ac0872371373637885a49b8b3c546e680e91b893c5606d80dd1e2941be3788404899b13349ae8f90a0a3477c1f14da780fa020c6d345618ac2133c20f465da0a24f4425b82d10cfa19727aacf550cfa3c7a814c4b109be40a40474dbf810201f40418dbe8b3741bc2cd507b8e364b52740c6bb1c7f144c288803483533d0433e8f16827704ec0d48e3f036e3a02837c71b0e1d414625b9050a09f16b40e085a49a171c6c75692cd0b51188e37388331026337415186228f231b14327921f19c248b466e88390f221cfc074867e99c31b14670428389ea1a6a0fcc1f905a60a0a67bd35b1a1606a467b504d8c86173c1468636a097134497044bd8112435a1d2c4b101ce12f483f4119838a0e9408c4f5788e63d5a822c3c907513e3e7c78f8ca07f01ac0279366a0570dcc4974e039c06000a80dc70f25861c4280bc8050dba151a7ffc0fd09fd010e7a08ec31e763cc40218ee49beb37d482292f29fd31c741e48402905338dc1e7838310513f9e1c28fc89fc7083c80f4fe1851a173c9594fd58db615fc7564fcb8ff217fa0c8c1c703211ef61da87bd07393f0e33790fc9c671b642c287111c6606fc3be4cdf82c2337a7cac085057d3e3e94c91a69f07161484144bb80fe12ec93c4f799146) (ReplayFast.packedGroup 6 0x34a1ebc3df01a50f561ea83d701a54346195836902a2042c1a850cba55646ba862c9490d11430e88d9146a18316147aac71b1ea915f638d86890b52162c4a4449d8afa159c7ef849d0942482285dd2ab070142d61ec89368c430f0c1c38620a12f14e435d508586564c14842810b06f90cde19b929c879b0f34069508594664c0a833c72d237941662868bbea0af079445741a983523cea829c32d071a454280bd14d0a16405c87b5045892a43ca81bc4a30c69405e95290170a89103e2ae840ea0431ca4810502f871a23e26b4c1e310aa35a46f748b3839e034a424c84921f9175638c86630c7e18c445985d483134d1c387416d82da062221cc71b087215fc7bc43ed84fe0bdc1f6501b86020c2c0694d5b8e2606fc6ad4ea18dae19bc38a4e35837a055268dc0bf019e079a2cbc59701a533ee67d8d1b1d42058c71a4d1b99f6346a754c71d07ea3aa2805c3cf2746389a7fcc58b1fb319e43894fcba336064c2c58eac907f1b642cb883e8287050c0d04fbb8326067a7d9c5890b160f4468e4fa98b1634727bbc3df20f53dd63688d0b10213dbe12990d49ed71d8c7ed87149ed319e438a4f67a54a4ca27acc6b50d723f2a7aacd0b0e193c560e292528fcf1f9c1aa49138792490438e92391226211e6c1884692270f24920871d080648e448981d92216365438749138792490438e8403247207646ca8913207a1c4c35784c90cca46da489c3c90e3a48f4936870e83130f241c6813f122649240c4831503d138e618a8e38831f3d9c0c7833b1f6505b609f81498afe05b209fc3c91e7204fc196838d122649248a8830502910a561079152802b005414a44bd802a12f277cc0151e293bde00a90ba9d0300547404e3f802a38fa75cc0152195342e00a8d0a856300541584ea9802a406a74bc01524a12ade00a8ab6999f00546674d69802a35a25a3c015168d24ae00a892a922b005448a45f1802a17c2101c0150405150600a85408e5b00543964e8f802a44a25dac01517692efe00a8bbe8fb300543ec45fd802a17f2423c015108d3a1600a8ff8801b00540064451802a1142057c015015d39b600a925e8b0700542c14e3d802a4dc271cc01520a5387600a8e1c9c5300549a74e27802a4b026ffc015258d37a600a92ca9bcf005482b4dc9802a3dba6cac0152249364600a92c28b1b00542c64d81802a372211ec015047935ce00a90b49adf00547d44d63802a4a1a16bc01505ad34ee00a92849a3b00548c74d11802a3602519c01514650ce600a8338886300542184d05802a389a3ebc0150fad33fe00a8d9099fb00548b94ce5802a3652181c015060532fe00a8e6c96ff00548914b5d802a449a575c01522112a7e00a9096929f005482c4307802a0c1a4a6c0151ee9252e00a8f7681a700540694949802a3daa01ac01500692036409880c928709b434d493b9a7a19a40c1492d87b24322445c0150da2161444549298b9a44723afd1430afe1d7a427d0410b0a1c6c20e84cb17ad15965b0856513291a2600a871b0d1115962b28b5f0afe442c0c392232276213c87f48e58afe4c5481b856a8acb239430a8565132921267c885fe8acb2d7c47288490d262d8218cc0150e32198c31f887b22961a9c3548d6f0c62477c31a92c10aca0c640ef819d219e067c9aa869a8d2700542bf8e991fbe24a4836869309ea13b49608e28909326544248b609253005474c857f0d561a9c3308fa890932d8c4728b5f0afe3a1438c8aeb11ba24745b48b5d16ca2a7c2828848923b142c86486611f05246e360914a921b198c2bf83ef0c5e3f6435886db1b12456c98a490782ea3b2a47dc369262123d6877856a8d47140c3518eb9262923a62d988c2918f1b6c46348e78a2e230a470c57f11c123965af8b6111c715fc38d88e190a62f5c358930e91bb1b6c42948db802a1b5c420894891ab3d8c62884d92241234638c90e6919b0ed484f48c7802a0f3c6b948bd8b123f7a45dc6db125922de00a8719276644248f148b385d2082c20f933a914b03bc0cf45d5a18617546c448498d8a16c419288489053005436d88288ac3005436b871b23ca2104756864d05e24784894441f8d62107c2b090c49127171c337863c9117342c8204881a5ca2faa439c11f000d1d7e00a81870ebe44cc09682949043208447548719ee218ac1d6486ba10a2dfa433c0151c7e4c1c01a475f800e0cb40c3875f227241f2317c57f0d6a1abc2b3862f07dd215e00a906690a700542bf8e991a160fba427c51120960fba425c66f25cd0fbe2bf9166847308e41f7481b802a49ba3e6c015045228cc2e68e8087b70f6c339870e8bab173498541f184fa07c20b6d23d0d4e1ac438e83c90f2a1c4c0b690c08b6b19bc74145af8afe4b4a2b7c6430ded0fe62c7854687df00548879133051638fa1c9c5c70cde18dc3798e8282874a4c0d1406d837606540f3406b802a04b494440278216054200cd28d02a1005600a801907263e1400c40238b7246fa00cc02704ea0054011806b003201b412f81e3197d01ce4618517232101be3948fba804723d400c91f700e600540f18d3a8033008c00c806f002a0e3409890f480df009c00a8019004604bc036806b1d2e113c03783f9028504de20492e280e3155c2b7406f802a01b4035844f07f233ca013c06f0b5e009c486925b0c2e22ec00a81e300da)) (q (ReplayFast.packedGroup 6 0x42ca38ac055009e3c1c13d453b835e154430586070a76182c0d78605086a1c548a886b30d72159441188d3118223a6835899c9183454435b86b911f2182c1178e53025a23a446048d38dc6182c39b8605086a181c2b2830104ee234c27b8d8691d3182c3038f070bf209a4211939106c923068a8822f04f6013403c8d9b017a393a38ac1af0c0e1544305853b04ce09d413c81af0c0a181c2a8860b045e159436b84350d821c5446087f906ca13dc27d80b7017a234a460c6e30e6e0a8419e86b9063a0cc41a4882302a6230483d8931133523063718737086a15942f284f7174a2aac1b285f311d222cc4608e5892631b5c5958b931f961c6c469819d25aa074466d47158dae0344067867510820f8c38a85931725245673588c19c8a39747268d09059e07cc4608d9891d33d4478e867d1ea5234e83d8f5510823ea44cd41198d72046498a48c199ea092229dc84f0a7522ce215850890c31bfc38088b2835f18140d74823a57623c23e3c41725a114ee53f8b92835f181c0d74509955a05145c54443933e498c5ca442d8d821f1c43090ac835f06bc21686df065609641c2837906fa0724284930321a22dc471d8443127e14ea284c42d06561b7c1c2825906f20df40e481af21a20cac1c286c1040a142436f90410b0a342c42989308a1314244d247c18b66343c28b86a4885b10b493b860b0aca06bc2af8a3513491e162e4911c8a774c0c1148577260a1cb42bb832b0dbe0e1412c8379210a2ed422d8dfb0e1647fa20ec32b0dbe0e1412c837d0d82052c1028a32835f10740d7838504b20cac36b837907c2435a20ec6d70c1614ec820864d0f0a214c20e84d90cfe208c41a83dd0dc91e162af85648a771b040d7832b040a0e1412c86d706f20f3c1ec853b0a13392c72941af885a06ba283c23300ba0d5a216c71d145506be30581af085a49dc55c8565173e00949ab89be885b06bc36b860b0aca1f042ae8853085a2b1c556850724964d5a216c6d70e36179436486e5106620e4418873f0f721fd421688c112f24d5c4748a28885b1b2437288310f7210b44bc89828a0f1c6c1ee89e311621b92216c6c90dca20cc40988310f0a26442d98b7b239a444421686c916722b8c46983251186142428347858d921b9441887b90f0a255c458c83d0f9e20e439f82f7116223aa3e0c5650abe1f0456786c90dca20c43dc89388f831f045658ab926ad1f0636486e51066200c73d8b4b0ec728c48958b0a835f1b5c0d7838d10b624548ac871d125620fc8058315080a077c29dcf4d136106be30581af24ee009453f89b0835f182c0d7871b21923e0c7b990410c9a161438d85650abe16ac37584d90f8106be36b85e5035e392c29d8e530062116c8a6453b9c961b5c13882670a7600cc22d8a6e8a77392c36b86c115061ad435c835500d608343b18f6b0a7617fa541ce4b0dae2a0c1a48f670a8e16642c79171241d2a0e3609221226929fe2c79016930b16b42334979977635d45a448c196062304282897891d31efc2ce924311d22d124bcc14524e6158249ccb4f178235d458749358e3638ca0d7c979165a261436483b5064a1b9c41988310f7e1ee47b0839d035e0d7a3c2d12b076a35ac4ad473383c64ac4086819e8e572f24541428b84a60a2a090c1210a0d04963648a7f126a24e45f3902323021ba40238519024a20cc4f287bf0b7a16ec399872b1fe21dec11182a122522c2c840936b214606c40bc472f90de29fa283c7b9028a3a2c1b181f305b209243c2872f0b76141c352422d845a1f9a8b6c84111c945ae29185051719459e2c285a6a2b31c6c8ac516592a244444a34443871a110c1848a76a24f148c2828b9088ab16147378455224d45661c688aea26f055498881bd0801447e01884a6915f1b5c42088ae85170a2c1064bc997922b6283dc6d710a52f260bd8bc8a0d71b5c7f7c8531335115627484551cdd1a3e347840289e313a42788e2711b6162c83d89489edf132426590509cdf432488f904088ab13c422a90c90b0a4104835854486c30a2c7b741af9cde0d840d7810725da1e1279cc2cd1d6505fe79c913702fe0a4c0694d938c8e3fbc6c9515582663a9c70a46678e324d7c6ca8666a25b2e4c2c8c5910b1e1df257dc6c515f5191632286bf2259394e89d82330452394a8a6c50d1d7929be8a38355025a1cb453751478d720cc475e513b869e0d5c0968d62a26b01ac1aa4e5380d6358c1a8458183ba160232ec0e90cb91f9e19787e695f71b1c3648abc942b2854598912b15f52fa63578e52823315fc08c8eac831f071c0c74b519f9606042bf877c96230e346b4494d8a1e253251ac02517d22d445688a3522562c42457c92b1dee37fc457512b84fe3efa48ed263123921be364831f10dd44a601289baa24f346c2d34e538d6a15fc72983eea24b027c0cf5123821e04c202bc05700b6068a890c6db070209540c4511b8a1e43d288cc3df0cda4b6a886c23526a1253e20085a9129e16b2884d30f094d43fe08891ce8f3319243cc45818b0216aa87cc10d075543de35f85c1250143d637092b89fdf3fbc1614eab9a8e38540b28eaa9f1f170c7c750f38db60f842c58710a187193496d4937a18624da21ec05d08792a061e18a80a1df00747f945918a16164286ec6350c6e129401982968417082c31c50d7a1a20df2279c4eb09e6) (ReplayFast.packedGroup 6 0x3f12122c1ff0c9208c43718017072a181465581250dc60e547b28839101e1b248368ba514e22e820ffc1250d92005c2b293570dc6186c38a872e824b183c09281f7835e3d9441887f50d92005c2b29357175214245c584450ac5049611080170c1e1b8c364839503ee32ac7b288330f7e1ec421a81251e5a14847e288d283ef04cc8aa8e1526ae07560948966824b1b245b093570249050619e82a10c924e7c13e814102df054c0aa915f2622045401780cd103105067228e5d1c9a34240f982cd1b3203843bd877f1fda1e9c1248ce105f9037e3ef8cbe81732afc55e80c913c101c657d86e510721cfc55989df01922aba00bc0170c2e08840d7807108d2184c57d86e510721cfc4078833067a037c28288ab15663a1c5568aaf01723384123882d239a10a4217844903fe3884290883d0f9e20ec3b68faf13d605ba06fcafb0dca20e439f880f1066050455d401780e22a9c3098617044201c4234860b0a0a1b1c375883b0eda20e439f880f1066204c5568b7b0b6647348888429085e20b45208ab3114e2abc19f81f7064611241238173281a005a038c22100e2037c0d7861708d2184c0ea421f971a032450741d5867a3d9441c873f101e20cc3648b8b0283204c5bd85b3239a10bc5c88b8d01923384327843303ea17a49798127843e1e043ed40df80e23d9441987b10686297a038c617050211a430982211eca20c43fa81450ac614143dc81af00e224045d780df1506049c19483270282047c0b8c061254d050628281451eca20ec3b688330fe21b24291816f007e2ada093c6c9028a3d9441887f50a6212fc3dc88390e7e20cc745882d06c605041db85bb0b7a223c99182f90d01037e2828f6510661b242d991cd085e20b42908329064e2ada038c6c9028a08847b288310fea14142988563097e01a441c880f1066204c122824323ba111c8b28329064e01c40e981d50ece1ff42ba4071828a3d9441d876d0d9201c40b8812701be260a140c6170442182c7b288330f620d0c2348a6b14ce090e0a28f6510621ee46ba883b0eda20e439f880f0d9216e412284490192338432788a9048e17ac17c806704860fc414081d30f2601c40b8874b00764f7a110d24b0dca20cc40183bd04422a3473d8a950c0a2a34548924b0dca20e44078a970046183c54d42218dc6492c3728833077a200c11081af072a18142b287911cf62cea110d24b0dca20cc1de88390e7e203c4018989163e2cf473d85b916761e9419e82350c1e2d04123864f044217a4761847304f234aa1adc5b923ba11142f6835b0ac5262692586e510620ef44c486e30fea05143c88271149a186c2e985050ac62b145984ac79d12148a562c33d24961b9441c873f101e20cc2dc844511862c9456f8221000e4c4c7224a4d8c1e051437288310fea20cc4018563149a2c8c73d8b52949b11142b249898dc60e543c8c989264e33221deca8f0c1611a492586e510721cfc40788331026185c1de8b3d168216e432784331152091c2f484b125e603a467743bd8c2e492c3098b310dca20c43fa88330b72051459a8ce104fa0ef42828531118626442b88ae7221e2d121dec6e51072203c2dc864f0bd6019c39f8247115203a4670844910621ee45bd879126620ef46b547a590de2932110c5b9048a338432788a9048e07d431180e905f61e941104ab99bea17a24c4ccc902aa4c4c0de8eaa90e71b0489e4295852a21ca32ac14500e205bc0e981d5207511262dc8655089217a2122c5b90cae0912439c87313112ade372883b0eda20c43fa814500e214cc0b781d50812260a539ca7115452976372883d0f9e20e439f8f6318a213640e88acd257e2b124e8c9d1019229724bdc73f101e29cc064897a94b727540c18007046a2fba090c90114b62dbc41987b11062485c0908fc495072f146ba8b1293b30b041638f5f263127565e58d75163125ee4ea802313b125de4be8977004625ea53fc4d903a21c6c2d54a718b72338432788a904fa17ac17982bf04824c62532cad915aa2b5c0118aba90e721cc038493f81a224fa2dfc5bf1f1d1c9636c90c08473227411c42838e4a0a0a365c0e70d95075e07381d682331acc08c4a318e3643ca4fbc07f1b4d27ae0328d02937f08049a6498380c645ba4bcc0311a0d245e01c891692af0cac71d493f818a379a49dd1431b9124e60668d7c9263142c55b476188e61d823aec03f0eb9039607293be802706b4009477981ca1de248ac55d17991cae16d91688d9712cc98f41d7835a075a101cda10405008e3658022847b08f489d4715835e1c5430386050aca1cac474c31f0dd64514419472b96d61b2437588390e7e1b8c1ca8a6926ae1cac5388cc926661582469cd3d14ca274c49d859d148d048602387b9063e4c6c09048b3830627ac5108d7513ed1c5630581af02661b8c1ca8e150c0a3a9c3f985650dd620cc4018e7a8cef01748594675a6264b3c0a9453b845e1c5485943618d623d620d7c1af045e14ec0038f93065a450c2a8860505421b0419e85e50dc6181c305827904ea099c2b288e90cb204ac3ec843506c20a2c989873700d61b5c870841b06ca17fc27b86770cea1c6c6f480d317ae03543858915116623067a38f1d0ef23aba411c25304190d868338361177d14ee0d786050c16159429d822f071a40bc18487151b3e182c30284351182))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc86490411cde0ecc26591f122cd07de4378a6282df1b2409386e51066049400b816f035e074c0a08813004a28d44ff8b4d0e8a2b920e9c6491cb608d436c81d304ea437c11e834f0822451a0e9c2570c92396c30982350f3202641019265086e1044537416f8d921b9441987b1002e05bc38d891d0686293a0b7c34314a1049e30781258d92049c0b781fb0dca20e439f8125044606bc4c889c712be03244e141258d9205bc37288390e7e20cc40181fb024e005c73d856503a607dc10f81af024a26f44ae80c91381087e426872512d507ee093816f002e087c0fd86c90dca20f43e78239004a1d8a11cd0c90e360ecc48e83e917ba0bdc51441fb96ae07ec0d78b531fba125497f8b44843f049c0b78017043e3d9441c873f10661b248e681830b6608e40d78141146a145c4618b0d048703244fa42399eca20cc36491cd03ee060c2d98517126a230c524421f824e05bc3648017043e06bc2d98703028228d45a689ff0c9e188a10fc1830d921b9441987b1126a087a0b7c16f0472267a111c6c90dca20cc3d88222847305bc36493570c2e26520b7c127002e1c641218239004a05ba121c183126a05ba11cc91d1729087e528921913fd04960928454824f08e410f81af002e05040938b9e8473234410fc1271eca20cc3d8821f04473a9c7e2896c84431b8c30d421f824e005c5b587250e5d049e00b821f035e1b240fb91cd16f64d5c2d982a10aca185c09389030e4a2e82093cf6510721cfc40786c90a4a049c48587251749049e025864f19c2091c2f481f5024e37aa10fc1f7043e25a20fbcf6510621b240fb421f90de298c10bcb6b0e4907ee36486e510661ec41a18a5283a7074c0d780170d9214940fd9357163907ee23486170b661b243728839101e2cd4598864f15723f720e9c01703a607ea0ffc3950093185c02441fb8d921b94418896503ef0c7c3e041d38d92292c0948fcf1656498c57041739de2201497f416f8db21c6489641418e4a04960628e6e82471acc8a384531ac5048624a92fe817316642cb4049861a191c4ec40178092005c5584049802e2e3c00b80b9035e01240908b330a0a08d457d86e510761db441887f50f7220cc3f881451aea158c30987910c1e09d40918445158e047c52d89c8824728245778b81000e0bdc9898e5c824302e40248235035e2bec00b86e5107a1f3c41987bf0c92048459f9213160e2eec4d6832d0d8208e484a8ac0824302e40d78afb009208d432486130a0a0a8437288310fea0cf40a285630f2209d413c8267273e05bc6848e451cba3934070803d059a07ec6cc877b0e723fb43a48249088a01d2024c0b9035e2bec00b86e5107a1f3c4198121024a048c0248afb0dca20cc41e87cf024620c43fa87b9028a158c0a081730306268a0b9cbef088a2df20a0c565088a2752091c7bf179628845e385b10e8214b458381831359012600b80b9035e2bec3728833100620c43dc81210a0a11a4092883d0f9e1fd441c873f067a35d40a285630a6201a425f8617009227144e4886d12c20a544e68faf03a6194c7bf8f6280932bec28286e510621fd40a285310ae21ee46ba883d0f9e20e439f8049162a2fc451c802518a229fc7b1404995f61b9441887f5028a158c2828531097e01a441987b91aea20f43e7883b0eda20e439f88031166060c4ea8b1b11924644916865318a20bdc7b188eb1f5e10bc109865503a60fa4a09812300910496372883316b62cfc5aa85b10a0a264c461818315d1048600b8b8f002e02e40d78afb0dca048428288310fea1ee46ba81450a6215c44d18b9904722bf2090c8310fea20cc57d8a9916b62cfc5aa85b10a0a264c461853115d215c411c8b488173005c55880170dd601c6419828114d1005e1108121017206bc09280170c1e01c200bc125017206bc57d86e51072203c41988130242005c324860f02e607dc55f8141157907de55786490d82008c8368ad082e72a8455181419152495c179827d273d02e609086e3002e08841ca86eb10721cfc09286050c1e2bec0a080b903ee07fc5228173225d07fe3758839101e008c52e89e882e71414375883b0eda20c43fa8839101e20cc3f88a45116a2b6c4f681290b7211242a984450422085c0b985230cae158c21389ea83ef2a844ee80c9154505063028afb0c1e174c3758839101e08c43248141157e29c455e41418dd620e44078afb02823b0c15089d904ee09946a38ee5007a07cc111877b1fda092c30085b90cae154a0a0ca731541049637588331006005c09085651cf62ab2090c01704423d9441c873f024a04840d781f7046a05040ff8243043e2e42121cf6510761db441887f51072203c41987f104861b2450a8505000e047c0a28ac70a65090e28286c906b507fe7b288390e7e07fc5b380c916c907fe5038a030486282a0a0c12103ee06bc09282211eca20e440788330fe21b2400b81ff048a08d4324827904ea099c160814104fa05144d78ce1135509163648f6510661fc441c880f03fe20f43e782350f7e1924909825704f209d41338799028202641019265086e003420a814515e62fac5c341ff846a0d5c872811f084a449c538916a83ef07dc090c017044207fc3028125048a048447486e3072a299c7b288390f2225ea140c7b1068504867b288390e7e20cc3d886c9024216e44e889e50a32) (ReplayFast.packedGroup 6 0x97c04e83fb236a09ec12d8f5f059236cc19f8b69140633244ee433f867e108c1cd8843084e3362211cd3f1e4211cc78f439b9abe4d6478943299b2e22b46d740af815e443405781a9071a216c11e85c306521bcc11a85e2865302bc0d4838d21ca216c11e80210066108c037854d0ba60e6c11a860506da437c191832922ae09946a38f3b1d863c0c6e78ee5054e15e21cdc1a9071a108c037839a884706a4588851709ed02be28b80af08460e34394839b0ac9108e39484f6815f06a4588851709ee1b040d486f70c360e3442d8e53087609b4117840507fe192c0ef84230b9200cc7c88459015d10ee28b861b071a06a442d8e530b9200cc7c9856506ca3e442f985f904f60c24956843a8a2f183c21a838d035235a45b686c10d2a19146c3856489c705143fd44499c4e1a3a21dc63d0c950dde9558376884f11f42398dda87e30fc4696435b8f5a138a194c299053a02f406680d11275091e32583f6835306a41c6824706ae1b041ad834e848f09cc0d440af9ae63ec431d863d0de602bc20241a983521b042138329071a06a4224843b26061f9c123842f06da186a21dc235086a10ec4ca44559dca058c724443b83520e341948449046608bc22a843b06c911567c8846308ca346434e803101a218d431e8131137e135221dc38d08924d0c122c43b0489114e698846d1a5d1126194838d0352171c3028449048e0d3c7c9835704f6159485985f90bea008402a836508a612ac31e8773023213da229c6432375112630284350aca11241178229046606a4194838d06ca3e442e386c10be617dc87e863d22464bdc26a44498c0a182439b838d09ee0c7421a84fb098e09142b24329871a06a418b830904da1f9c123834f1f260d5c1b686b30d6e4ab4859802108920ca4377861a8653216c18b856506ca099499b832888933e4491b863c888f1ca44a74443886a361a217c7230c120c8a216c36d1b0242a2213c7272295109624f80d287470e8c3cc43f19dbe11cc771438f8c6e18e4045885684df0e3c3918404835306a413783f117c20e3420acf9906ad0fc613787e7260606a4393838d062e181c191433f9a563b3c2398ecc84df06a419f826f273644c219fc38d067d0ef60f28d94867f06a41f883bd0e4e1b0419f83ff037e105430786070466113c21a81310062118c211c3650ac9105634885a320e50fc618b81a8877b2f840d443b7869e0cbc191439b8a9a361a1b1c3631a650b6e16982db05b23c220d4c9a30d8206a41c682731f4e0d5c1adc6b30d6e013c891422da1660d5a0d4c1a906b608b40d7838d046a44fc9848fd310b642cc359805d21be1bcc191899d1d52253a1b1ceef08de3bca1adc6e3035e186a19fc67503df0cac0f7432988a242842ff432788ca0d92191c94107fd0c763949056858735e41618f2b1a890c3679e8f370c3e3c02181c1f317724e2217ec52f1e690be635b84228497457468c8810835306a439b8243871e3e120d4c24316d20e340d482430496216c8ac424b8c3608d489f90b3004201740278463048b092c796424385e60e3c3688e1d134a090c304861110b6091449583b305f20bf45e28a1f160a16e4327827f07360c9455d42fd9cf6200440589ab12b61d144c042f98da20e3c121885b125638741228fdb0c2218244d2867505fa0c0c5328a8b15aa0be44f343039cf620043ff897685fb14140a286cf1ca20bf44c3827f12bd0bf62d9842b1cc23f9418e842c85f320343a242f38c2215920d4c38d16da1c7417c81a905e610047ce80f903d203340e087951fb10bce5b68f8507a60f3c0aa8e671786051456941a98e3a0ffc2028f1707a20f4c7ce81e905e603cc79d81a91a8e1c2c33c8f3f0bca17d42f984b51dca3d5c79842f99f0a254c5e788290cea27f456e42f39ffe474420242c3a30a11ac6a0429581f613f20f7c34f06a2016c0f7428185ca19e2125cd4708de3cc2124c42b0a0a3f92123c67706ad0916184902f20a614ea121c38f26064c1419586d512ae042c8bd402380462e2211cc6db07dd07fe93181fe8447083c157421f85de1c3a10bc20f0d3d080e0448085058907fe36c859083f7191c0448085274a0b0a0fbd0b706064da406941d3816e030c18d40178aba005a0c1c6c120d9049622d8ebc80e315fc2b0401780e22ac403889750306005c0e98125035e05020c1c60f00e2005c0e9812503ee060c0d781fb102a20d47e88aae83f7277c5568a87155209fc82291068307074c09281f700e2183c0c141f78d8234f20c1c1831559074e0928217002d04960388aaa82430b3c980407180e206bc00b8121024a05045d1416f88121d82093cfb52401049609089a30c1e005c09086c90dca20cc3df812500e206bc09381d302de110c58a839d02ea15ec5ed416f835e060c0b741d397ce00940b7c6c90dca20f43e788330f7e200c50b8bad15fa14b48a941278242264c03881af02422d6c092860f0d921b94419880316aa060c2d8919111ce2ba2038c6c9024201c4372412591a21b2409086e510661ec43718a69242e083c30381fe824305bc0928017024e18144d28121208239bc2658d1b22cd04864de89b102423f720b7c017024a049c0b781f7035e074c36486e510721cfc41987bf0282009451a81fb22560e744838a2683f7090c50a41f7824a18140b786c9024e1b9441e87cf002e)) (q (ReplayFast.packedGroup 6 0x1d7c2ae8061172a0e6c12b832d228600ac20281a996562aa45cd86c91eca20e4418883d0e7e1f3c0d48a1111de0a9c5c38b9711da3ebc10d821324c223ac28285b119ce194c1dc86510d4a10a492e41a98e361b642c290410352389432691e11d1d10168a1812d0256215c1a6832d0d821b5c337820b0836099c8ec43fb8afe482c433439b84ae00ac21c899a84af450c4ce839b04ae394a1dbc5cd0dae19bc20d826123b10e6e030899d0d82450c196812d0256215c5c98015a216061c00a86ba871b1f0c001437d8a8a1cda1a5c56717390a2e2e5828a867f1984069420ba28601ac2e3820a863715747de430d900a422431a42538c864e7a105c253143504fe402813f0066082a057c31b061a02ba191c61108690c6e7a28d4908ea3d1a12ecf9904b90c3623d846d1a9509fe58b827f1475091e1238b0085f3227471f856885b726d45ce42a7972e48b45ca426f953a28042718b4284bb4eb42d64257972605fe0c38511094615b207fc32d22860eac0bf8199032a03fa123cb37156a28642ce8bb28093181c02442438d720be2024c22f009108f611a836c8477022c20c8e528417173409842098d163eda0f7c42b175505f61b686411b024272016c0cd017600b2027c6c1009e013407a816d817a026a09fc46120e22014068820a826318fc6bd86348223033405d831a815f35342378f48805b0c6c9c1402b8e3a22ec015838d10b600b418e80af08820f441e98e27129222f2057c38d10b600b40988233015e28cc6b183510222043498a899a826302bc0b6838d10b600b418e91590e3a1b041ab8fa70d661adc197892b1dee40fc19183d107a63dbc2c48ea90b5502be1c6802b10b600b418e861700620084098861311f20d44359813f14ed00b601586170e3a00b411780af046a28aa09fc5cd00663bdc09f8671093e05f209fceb912563bdc7d881ee815f00b4117822910b60e34104899d1ca602bc885813e815f1c746b8823b0e0e3ec40578e26847709b41ff4209805a08bc114885b0e3a0e3475c892b1f6226747298d711dee07be33880af893e02ba0d4c6d90ce22482057c5cd0c7900b601586170d820e341ab834f0d660cbc42d80af005601dc30986b91f2606a438e892b07a23bdc202843b0336395c04d8fb1005a192a0d4c277015d04962c98566815f00ac30b802b071a0d3c359930310b60cbc057827b0c1624bc49540af80560e341a786b3060a216c7c9832f06120a5c18a86130e3a3bdc515802d8d6e1acc33891df099e18f2015c02d00560e3418e804f9a2601e40278356805b0e34016409b857e0b1c3218208805b267442d8e53004200ac0d4833e80570e3404d8d6903de183c04d8125260a07bc09580af0dc20cac2bb86c1215a08ec015802d016e0314303909309f20d9446c423b813604941c6832b015e1b8436081ef260a394c5f0850d1ffa06542b68b9283df04942a8812526120494057838d065615dc98186c103de1b8485680b7018a13fc0168b6106ca1b84130908d06f907be0928577065602bc370809b071a1b04982812b2606394c47b85cd05b61c8c12e826d048e09ba092c09b071a35a404d838d015e049411e81ef0476095c8728da112960d3c89d84110d663af211ec72721cd07be42d812501360e340578e53045e454418480330062143435982a6824b07bc7e6885b01360e340f7823d006602bc4a58243024a0c3411a871d06450c36057809b071a07bc42d81d90846077c1828fd301a61acc90684d3228d090e1c6824303de44fc42d809b071a07bc11e8033255a170c0108031015e0c34182831504da3f4c3599147086e48142f1858d0de64a8c707412580621b74092430d885a0d2c1fd41ef83de18540f78565071a1b047218695088507be04d838d03de0d44096812b069e216c05786c105b61b4c8a78a9f0a1a1aec2e6864a85b71b0430d90591ca507be19886b30d72216c04d838d015e394c71581ee854f10bc13d8ebd0bf2186a112c58d172507be16d8ebc8137026c05786e1071a0cac0f7837d04b2255c018911a813702bc1c6899d044a1ca420281e50136216c4234225862e026e04d899d0e520e34057885b054e10140ee8423044a0d4435c86b3066215241c680af1c8e08d451982db88b6186a112c99d054e216c04d805b071a1ca420281dd084602bc723823504521cb430d86dd04490a9e136809b933a0e3405782a70612026a153c85b069e1acc35c83570e5210141db9069044b0e6c2a4409b871a267442d809b07ea111a04dc305071a0d5c04d8f93069e0cbc956899d063a216c19886b70d661ae439480af1c8e149419e840120d243c40ee854901a6117440e880508ae41c494c825b212618f471680370c36174c4d18cbb1bee0c342e2806712b208946de8e9105b63bfc06e84ba844b0b4c1128e65054e187c6e8439b8d82141c02d834b045217bc1cd45078bf209ea22cd0690a9110ee7ce8242886f141c40f44279b1a1d343d582ff1c8233a2211d069259e053a20ac4c909f50fee3609201223a25321cdcebf20b200d20d4d39b082902be1cd838d015e06a41ab939b009a068a1cdc38d015e06a40968f99067f01e418a82438e3a1012057c243015d0b2673c8ccd1a1102be1c680af086a177c2f08605015e141c0d4843708224c0c7d6815306ae49946b4851709ee15341f286c1067a) (ReplayFast.packedGroup 6 0x60c180830b12621b643218143056618ec2a58ebc830700b411783550d6e1544360802b002e190c8368e5b058e094c04b8099051217c40ab80d30b321ae436c8f670a8d04960168551023204941a4931304ea00b40158551002e190c72d812d0256215c11786c1058e094c04e809703320a341448e5700d601847fb815710c218d2092c02d0aa21b0401580170c8604648368e5b045e0d5435c818306020c2c5c9817d01a612840924183805a154411783550d6e1ae4360802b002e190c08c906d1cb60b1c129809701320a242f8815701a62e4c0bec595252d055e24f86710c6904664ce802d0056154400b86430305018637c86fb0dfa18d40e78424801b00ac0168551002e08f4117800d00c20d3c197805d066236047e086710d72190c72d86130d822764116901b20da0462030c02b005a154400b823d0c261b0413a83490f321f1c8a48fc10df233aa006c02d0056154400b86130c8608f472d86c111f2450413a827924ca3eb435c879904a600341448fc10ce20184836809701a604669148b9280c3005c7d6879922821acc35c85c10c860c341d18e310176053c75e86e30e6e33ca016c0610c0a0184886802c81ff00f432f402d80c208d401580170c1e17043098641047a1b04016832d1f26001c13a826704f2017450d8fad25b2438c6c0906d1f8213dc338870701fd00b6030802b002e17043098641047a0c3401692651f5a046436c86370c6a0a5c75e80d126b904667d692650db219cc338829721524d7475e402d805a018411a802b002e184c11e86e3023249947d6873702a605f4096815682fb08f411a86131f5a4994360864120da09e413382750b82174c01583550d721acc84e817d229200dc0d38637052e02f406681ed0345069e36083550d661ae484e861d073236cc37b8701034e06a48198e051a56056c72241a985aa0b4c77541a79da6370c77e8d39122e3aea08cc0610056005c309823d25b201840158017005a09e42e086130c8208f430786e30231062e7018e00823300ac3608fad02a6069c38d8119073604f40c58705267e18d209ec4170279046638d86b90d6642742098119094a4cfc067877c834f1cdc0f58cf2805b01840158017046a184c11e86c1005a1b641ab805d0b824e849328fad0e5a05f20c5cbd7019e3de2016c061046a00ac00b8613047a49947d6802d06a601740abc42d1b020a5c3398fc0805b00ac00b8061046a184c11e92651cfa3eb430785c10c821b0435c86b302fa0174029802d04f6055c9578f810ed501860c58607035e08a40d381a90656062c36086db00c209045c988730b0a2f521c7c8730d0a4102030c1af034e06a419580610d820dde13086db15123ed419b421b86ee0eaa109c5fd0c6d07f61c7808910ae40dc01a41a7831618fc0d4832b00c21b0490a86db2232198c38c887b0c621c341f081af045208cc4a181a715d6423c4ce41af80c2436c0d4c18b0056086a0bfd14302fe394a0c5c55d0315069e42b80351fee18d431d8673052d062e0d3832b00c21b047f3834f03161b7c12c9227035e0de40e490d10b8e07f420e82051cfe031466b418b8316069c1958061069e083c5cb8f6d1729062e0d386db065601840c5834f04523f9c096812b0d8206a410982419cfe174497f421384c22a220d4c34f00561b040198e4b0f99062e0d3832b00c21b0436d818b04b2489c0d7866f06f207242e385ff212e00620c5c061034e06a469192310316255a0d4c1a7005606a436d8213136106a60d380610352163c7e4935312ad06a60d486c70d8a26aa0d4c1a700c21b9441c880f0352267c36d832b0d82267411c862f0c9a0cdc4d082410b6217aa109c71b0dd6263c4ac88b1134906a64ce8fd5146215fc11c83df220a23d20d3c55d0056005c3608213065a450c03084231ca63e4c1db8229034e08cc1fd801703522e52211c02b042601847c98229002e069c8a1823307f6266a109c1a70056084a019c57f1d32463472980330042219a1cdc71b005615fc2d7885311461f7c68d86b11df24c521c9c6b121e24c5212bc6d70cde171c8f283af072641042c585ff07c6182c7c882e91125069e030899d034e00ac00b86e31726392c72984a325fe119a0d3c02b002e095c00b861d174a2aac375883310622cb43df87b9034e2bda1c9c5c70cde1b5c25583930c6e1f9491f42a7a6761c3a030c02b070a018410dc0170e32246a084c7190cc617543864061870a00ac00b80610212084e109855d15f21c6c4cf8b95123a14245568b2f064a0ed472c42138aba086c1098a870d922bfc3748839107a1cfc3e78ae10e3627c41538af484271c6c00b839b16562a3c2bf891d0b6a493441986c9165214141098b3087371c6c00b861d07363b545cd86e9123a20c43dc8ab31aea2e421cdc6eb106620e4418883d0e7e1ee43e787bf0e36069c55489df054f15fc46a41a78d92332c1928fbf076a0e741af8e5924c2041e0d3810702f21dd40fc421b931a26944ba897f0d920ed49308958842716c446141098aba00ac1c2801700c22e945cf838515561b2437488310f7200ac00b861d165a042457b8fbf076a0d7c930881682131b24374883d0f9e20c43dc88330f7e00ac1c280170c3a16c4673922d00962bdc2968fbf073a0c94461835f03f202040fa81092636103439a40618d82095c33482570736))) (q (q (ReplayFast.packedGroup 6 0xb43608405076e3e4a027c6c100860cb4016860720da013c11a83b70c95013e021802d0d8241b43038f930c0a1014325404982e2010e0168609005a012419586c100860e14102800d009e2444729404f8092010c0068875005a0cac360838504b2489c102814b1035012601580430352087c864871b0af607147c14043805a182410f804f005a012436f832b0086096491386c1066e4aac210404f805a012436f832b00860964006929d0052423c4dc4049805600b4006804f0092048e38d866f258a16d41d7828902ad013e0158123005901265ce871b10821b5c0244043843e00b41c2800d0e36049467580430692182c13c804e808700ac006802d070a046438d8125045e010c1aa88410dae04ac5a888e517390496015802d070a048e30386c120da095c302864a808700b41c28042809f098c0a140438c86010a024c57f11ca3c643ca40338a164802016c243001a00b4019832d22a23e4c114824105b60904019802d001a05fc5ce403380660904016802b024a1544117915100921ae4359832f041a186438b804f024609ec72b82bb060206241f18d15038a067a106c241005a04948a883310aa200340158ba70d661ae411e412580661b040928611240506be05b8078824b087c019802d0d8241b4092832b221a4d44325838f06ed0496360824120da1c6c019802d001a00ac11682350466192c1068125208243242c28d830cda1a1c9d18e8e824b4aa410781af09de2e7409292be835f10d439b82631e1a096c0d788012022091a106c35120fa1acc198820d1f9508b6015800d005a0904116834e84df18545d340498aa20122019c033005a00347c28ba682fb18445d34033848200b4019817c84c707bc435425b84fe2fca129c4d10e19090e0168f84848300b47c28118847700344dc417d9f0a06a2093c50f024d04962bf871b032a05f4092422d841a2e7210fc00d174d08362bf918d0d721acc11641af8bb233442d88bf682db25242d5412384b624bc10f4059a23e4bf2016c02d11a20164091812d072200b41a4826704e20034360816d03322e9c83682b9173a2fa42bf820d05f105b60068391174e016401682751b360e440b6861b0692048c00681af173a214c1c985ae835f02248708287218905f6358931482db0e44016800d0d8219248368ba682af162c1f1402d872200340168157071e2e9a0abc02d0c1e185c2b2805904f2099c13a82710722003421a81ef0e6e3bbc6a98ec91e3a269c09689171bae3fcc04f80bf064d00b60068391174e003401683910d821c6c836864b0c2623845ce4059870a016430786170aca1c64138800704f20e44006802b03de050c7a581ae828710d439b8e1b1aa605940ad8eaf1c6a39c2030d0c7028501661388007070a0e44006802b06aa1ae43598331024608f402c8f670a8e163c2cc823b0326067202cc02b001a0e141c8802d04e2001c03083550d721acc1988123047a09e413a86c102ae05f4923805903da065c0b6415782ae016211ec22d173901861388007005a09e41c28391001a00ac360812306aa1ae4359833100c22e9a11dc6b30d724194949920f0a8d055e90d92931f12491c0668f151ed104963be81bf0e21018638d906d16a20184116907d0c96177c0ce80210c2607440ed84630efa3e2c1b28b85164e2e0c5788a0d07da2a9202cc15300b1018673790c90b0a033c841402d84f209d4138838507221b0401693a70c86094c26d828d0512048c8368097013208ec1a4809d033204ac03588d11cae215c494815709fa4c4c030841b024a105c249861a84770e4413a8271005a00341aa86b90246094c14493a709b6025c32186b7013217c40ab80d302fa1b048368bd8805b00b41a481af04ce09c41c8800d0d82048c096812b0476214c5d3423b974e1ac495d86af20da15fc2b388670c5a0832016c1af04f209d4138838507220034015800706aa1ae4359832f0662048c0be814f045a491c1fc817508ce33cc0e8819703da02f414b8db3005a09ba116c71b16a24c520e7c62b054d06be1c881a9801a2e720d3c021003e19cc3388297094a18ea0c1c6370c7217342524143a0321c42092c6c1047a184c87141238722046600689a680b3119c679402d93f21ef44f7400d805a04940158551002e190c0068fc30b8e1b5c337884b0c16016413291d91092152c11d8f4c80b300b4117802b0aa2005c321800d0c0a396c303860b0aca04941a788f90cde3f0c2e386d7058e4e4402c80551ac610642ff82690585010e33792c51f86171c36b866f0c16099c42491d90a9613342c78ea1089a15a2006c02d0aa204940248043005a154401580170c860464371822f024a0d3c72d88f9025a0034091861a808700b42a886c10056005c321811920da1b8c092822f08ce0d3c35b8e5b2276055c00682a1067a186c23480431be2099413b8d471dca3b0c79d8d99007a12bc9ef4043805a1544360802b002e190c08c906d0dc604941178467001a186c1a786b71cb644ec0ab86b91f260b1c12980971ebe0a2427e80d304f605f424784890486476c0214125805600b42a88017045e0464092832d000e44e40cc865a824b0464016802b0aa2005c3218e5b045e1b040928143069204b4095892910ae01ac900828d21aa098c1294143824a046401685510056005c3218e5b045e0d5435c86b70662) (ReplayFast.packedGroup 6 0x198c820420d94621b6c096870d20aa16241eb420b8c7e38ba0a5c6db0cde0964305814a8087267402188dd1335048e36d90908093212c0914043933a010c1058db1041a005c4ac884b00910836003897512d22684364891f0a42339a0bac8b113ad033631f80cd05d2084a021c043133905b6011899e8087010c1c39303004636ec2ae828c820b19bc8204043820a0834394899b00862382082c55d0046267c106800702da1bac41988310f72204c3df82a1134a25a44d089750d3e085410e86c50b62339c8c0831f26362794281840d020a266c2bf8149262a159c4bf8175092a1a8c1dd90e9073e10cc81c416d8aba05b40118007051b1bac41981331c2a3a9c4aa85d712d105b62ae816d041a008c37588390e7e266c2bf864d051a136433f89a4851b3a6439492bf051607941f9812d1d5a192c8e1416d851a05b42bf899a85230c54182885b01a505b6394871307a20f4c1f9885b02d90a3601186e30c3608364cd820d0c8e3dec3538852841b3a642bf8729051a08342d4428d82922fa42bf87290e1a1c4c0b986b107a20f4c0c68567005e00c414b8d8922110a2e394858085131c74457425b800e422a121c1b3097509060739030847719ac68842398622364a117c33b21f1087e44e8866839f03c404f8229003a466a0d3cfc311261bd40e74173a38a477a0a0c85503c61c747ef84f5043d04f642a849d067d04762078af681934d242254047860e35cc1ff40238c0a184c02380c90c1e1b8c72186eb172620e440781730045011e120814101920db4023811d0db61afc9328fad1afe2e4c1b693a10c821afc09e822f013223cc0dd91b103d905060038241019219041b686e3008e05040d3823b0a9a298c57b812910a1050602390b5172503262ae871b19d608d412d8141008e28c408e80070d7e1bac41c873f048608e45958b99172e2e6c36280c913a6103c4f84239823a1c6c67586bf008e096c11a8a310282090c375883310263f5411c83b303a23b6459a82891665096e306825a85132b844fd87451661096e38d8ceb008e28c411a86bf0dc6183c427824311c21cdc37588331026096a11cc2391faa4afc1ef90fa84ff0ccc85d83aa84b728445cd8b9717321d1457a425781ba40a2121c6db06660f6489090cb0031090602386db1fde267211dd0f70b824e8435f858f0a1600cc19a8431061a37ea112c41f0c69086e370821a823b184c02386e3023a0f3c11d8e432042183c112423b8dc604747218047023a153c11d422580de08946f7411d8482011c08e871d079e1b6c83082e5062e18149a3422ba1de091a114c1e31c1d089607e841482573a7478183bf1e4d04763028241008e095c08e864905820b1c1c3812b07fa01340cb827b2392081a095c3cb078604aa08ec2290482183c08e86eb1072203c011cba517462d840118ba0823b011c12d82430452011c120825704b61b8400386bf04fe178c11586b50b8616fc87a929b023a40ac13d905d105e0fdc0d1411d87fa04745b581df04aa089213fc25b0452011c12b80070d7e3eb48e785dd04fe0a2482e8ced03be068a144c27b06de39fc5c9427f8e3a0ffa12dc387008d095e114899c848f078c3998fba8453011c114838704870f3c26a4241808e08f69d088c68477157c2ab8996846719041144205879e1b6c4954047808e2aac0238aa90c1e184c471412b853e184c932822a808f04ac0238017038b19247cf412b800e08ec0238605002e191436486e710661ec45319217174a2e8c5d088a9040a3382023c23d0d92090411d860f0dce20f43e788390e7e20cc3df87b106da4e84320861d038a001c35f85d30c2618149328fad0256298c48f9217008e2e9457b8b2d174208cc7b0412b8dee061c479812a848319047cf423d972608ee2ae86c90dca20cc3d88343000e298411a80170c1e1ca430988e0846b1afc320906c846714b43299032845f06740d193bb030a060404c812d209a04f2116c09f00dd08a635f8f7a843f13b4224420d83ba0ef2105c00712d108161518a1283f30f2438e901d249107163078613133a1c6c470899a834f19041b685c124ca3eb40e28673034e0a5c21641f78552376a098c031005e04c431b87730f920a5a0e2d2f11f820a5c068905a8353025c8f3417fa08e40340fc417189961324389415784c63cb20a5c5c71091050e32387090e1622da09ec64302561bda096c6730ce2034a095c8670dfe07f2092c64703ed046631f86631ce501ae38e83d125a9013e36483250e85010e74c84f1008501260918016808715fc95f81e511b500b64a485ac805715fc686401587a60632006c71d019a033c1e98ff8800f00b40218007070a4d8a003c02d0c12010c1969143005a1b040068785002a08ec015822f051601ac003402b8d8200b4021832d001a1e148a180150476394c01580070cb2082c3ec806b004a208c14890c90b0a210438d8d57074e4494747402b8086450c1388e52802b0034765800d0d82010c196850b2402163c9528f8c801b00b436b8043065a450c360804902321f64096800d030e00547408229051645b4012400d8d82010c01686d7065a01248a181190fb21aec095800d005604f428a804f045e2e9c30282a121c21b5c420871b203638940698b7f01aa025c0cf82bf22b615f439b82631181013e0928043009e0092092c043065a)) (q (ReplayFast.packedGroup 6 0x3d476b80771dc2095c24d82a105520a9430e8eb522263b4203bc0631a5a01dc7c841fd80ca060477180d520fd076677381ad00fa060477184b501aa49e40e880650302018c69680770b4e237a032c1811dc602fc64484691dca11f423b84711a5a3b7476f80f501d603cc20885291dae36dc751845f1dd219f416882491dce07640d6883703fa14e40328e48849306047718ee508fa34b42388edf08ee3b7423480f31d4642940ffc1611c9107660c08ee31dca11dc76e847d1a5a014c2388edf082211a405f845f1bba17dc29481d9220507f60c08ee3096a01f406a86ec83b302ec05e80b7067234ec828419da0963b420c2c5291dbd060607b8d2d01f605f6751812d82d63b92083c0d91c0d013e0838b2d1726013c4ce800714c604b4555817d174a0bdc0c2819d15ee061c0c08ba70d7a076484f83b30e2e21c437b41d983022e9c003804f054207641974181800e298c0968aab009e36c40c0419d809e041c596817d174a0bdc0038a63025a2aac1da88cd2326083c5cf861100462e9a0c2c04f020e2cb40be8ba505ee04b455582a1133a00945d1902515ed05f6137800714c6013c6d8860f173d04b60038a63020e2cb4027812d174e18545d282f702fa2e7c18685d70c9a1f2c93483e882fb001c531817d025b041c5968b93009e26743718db1025a2e7c419883d00461ec43e7820f068e407c08f893715ed041e02781070dc6001c5318185043604b457b8db110662e7c3d88fe3004506160038a63020e01c4555818186222e7a083c2d302fa2e7c083914f174d05ee15587b30f3d041e5d38b93133a041c0bd818707920c620bdc04f043205ec3da880722a618245d0417b95ee21a40274107809e0864150899d004a2e8c6f68af6809f013c5099177174e36ec0388248809f26745c9804f216a2bdc02781ff174e001c509812d10661ec4531901f041e008c0838ba31f462e7c40185211ca904b65d381198aba1baa083c643172626743d887bf020e001c531901f1f46083c08f817b02320b140d0827d2229046604c8197241e0462083c7b10c862e4c4ce800714c6407c7d1820f023e080c0ce81a3277606140c0809902f604b40fe404f97262cb40ff8ba71426267400b8aab0c3a1b24373883310621efc3dc833115ee0ed40278f61073a0d7c08393788663061c866424984622e7a0ffca131726182419889a9000e267438b81ff17462aac5318ba119d60c7c36685b9173e18642b2824917110cc635e87170add0cbe3088b9e865b33f425e859a865734ec1bf42fd9e860bf473442c98816125c3a8809084bf0d640a281531cea09e471a93131ab23ac40b28e1e82a711a412f850108c64d0c01881530591062e36290d9243d000e001818a81830f3c0604327819a266a060c54f070e231c0448029011603040a891fb256a18ec13284d4864b150474285a484370ccc75b88c682630f0c199821b026109ae38e81e304d50c661d683ab0c5a4eaa18ac6410ded0c46183900e846308c4011430d8bae2082183c20f00450be64208a311eee034a0d7c01b035d0b6e7bd900085ab0b3430042d3800e298a161c4610bee20dc29a87f8847f0804003823e8567189442942a78be634620acccf31b1e0a9c0ac816719f10a9e6c78cdf19c50a7e69c8f0f08de3c32149ceaf1d6211bc692425f88ca118c05f940e84a7130c2608f328477457468c870c8457042c12f4229903a17fa113c02f003a08fa0d3c5b92091052e12c814b0cde434c37986f51d06134c0d340038006380c1548e0a843f00647da815082f70cd40bd41a784b21b6c0a590d30cde182c3218f9106c2069a0ecca630432284a0e7c33307b2445a0bdc2271fc105b602d823e82834a7c103837882630f0c85e411d81123e52038c00700e104668c6821e812f15041294073861201ca038c55d00e101ce0f188551bde40842d78fe91f6501c610e80730dd620cc3d887bf10621ee4038809702322aac364811c812f0c240f1885520423fa41d98097150e0c7c745872515e504661e481191725025e7d18d1f25bd01ce375883300e2175c03985d7142501ce4ef807313e248740bd8a0e80e722444ef407194c6025c375821d10aa29ac52086c900e2291c0a48a6080e320e439f8833100629840388a670b6201ca08cc18711022b0408c83ad219e1ae41498541226504660c383ab0676460a084cfeb1a860672066c2290456064a04bc6170212087404b885b0dc6174c2b284351c8604640668aab0d921b9441988031cf62e8a066c647062e1c9c06683d307a21c9c7138e6d0d5e1992084c6170ba61b8c10e8097021215947218aab0d921b94419880314c6175c2158e55142d046618b87270f7629d491c84030cce076411d87c52506457413c836482130c5c4898727063218fc3038663023205b430b856524e210d4721813f02820f4409881090d5e199486e41318c7e1a9c354829f20a204c48638fa0828305c481e4097843a0c5c81083d307a2078c7f48855039e181c04b81430281073e34983d3048e0f4442a81cf0d1103366b882712381025e32383110e4e078c8108d3d0d52199406691c1012e47ca066c0cd26fe034a14fc6a9195632f4332827909f2353a10ec00704390a3684d930c844b085c021421d8086083c34f896884171c64105416d8d6a0892021c04302d9083638d820c8427) (ReplayFast.packedGroup 6 0xaf415d8ed7206a00ca00dc0090016418c029801b1d450196004800b00a63a8c3e18c890002014c751800b001201440ee90631a5a038c39483e500823b7c2598069057a3df475a82b905760192028c00900823b7c034800b00a63a8c00081e903d606940dd81c1037e0f947468ee71db601fc0288783217e0a840908ed680a3014c7518001001207a400dc1bd1c92002c696815b0035002600580531d46066c70380510011019676b93311da1014600580531d46066c7038ee5000233b428f8edc8083002c02084890099010600580531d4600a6004801b813a381a005c00b00363b74000845519da34b2005c01b1dba014c751800b2352022a005c0531d4606f400d8edd000202240a78789003a381c0058ee502d234b42418078801736dc0298ea3037a02243c48e07008201440a7802900ca007429280dd09b2000476f806900163b84880846900f20fc2005c0531d4606f43c48e0700824a94746814f020200c400e802f0002024476d81b102ee3b4416f8e97001502460de814f00520b8c67290ed0db21c6c04b408980363b74044808b9c0e00046768008811314940298ea300a2006c76e8db709b200046768095012202240458ed11dc234b401c80dd09b225c424c87551dd240142948edf07e24bca04acd2d0072149426c841308223b8476f83f12201024602e81bd06560b8c1fa90ed0d12079a028c01b1dba00046768050811f15745f6405f81ba4ebc048405180363b7402880071b6e03740298ea3191234b413d803927be017c2f087490ea63b9422a81691c0e46a483490ff0dc24ba412d4051800233b4696847d1dc9006e6db80dd0002006c234846b08f23b7c696827300f209dc75a80211dae0aa482f8e230eb23ba43d582d127c9006e6db8051011e025400380290036225c09a81291c0d0256696804500a63a8c0328e20811f01446968ed71b6e043c3aa87e30fd6467c82f8dfd05420a9475a8ee91da208046a882eb05323b8430e93f080a336dc05b802100a23ad404a82771dae417c3ad87ef1bfa3ba4711808e816f36dc0008079012b1224047cee519e23b7a032c4b7096a3ba46c88ee680a701940298e0702ce3b92029c12d1a5a00660858007105d002e03e829707320a84774808f05ba1e2a004cd2d02d23b92000c0011d4607646db800900163b9a000c0010176014c76d801900c901de50e91aa80a7002477381811dc6014c0eb83e71dae03d4083405380123b9c0d681811dc612d43bb87f70ae9006608a8371029d002677280531d46002400086b70d6602ec644816100323922029c00900021adc35980bb191203cc696801908a900d6772805308a9002601a80f31d46002476f853d00cb07fc772400980123b740758db7008a060477185251bd61f543a98076806b14940048edd03023b8c69680351dbe00fc0b740358a7a1152004c1811dc6002425b84b3030a3ba2004cee50012000401a8d2d02d611540b48ea306e241a4703403580021acc35c806503023b8c07a8ed7006a1524208848325321794385865d1dd100d600086b30d720dc408a853d1d79002600080bf017a02dc76d81d91b6e002475180f319fe34b476b82cf1dca00d40d881b51d1a3924029c169254a381c19990f0806b34b401c807d00ca035481d40099db604b469680531dca04b469680f51dae0b3c0ec8db700fa1494000806503023b8c05d80b702ce05847038e490a7a1e2476f8d3b00d2101c06440019dca002469680011b6e03b40b58ea2800300246968ee50002060477180bb006a3b7422a816919e2381c76f853d004d00d605b80bf000202f404a8ea319fe00246968ee503023b8c05d8c8908aa05a47038027021614fc29e8537082e0ac401a8ede812b041c004c0eb1b6e060477180951dba002476f8ee501e63a8c07a8ed7000201948d5875b0fde37f4774816109120a9c29e8e48812b002476f8001017e32242088483058500260c08ee3096603cc75180eb1b6e3b9403280bb0d961fac3f490050ea6036470380770012112c292852b004e392203bc0eb1b6e035404840359dae3ad4019902d20bd000677380011dbe07646db80351d46002e079800a806b01f403481811dc612d403280d5006a004c83f4035806a060477184b5025a34b407a8ed705963b440fe87e90fc21d4c03b91951dc101de06a80bd0c66417c75a91130542025201acee900ee01f403481811dc6019406a82d10cfa37f412087e91d461d4c07989711a5900ce69680ff1d6900067738001006a3b8420c80331b6e03bc0be40339dce000401a8ee1083200cc69680f502fb3b5c16882cb033a3ba2019c0351dc200cc76b80f902f900ce03280330fd6043e3a58d8c806b060477184b503fa1fac3f4874b0fc21d4c01a80779dae03e407a8076820f04b4696403580ca06047718c8905a20b2c7748ed1049236dc82f8eb50402398c76e805f1b1a34b40798035020e3a8a01ac0bf016e1044241803508c23e6c2fd810e849303ac6968ee903023b8c294824f1db907f603281811dc6035426f4001800236dc0ecc0eb01da01de0be8d2c8067152c03281811dc632246fe8ee90be63bec0199324800306047718ee7096a01940008ea301e634b401c8e20801734b401c81811dc612d40328e20800301f40c08ee31dce12d403280bd03b214940fe87d10026018c000800b1a5a)))) (q (q (q (ReplayFast.packedGroup 6 0x4adc097844f14ea181c307812c805f185c098802f14e904c609992b7025f390c655402f8c1e04bc1fb864702da00bc7cb412f813a0c5c30b83e5041204cc95b8e431b9e3b0c78b836b1e8104b60e4806d2621028e89882730c2e01346c280f300f2007c14e8f8504d20c5c0518043139e258c44f898a814701346c2831707ca4adc051412787960f32051d05d0146400a090c089022f30e437b40098382002208ac145088a15540a98e752626387a087c619064504361b1845308f611d47764107820e3d6c7a9846f1ac9041e0838f4f08ea3552083c46d08f6357207fc2d9036a0d741e0811281eb005402740eb9e363482072c2cb03ea1d5a002c369000a23ea071c42b1d4d037e05e83df041a448206ec0dd12e1035e2638fc6806b03ec01a40d5831e0642063c58b0285028e2ae8ba6812f18fc09f400b808a002a029c03d018e0b52020c11f14f100c6373883310721e7439f8f5d03e223aa015c23d14d1005683d85af1d3215fc38d8015005607840ca93150ad61ac4020809700a500ae00a80070265005646e8014804304a44ed40159d3215fc7ba80150056243400b80210afe001c5d88031037e035c82083ef01be1ac43538567262a028c9928d1507c6034417680d5072a000412986950bce48ec6e28f2f1b963ca40f7807681af00c406b802a81bf06fc0038015121a005c2bf904107de1ac43538567262a028c992915f22b634541f180d1072a035469e82fd17a6289206bc1bf000e005448680171d3215fc5ae839512e6016661c82088063001c00a802b121a3a642bf871b1d5a1c4c358866b0cda159c98a8b7f01460162015c021002a15fc01891f91d5a4324358931522be00ac06f80d70c35037e8fc80d9800e0e52044c973043a3a9a018c57f0e36228c74c857f0e3602240df857f0e3600c406885a507de1ac498a857f1022001c00a83952082457c3c380d78922113a018c3ef0d623a6438d80308113333c2d240218afe00841594031a61e034a010c57f0062005438d871307de1ac498a915b25e2022406b80f3094e0084309807881af00542bf803107de1ac498a8811000e0e54820915f089d03560cb80de8113034468d81871ab500c6268857f0e36169430786130f0d005674c857f0e36052400a85af03c607746ff81e511ea034c75687130ce61ac402c9314802b00542bf8e3702921c6c06880bf019e00c495f84c502e2132c04488f480631c6c067857f0292078c90888f4802b15fc0a4871b01aa01cc00a930f0afe1c6c0a480d500e600542b38e99006215bc353871100820fbc5a38dff0c660c3c95f80f120e900c62bf871b0292035400a8567094e00c40c692fd01760a2c46d8448802b1ac428980150e2103562bf871b262a15ac0b986ab0a2213442b784a68193086c03840b7822e00c471185428163151490685f3201102562ae8094814f111412f40958ab62662048c58b22322baa045c6f70d5a0ea2044d051019a1ac409e4087818229a2036c14f022a049a02ac055021a0664097406581c2458c01e904280a701045bf40518efa0f7c38840418afe0fbc1788eac806b167c9414033904e03943d1401b8bc2122c21a400b896611ac02f400989ae034a000c00100a63a8c00d8d2d1dca11540b481bd1c0e41a4019800903da0e247214009800e014c75180091dc6006c69684551dca05a470391a920d200040de810b006a15ec2cf8ee7001636dc01c80d723ea473c76e82c90ee63b8201ac06d032a04c40c6403380a63a8c00d8d2d08aa3b940b48e0720d2042c0de80091dc6000401984e9006a0104043819507aa0632020c0411dae014c751801b1a5a11540de80091dc600cc2748001006a33f476882cb0b3e3b9c77281691c0e46a42929069001636dc06b806319123a342bd82431dc225e43b9403580123b8c0298ea30066167c77380411dae006c69684551dca05a470391a90a4a41a408581bd001636dc06b80631db62edc93d927f059e00d2019cc890002014c75180091dc6002c6db801b1a5a11540de8ee502d2381c0208ed700a246a483486e10066014c751801b1a5a3b940b48e07000211540de81ed079e41a2028c46901ae19ec27784eb03da0f9439386f707fe1a1c67e8426808300247718c890d32014c751801b1a5a11540de80091dc6000402084e90fae01441fa8ce503ce001c5b5405180123b8c0298ea30b3e3b9c00d8d2d08aa3b940b48e0723521494834810b037a002c6db80d700c63b6c5db927b24fe3a7c01ac0350ad2152c74682431dc101060298ea3003634b422a8ee502d2381c8d490690dc2002477190ed006749ec49f82948053231c0aa401b80123b8c248802900363b940048ee300a63a8c00093ad00f2381c00e800702ba0754724855f037a054472389728053014c751801b0052381c01980011dca057472481db00f200740a881af0e4900ce00484911dc500a60048ee300a63a8c00d859f1dce3b942468edd275a065424380071d1a3b7c0d98d8b0faa20bc3b8810102f1006e0048ee30036381c24893ac8037047c0298ea31dca05747248f87265a002c42e81a1040a4a92005c0531d46002c0cd8e0700123b8c77281691a5a1244026400b80a63a8c83180288013002400580531d461f0c000800900a63a8c028801b03ce019405380b10e520f94644800b20c6010476f82a11efa) (ReplayFast.packedGroup 6 0xa0417782bf0582026437a821f01be34ec8fa8129068a3f3c6f98e091c32085407f4087817a02fc68e40838e36020600b80d9195615ba03ec081046201f45e84081838a36ec0388073136501f66dd807080f701b45ce403180da2e7403d803100f228446d8807d0106193430980811689020e04183d920aa184c38d8db117a1020e6d880170c3a184c5a28ac3001e1b2417b8db1124a0e5c807873d1ac21b9c66e868304220b741dc811f106620f425b879d0f9e31440e880e70eca1e5c14282ad011a068c4d9407d96420bdc2b280810c9a020c373873d07662dcc03e871b002e22c432091c281071b143028b7481030bdc2b98cdc80fb1b6c387871b16e500c60368079006202043098a2f17be2c2410c832100f9020603c80310c2601fe5088db1172900c6036807916f215945028b2115da0bdc03f820f02f62ddc2b9803080ff01b45bc80230ac901ee03c806d16be184c03d8bdf124e231c4378ac280f701ec0388ac9063e28bc10c807da2fe182c5d8407b918e22146d8893280f3001c530406d8c320bca02cc51d187101363788403210d011e8c18132808317cc30d402f9f4a0d3484c402b8e2611442d540118c320362007c00f005620cc37386c512021814008800f005620cc37386c7000e016448c8db111310046007802b10661b9c36289010d8e00440178883020a221a017c00f005620cc01786e70d8a240400881cf00b2052a017c02b1066003c8f4804f002a2aa2015c02b0f7e00444778007112a43a445c833110b100ae017802b0f7e083c00387b1046e225447790e9008e0d1c0208858805f23f43ce807d010221fc44680071129004648280112222205441a802e8023013435f806d120200bc41988130f3a003c008807d010201e41568ce1111241b449e40798c1e020c04089510b72189a026c06d120200bc41988130f7e001c007801107ca005c0418081128a013467085b907b2251c861862880db00bc41987bf001e00441f28017000e18144a2804d07b2204c189864d075e013a02cc07b0e4a013a017c119001d00460078119119e20cc008802f000e23f402c87bf112a43a445c40598192003a026d197113500be003802f1066204c3d880590c8a003c450804d1169016611e8a8111422544015820f010602048fe8340805f00bc30788ca808f21f43ce807d0102088a017c00710661efc874860f14d5004641987bf119e003c0088071005e011c0e2871d000e0a844448945113643a446283c9051e022a026c307242d011e40980830102189c92b83130d42240432687bf00fe020438e86d70e1e0ecc1e483a101ea22fa017c87f10661e74040807d055e083c0078071004623f2015c023001d004600788331026233c00891110056013c6d88007010d00ae467883300221efc6dd85d3001e01fc03e8081019221f487488770aee0e0c9819305047e36f4748813903322092008c00710660044017802b1066004410d87bf21d208f4464402f801e02046708605120100463df8007113643a410d88c4801f0044007885e8023003c00a8862801f243c027804700fe020c040804d23de003c15c80111d2606640cb8e0d1d4a059c7884011a65e0042007d32f001e36fc008c0151fe9003e007808300fa1c8421f807b1bbe01646f085a90b4a228c0ed8e2901ae376429380111b720b9c4a4802e8023020c03e8dd9014a02b405480ab1bc6004202cc07d0106003c4fb91ef056e0ad46e382a1038e01646e987791b5a078425e8f7080b31af408d82e922b60e9c36a809a801f4cbc007807f00fa481402c819f1b4a076c0f0806d040e367403c84bd24b236a46d588451b4501e699787210b4a1cec90485110ad101b60f081db0e420a1c1924059a65e1c8402c81870952462a02cd32f002a475c2568192809b011c0038619112a016403e808111fa21fc02688d680b347bc30786410c06240403e808110fe233c4848905055a1e6c92b404d88561e82023d177121d00be99785a10106020446b88fd0e3e241200fcc3d186e19f462140038006007c30b8615005e183c540831707ca013421a8e431e5a361c131807116c500be53a83c7078a44c454083170e4e0f9407d93a909e619140238435098e45dc7218f2d04c601c45b1804d0489007e0018a75078e0f147c2801f05ae1ab434a401f863a4adc30783170e4e0f9433d801f0c8e1a140508dc5026602247088e131c2e458425b835a803f183c34d81330112016200ec1330241000e18b802f00da013c105861509da13d40018367230e341411c4003805e013c30b860f01821594303809700da0c5c27a809504e6123403c8043003a000c01a906506fa055a001c079003e010c96b80a107fa3ec404480031431025618b802f0c7e181c027860f0c2e025c34684ed012a09ec1468244812b03047af86370d52173c49782db07f901b630a806c809b185c13982691c860134801406d8c2e1c9c01792b7025e452a017c31707ca19ec7c28617014644c4017806d06b2025495b8a751c86113c78b8d4706e20dcc1ba800104f620ac7818201028102567c28617226200bc07180951c29038e30386170c1e3e144b9896f03aa1fcc75386c50abe1b94419880301c63952036cf85226200bc307812d00da022461c406d90b63e140519131005e181c307844f037a01b4014412d9f0a028c898802f0c2e)) (q (ReplayFast.packedGroup 6 0x102401192eb0c161d1c3a48cab0fa6362c656870b06f232840188ef5192a39dc43c835d0202431c626403199563024237803f004a32640708ca709721d740518525034a14ac0aa8c4c805b1afc35e84850081009e01f803d18f50096013802504ee09d46048cab0de21bd40b18169189a46a408b4027804a09d413b80271812319c37886f50d8200b40b281c3022e042c023402798ce1bc437a8c09005a05940138116805b01c4626402584ca09dc0128305005a182c011806d018a033c22e804904ea00c2036c025052200b4305807b0d7a09d4097401d8d7e1bc435e86f50d82007202bc51d186500960168607005a1aa401281d30222099402b84511a2e47fa02bc02d0c16008c13b82751952302423e8caa804b00b401286f100ae370403681cd03921a9c355854680db20fc80d402586020c2c01686f10f2a02e4136802480af015c0a6802d0d4e1ab4355825926da07342a340578d4e1ab402b82e305c2409a02bc0570c0e00b202bc02d0d8201b407c82590c16008c02b81e716d6034c22e827504ee00c2036c02d04b2182c02b939d009d015e07e8049018a13ea024c6a90d4e1144114402d809200b402740498d4e1bc417182e50e1d00b635e86bf009209b402b80250c3601ec036802c80f71bc49b9858680af000c0248309060a09d413686bf0d7a186c37886f50d8231dc3d48057023e016202bc11700ae04ca038cc0902be319a036c30b0602160a016c6f11f0200b202bce3d009d012613b82750d7e302434b86171952008c23c93868087300c60785e7183100c6604802b995211cc65240258dea080c0e9402385e6000c5b4401781b60aa417d400784ce32aa001c04f002a00c400180230086001c4968082800f00ac011800716d60054518808705f211a4021871b004633ac1104003802a00c423480030e36008c67580430dc6005c024861a80470054001802500460f7402b86e700da21bc38d8015000e01c2036c71b002a2a4c45889e280af010c0118007002a005c11a806c8047009401580230e360ccc71283b107b201cc5bf870f0c9a046441c873f00ae429c33f4057808600545cd402380f6015c08c88330f62010c38d8015000600940118b2b1736083c458901f13e501ee08c80430e3600540018025000e29ac038c175149d015e003801500fe2982021c02b004a01c408c88330086446451880252766183c00a8007024a07ec6b78b7f01a634740638057277608bc09a4071a7661c6c00a8003002e084c33186310c7e1c340c1858b22b60cb40f088a50505010e00a88f1223228c440180252766183c0158015000e35bc5bf80d30122010c5308b99172a01ec72f40438246082c0778f22805700544cd4025800e013c00a8a610056013c00a8043004a013c38d86a70ade01c4015804f002a1b6c521807b94b22e52038c02b009e005436d80710046083c52140718056013c00a80438ab200c2015c6d10151009636886d90dae1b6c0278015002e468c01580431762009436180710aca2f7c2158fe5063e2b22038c04f002a11a40184043802e00540038a7c802f000c00b402b809e183c00a86d117ca013c00a86d1000e29f402780150da21b6c564804f002a1b4436c8bbd009e1b4436b8bb1002a00ac3278be280570c7c36886d71762013c00a86d923461b0c0188be3088a069a012c5b10b722fca006c5e70001000e0018231009e03d4012800d017e033c193400d804a216c001804f004603d400683d31bfe266c123805704590036027800d01ea3ab42c5802b133500960018023001a1c741e49241247a1c3c0218071004a0f6c0fc81df001101c6001800d0e3a0f24387923d0d7e03d406a831509b9010e006871d079201cc91e924101ea01ec2c5893901a607940fc400d80e2010c0018023009e183c36b86bf01ea08cc836807b00ae0034791809f22ae3f7c384902080e303d44cd4043809e03d40f1899a8007010c0388003173d01ce38884d70e1d000e0018073000602ac2c58dee8157000c07a802b0792091c06680f100dd00ae0f188550e3a408405585890055010e00183cf070e110402740038086000c07a80c11361000e0018617015a1c7402186db079e062406188c6815b182c001406b89961e1a021c0f50169000e2b280f507ca000c035804306b20f3c83093610bea47ec1c386211b76474c000829b0abe04aa021c071137601c4001804304e223fc1444003815a001c37180030c3502d603889b2815b09c402140ab880610043d78e38814f149405340a9809e00ce00a8b9c801f003c0194013801e004a052c00f0481028e007903a8143003c6f2409b801e02d204cc00f200d025e0078730812b003c7eb405980b232aa046cd010195022e2c4832c8103086443240798da21af472390c90b0a41041b480b11aed00c6018807880fb00e479c407b879209aa03ccb9b00a3185c028406d94f628b46d88bdc80a3183c2b24031806201ec118806d006201ec03e80790aca013c5ca8051042e001c38d867b00862dac392855d0102020e38d86db07b2073c903827f20aa16246b34051972a1a7c107800707ba2e5411286e7107a1f3c38d867b16d61c942ae80830db628c4043820d05f2014406884e90b1206242d583b303a20fac5954051800e08945b58a31010e0be410686db0aba1c6c1ee867b01a601441ef8c1b065a) (ReplayFast.packedGroup 6 0x45d46c6401b8d7a1b0453586bf17ea006c01492eb00621d1c0408fed0b6e4e22014c03b007e176a00dc6bf0d7a2fd43608a6b22a620243db8a85068d003e012800b005600b4013827b00021bc437a800f022e000c542400f8d7e1b0402d81350266089c0cd82a100fa309a005c0071826002c60c84b7008d002e01580071826009c6018067005a0b3400d8c0d005200cc5fd86c10266011460b8c090d4e1ab435e800b182a0c6c047853d00de1c2c1c09086801700ac0038c13004e300c033802d059a006c606802900662fec3608133008a305c60784b300161c2c5fc8c0b0336003c5ff4047981200cc5fd8029005a009c60182cd000e304c074802b0d7e4be427082a10fd61fb401790130f56300417f82d507ca012a022c4b5014a2ffc0cd8bf9008a017a021cdcd009d00ce00d8c0d0a3e3052014c007182600a460884b10056008c016860b0cfa30640138c03059a019c07480250d7e1bc435e86c100862fec0198bff074a305c3858c0b08064ee40d58b31165e2cdc525922f0129010e35e86c10252000c5364033800e304c00d8c0d182212c401680e90056027403b8bf8805300cc0158023005a001c609860b0cfa306477a8c05270a30041518025004e09ec00d8c03210e0d64014817e80674e14600802b004600b40038c130c1619f460c8ef5180a006c07483e50f1e00a630e92050925006e9c2800726de00b40138c03059a019c60980e90056008c37886bd0902305460784b30036010c01980570a4a14ac023831b130a2ff417b81bd00523b1202bd38b18223054360851d25e62fec80291cf00aa027404c810b19ed011e01286f10d7a1bd4292852b0a4e26147608bfd182e03b40de84bd058100ce60a8025004e3004601802d000e1a9c37886bd0dea1aac1638bf905522ee451b8ec105aa16b41ac84592761006e0158023004e12046078c03180207cc016938906061e345fc87dd003500ae35f846900564dd4003802b182611dc60a402b800e00cc0158cb5198501060cd8132806711f423c846926fa32da016c007004a32746039397005a1d243a98025006630dc0b48c9e8067009435f86c123ea00cc61291ab087a326a019c6c1026600947dc819b021631940af8c4a805b009435f86c1049e326c0168075007630dc8fa843c805b00941278c9b00571afc0204027800e009c1338ca8804f099c1308025000e011c9cb80270d7e1a9c37886bd0c3611a40168f5f0066326463b8c95005643ac03282cb195e1d1c3a6861d05de40543d58679268e03949c780cf20f100ce0128261004e011c0039397005a3d7c63b8c9905463252016c0030d7e1af430d86bd18ee009464c825104aa11a435f86c1005a015c01982f700d22d6202bc0250de235b2019c025193219f4657846918ee43ac3a687ab0e921d4c01e8033271e015c02e905f184d015e3858057195a12d4051405d804a326435386ad0de20dec65080730e220f9c0e58cbf18cd015e815870b189a06dc6564033804a326433e8caf0d7a1aac16782cb194232543858ef5069500b6875874f0fde00f435f86bd0d8229ac5fa82191d6602cc2704027808e001c2fc8026805700f4975874f0fde37f2013c60b04ce00ac011401ba7164ce4608400780ae00b42348027003600cc640848b090a32dc02e8007191d017601e8025193e4bac3a387d3197a10243a580e100c61a9c35582cd00a604dc0508359198e04043858cc50a8612fc9fa80992162051c62a4033809e1af42ae803280af00b401386a70d7a1aac60a8485181e015c3858003182e150c29389231eaa2f0a02bc02d090a015c023804280af00b435e860b00062ec2016c01b004a1afc35e80230c3617940168c07182a30049be8c0d08da303c26385f918060c0c83b8bf8805b006c011807f010e320423d8c7b005a017402b408780461afc35e861b0bca01fc2fc855b098e009464f8c8f060641dc617407f80461afc024c04900fd020e21a8cb8808f099c6044027804e182c02380718d7e008c0388c1500ff32f4237807b886a32da038c0230d7e0124607846d26e9012601186bf08f632ca023c01b0d7e121401180471802320423d8c7b0822471c02b4047804e1afc24280230bf2131c2f2804709f610d4078804900db0094603847b19350126024847b18060c0c5fc404999160c0c6154047804a009c2fc85e5193e323c1818c2f01e2035a013c0270de21a9c3884027808e012401340698432295a013c01b004e1afc35e861b08d21214036807f004a01ec0388083181a2ffc6058c0f18024ee403484091812099c60181f3010e1e9c80980971d3650140808359218e2ff2043c2cf1ff6005c150935517f1020e041851b18f5020e35f86bd0c3611a401286f1080605ac633826718c2012c029407f990230546588cbd18da038416781ab00ea028c3a684c109721eac6638cc11e0a3bd464b407b80f630540b28c6c80f705a428f8c0c80e330c45fd816b187d01b60128c07193e05ac632404b86b2421a013c027181a012c60040498b3e013a023c6bf0d7a122c30d404188d210d200dc271003500b635f847e803700b400d8ca280630b3412692ea805b30240168261000200c4242802308f632aa018c0251932038465786bf0d521a9c35e90af194a11a4395402d804a098401686a70d5a32646048001194a038401f82cd08de))) (q (q (ReplayFast.packedGroup 6 0x3b1c1548dd4802709e47c24005800a00361388f84800f0d942498022800b001413a8f84800b1b4408e8005057e222c0038f55001300542c5808a800f186401180bb017a0474002888b057e005436887211f0a3dd430a838b04f218248ae800906ca03ec00680071e4606a41d38188801b3e1413c838b001218640118609023a00144458f7522ba0d9407d8267021a4ccc30a80bf017a005439080070cf2041c67d808d136e003c327800c801f0c0c5c685550651001608e888b0e423dd42c58589001e02f4002810f00233e1436886190c1209e401184fb04760d92007ccbf01a603c4995400d935e25f44e5800b8aaa029a004d1771f0a00441914001800202c2003c0010add00160008d3c8007000c5ce40018002002c00c8001000e002400286a70d7a1aac13c84890c1609a46578ca50a92003448a400b800209e402c4007800e002400086f10d7a390c12e80588013000413c8caa800f09e40004005800209e402780090046001c65480050d7e1af430d85f3194a11c46554009800e32a40128c9900021bc435e86f50d8212242478ca50b5a413c65585a5194603cc25e8c95000633c4613809d04e6045c63b82c105460082003c0010922132c00080f709f600163468ca91956001c0028ca4800f00042948489194611dc011400588e20142000c0050c2e0002002c005000201c400386072155001e0038023001211ec35f843502c6313a004c00700461afc35e8435181a15740f74007982a1afc03d802308f2330c002807f000200d400b8c6d0a7a057c62a40058d7e001c00580230092004c007800b00460024003804300021afc37884c7009e13d42d48435000a11ec360851d187647d48ce40058d1a038403186a70d56331c16884c3002e14942a38005196206e4792809a802f181c9a140138016008c01286bf193e10d4036400f998a002c01180070d7e11ec041400b801e010a004c0430002002c00486f10d7a16a409740098002010c003801700121afc6558013037a03ec27781ec8013002427584ef004a41bc07d86f107fe072435386c10d5607a45b58127226e1da42a140098d7e008c21a80091955005e626800702c632aa009c4350046002623d8ca2800f010c00086a70d56002460a8547000d003e000800b89de013a004c043182a009460380010d7a1bd4360851d17f6042c7dc8f9717f20b1c60082a9146e156c2778022800f1af423384ef0e6d0006000800f000e002c015802d004e00240098271002e05946354017804a1bc433e816518c2317c638805306b2013438585ab009d004e0008271001200040078025000e002c9cb802b004600b401386c10c16004c630803918e630d403a87490ea6417c6118fb90216057c6244013802e00949cb80630d820b3400d8133003e30c461990eb00a61d1c1ac8013009a1c2c620401b802e19f401293970d7e1bc435e801b18be00742018c7907ce05ac01f8b2f1eda2cda00ecc5f0212057c623401b859a018c01286bd0d8243ac02989170e8e1d341ac87ab01b201341f2810905f60a8c00d815f18e2307c6318ef50e1631a46378db51862015409d401b988a3164009870b18ad005e01286c1191a31ac61e8c7f0266014c1ac804d0212057c62940098002002c015802d004e001c35e86c10012323400d8c3d0266005c0cd8c7f122e30b200dc02d000e009c0048c8d0002002c01586bf0d7a1b041388c7f00a60d6406c803d0111005e01293970d7e1b04099802f03360a840148c2c801300ac011860b005a003c33e8001004a001c00593970056009c35e8271006201d43a3874d1fda1eac0048c93190a0b340f9805306b203641f283f3002e00cc00f851d198d0026012939700ea1d243a987470ede0074639800920be006a004cc73004a1af437a86c11d2a00dc82f8c2301da065c62e81030012321c16082a300060082004c2eb001232440d98178806f1afc35e86c11d4e25cc0c5896e803b00949cb80750e9a1eac3a380630d7e1af436082cd003a00dc01d8c21186601047538973245a25ba020c0ed010a3fb43b7819718b6040c0208c7505d63bd40048c7d190606cc6da40418d7a411c85c835918f20fcc06c403b859a00949cb86bd00a60d6406c83e505f60a8401d803d83c6013a01dc6bf0d7a1b04044838c806f01d43a4875301b9007603a87490ea61d1c7f680dd0d8204cc0cd86bd184207cc029835901b20fcc0194001804a001c0059397004e1afc360827b006e1d243a98001003a01647cb819b044e309c1508092800300dc3a687ab0e8e001c013802d0016003c012827b195219f46578001059a4e5c03186bf0d4e1ab4360803d18ce0bec00982a1195a089c3858379218e057c6264037800e00ac0058025272e1bc437a86c11b1a01d461380370076045c09a809d045500fe35f86bd0d822ec452a869f16a500f617a82f70e9a1eac3a38ca918ce19f40098ffb195e32b43858ca0801f001c00780030d7a1bc42d68bec80731afc3608037007600fc61a8c8b1bf204d2019c6c1026641a40cd8c1d022630a200dc6c11846010461a400f804a001c0059397005600b4013800f003600c403a8f391d661d3c64680b30fde1392018c03b007200f4619809d1841006e35f86bd0d820a84018800317ea28fc00d4031804a4e5c6468c7321d61d3c3f784e6801f09c400740298072) (ReplayFast.packedGroup 3 0x2600980eb001a1b4400b8019010a00247ba400f8cf6004c0068f85000a1c8400e864d1ee2204447d85890c3218241c5827504ce006c0088023000e03c407d80eb021a005c0ac8cfb023e003c4ef8115141d007633d8013001a3e14390861904ea006c011800701d6041c265806b17ae004438580f1015e005c3bc855b0525006e30c86090495006600c801b003a0a8c76384751d9100767858475053d006e00c847b08de0a7c1518ecc8033006c00c82a31a7211b469b401b9a4e0a8c69a401781d6005c00d8d270552334a00dc019055233642368cd4803334a42368d2a802f005c23d846f03ee3b3200bcfab08ea)) (q (ReplayFast.packedGroup 1 0x430c80230c2a18241c582750036001c005801701e20022005ca3d13da002c511400f801e000630c90410b0a3e14368872100f235dc00080b700c1) (ReplayFast.packedGroup 0 0x278001002a000a000c10f002600347c28005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28076 : (runProg 6 (evenMask 217) (s28076,get4 s28076 0) p28076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h84 h94 h102 h106 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1655 u94 94),Z5974,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2693 116),Z7083,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4218,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5401 u48 48),Z1044,Z1044⟩,⟨(R u116 Z1847 116),(R Z6386 u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7304,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4535 u38 38) u102 102),Z387,Z387⟩,⟨(R u84 Z1209 84),(R (R Z5540 u38 38) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2082 u102 102),Z6753,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 Z3246 127),(R Z7647 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z629,(R Z4970 u14 14),Z629,Z629⟩,⟨Z1393,Z5702,Z1393,Z1393⟩,⟨Z2431,(R Z6897 u108 108),Z2431,Z2431⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),Z5281,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7159 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4303,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨Z1911,(R Z6534 u28 28),Z1911,Z1911⟩,⟨(R u57 Z2946 57),(R Z7407 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4614,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1242 57),(R Z5590 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6785,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3302 126),(R Z7723 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5007 u14 14) u38 38) u102 102),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R (R (R Z5733 u38 38) u48 48) u102 102),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2490,Z6921,Z2490,Z2490⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5316 u38 38) u102 102),Z917,Z917⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R u126 Z2803 126),Z7203,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4392 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),(R (R Z5481 u45 45) u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6658 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4666 u48 48),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5622,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R Z6840 u28 28),Z2235,Z2235⟩,⟨Z3337,(R (R Z7765 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5039 u14 14) u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u63 63),(R Z5798 u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),Z6977,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3593⟩⟩,⟨⟨⟨Z88,(R (R Z4092 u14 14) u45 45),Z88,Z88⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1814,Z6298,Z1814,Z1814⟩,⟨Z2852,(R Z7249 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),(R Z4486 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z5510 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u38 38),Z6732,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3060 121),(R Z7591 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4933 u14 14),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5656 u38 38) u48 48) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6875,Z2332,Z2332⟩,Z3385⟩,⟨⟨Z799,Z5213,Z799,Z799⟩,⟨(R u127 Z1598 127),(R Z5832 u45 45),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2602 116),Z7024,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7103 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4231,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5423 u45 45),Z1053,Z1053⟩,⟨(R u116 Z1854 116),(R Z6410 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2908,Z7320,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4543 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),(R Z5564 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),(R Z6760 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3256 127),Z7659,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z641,(R Z4975 u14 14),Z641,Z641⟩,⟨Z1427,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1427,Z1427⟩,⟨(R u127 Z2435 127),Z6903,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R Z5286 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u42 Z1720 42),Z6066,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2745 u61 61),Z7176,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4326 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1088,Z1088⟩,⟨(R Z1921 u102 102),(R Z6550 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2951 121),(R Z7440 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u42 (R u12 Z456 12) 42),(R Z4630 u45 45),(R u42 (R u12 Z456 12) 42),(R u42 (R u12 Z456 12) 42)⟩,⟨(R u57 Z1251 57),(R (R Z5599 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,⟨(R u126 Z3306 126),(R Z7741 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5021 u14 14) u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5738 u38 38) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6928 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5333 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨(R u126 Z2816 126),(R Z7217 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4407,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5486 u45 45),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6713,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z7542 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,Z4688,Z519,Z519⟩,⟨Z1317,(R Z5628 u45 45),Z1317,Z1317⟩,⟨(R Z2239 u108 108),Z6848,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,(R Z7778 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1583 127),Z5804,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2547 121),(R Z6988 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4100 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5369 u38 38) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1818,Z6326,Z1818,Z1818⟩,⟨(R u127 Z2856 127),(R Z7256 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4506,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5517,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z6736,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7596 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1373,(R (R Z5661 u38 38) u102 102),Z1373,Z1373⟩,⟨(R (R Z2344 u110 110) u125 125),Z6885,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3425⟩,⟨⟨(R Z806 u76 76),Z5217,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5847 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7039,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,(R (R (R Z5260 u38 38) u45 45) u102 102),Z869,Z869⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7118 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4256,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1060,Z5434,Z1060,Z1060⟩,⟨(R u116 Z1863 116),Z6438,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2916 116),(R Z7333 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4548 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5569 u48 48),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7674 u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z649,(R Z4985 u14 14),Z649,Z649⟩,⟨(R u84 Z1435 84),(R (R Z5722 u38 38) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2440,Z6910,Z2440,Z2440⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R Z5292 u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,Z6110,Z1741,Z1741⟩,⟨Z2758,Z7185,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z4348,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R Z5460 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z6586 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7470 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4640 u45 45),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z5603 u38 38) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3321,(R (R Z7750 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R (R Z5745 u38 38) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),Z6950,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5345 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,Z6206,Z1791,Z1791⟩,⟨Z2831,(R Z7228 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z332 71),Z4434,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5491 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7568 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4711,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1337 u94 94),(R Z5635 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6858,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3372,(R Z7808 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z758,Z5196,Z758,Z758⟩,⟨(R u127 Z1588 127),(R (R Z5817 u45 45) u48 48),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2556,(R Z7000 u28 28),Z2556,Z2556⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5384,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,Z6346,Z1823,Z1823⟩,⟨(R u127 Z2865 127),(R Z7268 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5530,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,Z6743,Z2074,Z2074⟩,⟨(R u126 Z3200 126),Z7613,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4948 u14 14),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1379,Z5678,Z1379,Z1379⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3443⟩,⟨⟨Z811,(R (R Z5224 u38 38) u102 102),Z811,Z811⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5857,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z7047,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z5266 u38 38) u102 102),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6026,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7141 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z290,Z4279,Z290,Z290⟩,⟨Z1072,Z5439,Z1072,Z1072⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6494 u28 28),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2924,Z7347,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5577,Z1228,Z1228⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6778,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7696 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z683,(R Z5000 u14 14),Z683,Z683⟩,⟨Z1461,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1461,Z1461⟩,⟨(R u127 Z2446 127),Z6916,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z5299,Z907,Z907⟩,⟨(R Z1761 u102 102),(R Z6130 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2769 u125 125),Z7191,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4379 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R Z5474 u48 48),Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z6618,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7503,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4651 u48 48),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u121 Z1279 121),(R Z5617 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z6825 u108 108),Z2230,Z2230⟩,⟨Z3327,(R Z7756 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5034 u14 14) u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,(R Z5791 u45 45),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z6965,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4079 u14 14) u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5355 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1803,Z6230,Z1803,Z1803⟩,⟨Z2848,Z7242,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4472 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5496,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6727 u108 108),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7583,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨(R u42 Z2256 42),(R Z6865 u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3378,(R Z7827 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z787,Z5205,Z787,Z787⟩,⟨(R u127 Z1592 127),(R (R Z5821 u45 45) u48 48),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7016,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4192,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5393 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨Z2874,(R Z7283 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4528 u38 38) u48 48) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R (R Z5536 u38 38) u102 102),Z1202,Z1202⟩,⟨(R Z2078 u102 102),Z6749,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z3242 127),(R Z7633 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4959 u14 14) u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1389,(R Z5685 u45 45),Z1389,Z1389⟩,⟨(R (R Z2427 u45 45) u63 63),Z6893,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3472⟩,⟨⟨(R u1 Z823 1),Z5233,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,Z5954,Z1649,Z1649⟩,⟨(R u116 Z2649 116),Z7056,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5249,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1656 u94 94),Z5978,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2694 116),Z7084,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4219,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5405,Z1046,Z1046⟩,⟨Z1848,Z6390,Z1848,Z1848⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7308,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4536 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5551 u45 45),Z1212,Z1212⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,⟨(R u127 Z3247 127),(R (R Z7648 u28 28) u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z631,(R (R Z4971 u14 14) u45 45),Z631,Z631⟩,⟨Z1421,Z5703,Z1421,Z1421⟩,⟨Z2432,Z6898,Z2432,Z2432⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z5282,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7163 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z4308,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1077,Z5451,Z1077,Z1077⟩,⟨Z1914,(R Z6538 u28 28),Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u42 (R u12 Z444 12) 42),Z4616,(R u42 (R u12 Z444 12) 42),(R u42 (R u12 Z444 12) 42)⟩,⟨(R u57 Z1245 57),Z5593,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6786,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3303 126),Z7726,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5008 u14 14) u38 38) u102 102),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1484,(R (R (R Z5734 u38 38) u48 48) u102 102),Z1484,Z1484⟩,⟨Z2500,Z6924,Z2500,Z2500⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5319 u45 45),Z932,Z932⟩,⟨Z1768,Z6166,Z1768,Z1768⟩,⟨(R u126 Z2807 126),Z7204,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4396 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),(R Z5482 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6674 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R (R Z7527 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z500 12),Z4674,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5623,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),(R Z6841 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3339,(R Z7767 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R Z5042 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R Z5800 u48 48),Z1580,Z1580⟩,⟨(R u121 Z2541 121),(R Z6978 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4095 u14 14) u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1815,Z6302,Z1815,Z1815⟩,⟨(R u127 Z2853 127),(R Z7250 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4494,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5513 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6733,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3071,(R Z7592 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),(R Z4935 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1365 u28 28),(R (R Z5657 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z6878 u108 108),Z2334,Z2334⟩,Z3386⟩,⟨⟨Z800,(R Z5214 u45 45),Z800,Z800⟩,⟨Z1600,(R Z5833 u45 45),Z1600,Z1600⟩,⟨Z2611,Z7026,Z2611,Z2611⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z5255,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7107,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4234,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z5425,Z1054,Z1054⟩,⟨(R u116 Z1856 116),Z6418,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2909 116),Z7321,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4544 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5566 u48 48),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6764,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z3257 127),Z7660,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z644,(R Z4977 u14 14),Z644,Z644⟩,⟨(R u84 Z1429 84),(R (R Z5719 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 Z2437 127),Z6904,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R Z5288 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u42 Z1726 42),Z6070,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2749,Z7177,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4327 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5457 u38 38) u48 48) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),(R (R Z6554 u28 28) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2952 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,(R Z4632 u45 45),Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R Z6802 u108 108),Z2198,Z2198⟩,⟨Z3317,(R Z7743 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z5024 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5741 u38 38) u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2504 u110 110),Z6931,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z5341 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z6190,Z1787,Z1787⟩,⟨(R Z2821 u102 102),Z7222,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z329 71),Z4411,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5488 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6714,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7547,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,Z4694,Z535,Z535⟩,⟨Z1322,(R Z5632 u48 48),Z1322,Z1322⟩,⟨(R Z2240 u108 108),Z6849,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z5048 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5807,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z6994 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4102 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z6330,Z1819,Z1819⟩,⟨(R u127 Z2859 127),(R Z7261 u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4518 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5521 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2062,(R Z6738 u28 28),Z2062,Z2062⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7601 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4945 u14 14) u48 48),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1375,(R Z5672 u45 45),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),Z6886,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3427⟩,⟨⟨(R Z807 u76 76),Z5218,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5848 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z7040,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R (R (R Z5261 u38 38) u48 48) u102 102),Z871,Z871⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7132 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4266,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1064,(R Z5435 u45 45),Z1064,Z1064⟩,⟨(R Z1866 u108 108),Z6446,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2920,Z7337,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z424 65),(R Z4590 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z5572,Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7678 u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z651,(R Z4987 u14 14),Z651,Z651⟩,⟨(R u84 Z1438 84),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2441 127),Z6911,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z5294 u48 48),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,Z6114,Z1754,Z1754⟩,⟨Z2761,Z7187,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z5461 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7479 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4644 u45 45),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u121 Z1274 121),(R (R Z5604 u38 38) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R Z6814 u108 108),Z2213,Z2213⟩,⟨Z3323,(R Z7751 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5030 u14 14) u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5748 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6955 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4066 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z5346,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1793,Z6214,Z1793,Z1793⟩,⟨Z2832,Z7233,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z333 71),(R Z4437 u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5492 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6723,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),(R Z7574 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4724,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1338,Z5638,Z1338,Z1338⟩,⟨Z2250,(R Z6859 u108 108),Z2250,Z2250⟩,⟨Z3373,(R Z7814 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5197 u38 38) u102 102),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u127 Z1589 127),(R (R Z5818 u45 45) u48 48),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,Z3642⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4114 u14 14),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5387,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨(R u127 Z2866 127),Z7273,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R (R Z5533 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2075,(R Z6744 u108 108),Z2075,Z2075⟩,⟨(R u126 Z3201 126),(R Z7614 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4950 u14 14),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1384,(R (R Z5680 u45 45) u48 48),Z1384,Z1384⟩,⟨(R (R (R Z2424 u45 45) u48 48) u63 63),Z6890,(R (R (R Z2424 u45 45) u48 48) u63 63),(R (R (R Z2424 u45 45) u48 48) u63 63)⟩,Z3445⟩,⟨⟨(R u1 Z814 1),(R Z5227 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,Z5858,Z1638,Z1638⟩,⟨(R u116 Z2645 116),(R Z7049 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,(R Z5277 u45 45),Z883,Z883⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2713 116),(R Z7148 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z294,Z4291,Z294,Z294⟩,⟨Z1073,Z5440,Z1073,Z1073⟩,⟨(R Z1897 u45 45),Z6502,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2928,Z7352,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z5581,Z1232,Z1232⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6779,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7705,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z689,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5729 u38 38) u45 45) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2449,Z6918,Z2449,Z2449⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5301,Z908,Z908⟩,⟨(R Z1762 u106 106),Z6138,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2770 u125 125),(R Z7192 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4386,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,Z5475,Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z6634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7508 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,(R Z4654 u48 48),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5619,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2232,Z6831,Z2232,Z2232⟩,⟨Z3328,(R (R Z7759 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5036 u14 14) u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1564,(R Z5792 u45 45),Z1564,Z1564⟩,⟨(R u57 Z2524 57),Z6966,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5358,Z969,Z969⟩,⟨Z1805,Z6238,Z1805,Z1805⟩,⟨(R Z2849 u63 63),Z7243,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4478,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5500,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,Z6728,Z2036,Z2036⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7588 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4928 u14 14),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1355,Z5643,Z1355,Z1355⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6866,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3380,(R Z7829 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z788,Z5206,Z788,Z788⟩,⟨(R u127 Z1594 127),(R Z5824 u45 45),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7018 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨Z194,Z4196,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z5394 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6370,Z1833,Z1833⟩,⟨Z2878,(R Z7289 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4530 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R (R Z5537 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u102 102),Z6750,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 Z3243 127),Z7638,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R Z4961 u14 14),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨Z1390,(R Z5691 u48 48),Z1390,Z1390⟩,⟨Z2428,Z6894,Z2428,Z2428⟩,Z3488⟩,⟨⟨(R u1 Z825 1),(R (R Z5236 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1652,Z5958,Z1652,Z1652⟩,⟨Z2651,Z7070,Z2651,Z2651⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5250 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1658 u94 94),Z5982,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7091 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4224 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5415,Z1049,Z1049⟩,⟨(R u116 Z1850 116),Z6398,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2905 116),Z7309,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4539 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1213 84),Z5553,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6756,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u127 Z3254 127),(R Z7649 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z632,(R (R Z4972 u14 14) u48 48),Z632,Z632⟩,⟨(R u84 Z1422 84),Z5705,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 Z2433 127),Z6900,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),Z5283,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7169 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4322,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨(R Z1919 u102 102),(R Z6542 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7428,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4625 u45 45),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1248 57),Z5595,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z6789 u108 108),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R Z7735 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z705,(R (R (R Z5009 u14 14) u38 38) u102 102),Z705,Z705⟩,⟨Z1485,(R (R (R Z5735 u38 38) u48 48) u102 102),Z1485,Z1485⟩,⟨(R (R Z2501 u108 108) u110 110),Z6925,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5324,Z935,Z935⟩,⟨Z1773,Z6174,Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R Z7211 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4399,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),(R Z5483 u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6690 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7530 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4679,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5626 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2237 u108 108),(R Z6843 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3341,Z7769,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z5043 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5802,Z1581,Z1581⟩,⟨(R u121 Z2542 121),(R Z6982 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4096 u14 14) u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5367 u38 38) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1816,Z6306,Z1816,Z1816⟩,⟨Z2854,(R Z7251 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z342 7),Z4498,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5514 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u48 48),Z6734,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7593 u28 28) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4939 u14 14),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1370,(R (R Z5658 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2336,(R Z6880 u108 108),Z2336,Z2336⟩,Z3388⟩,⟨⟨Z804,(R Z5215 u48 48),Z804,Z804⟩,⟨Z1606,(R Z5835 u45 45),Z1606,Z1606⟩,⟨Z2613,Z7030,Z2613,Z2613⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5256,Z859,Z859⟩,⟨(R u1 Z1668 1),Z5998,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2704 116),Z7112,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z247,Z4239,Z247,Z247⟩,⟨Z1056,Z5431,Z1056,Z1056⟩,⟨Z1857,Z6430,Z1857,Z1857⟩,⟨(R u116 Z2910 116),(R Z7322 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4546 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R Z5567 u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z6765,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7663 u108 108),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z646,(R (R (R Z4980 u14 14) u38 38) u102 102),Z646,Z646⟩,⟨(R u84 Z1431 84),(R (R Z5720 u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2438,Z6905,Z2438,Z2438⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R Z5289 u45 45),Z899,Z899⟩,⟨Z1728,Z6082,Z1728,Z1728⟩,⟨Z2755,Z7179,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z310 7),(R Z4338 u45 45),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5458 u38 38) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,(R Z6558 u28 28),Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z7461,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z483,(R Z4634 u45 45),Z483,Z483⟩,⟨(R u121 Z1268 121),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,⟨Z3318,(R (R Z7744 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z5025 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5743 u38 38) u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6940,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5343,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z6194 u28 28),Z1788,Z1788⟩,⟨Z2825,(R Z7223 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4426 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5489 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6715,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7548 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,Z4698,Z538,Z538⟩,⟨Z1328,(R Z5633 u48 48),Z1328,Z1328⟩,⟨(R u42 Z2244 42),(R Z6852 u108 108),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3357,(R Z7799 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R Z5051 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5809,Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z6996 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5371 u38 38) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,(R Z6334 u108 108),Z1820,Z1820⟩,⟨(R u127 Z2860 127),Z7262,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5524 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2064,Z6740,Z2064,Z2064⟩,⟨(R u116 Z3115 116),Z7605,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4946 u14 14),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1377,(R Z5673 u48 48),Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),Z6887,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3437⟩,⟨⟨(R Z809 u76 76),Z5219,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5850 u48 48),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7041,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R Z5263 u38 38) u102 102),Z873,Z873⟩,⟨(R u65 Z1694 65),(R Z6014 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7133 u28 28) u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4271 u38 38) u102 102),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1067,Z5437,Z1067,Z1067⟩,⟨Z1871,(R Z6454 u28 28),Z1871,Z1871⟩,⟨(R u116 Z2921 116),Z7338,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4592 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z5573,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2131 u106 106),Z6774,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7692 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z679,(R (R (R Z4991 u14 14) u38 38) u102 102),Z679,Z679⟩,⟨(R Z1443 u76 76),(R (R (R Z5726 u38 38) u45 45) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 Z2443 127),Z6912,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R Z5295 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6118,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2766 u125 125),Z7188,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4359,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1106,(R (R Z5462 u38 38) u102 102),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z6610,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4649 u48 48),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 Z1276 121),(R (R Z5605 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6821,Z2226,Z2226⟩,⟨Z3325,(R Z7753 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5031 u14 14) u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R (R Z5789 u45 45) u48 48),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6959,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z5347,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1799,(R Z6218 u108 108),Z1799,Z1799⟩,⟨Z2837,(R Z7234 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z334,(R (R Z4470 u38 38) u102 102),Z334,Z334⟩,⟨(R u7 Z1143 7),Z5494,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6724,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7577,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4921 u14 14),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1339 u94 94),Z5639,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u12 Z2251 12),Z6862,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3375,(R Z7823 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z775 12),Z5199,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1590,(R (R Z5819 u45 45) u48 48),Z1590,Z1590⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7009,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4116 u14 14),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5390 u45 45) u48 48),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1827,Z6354,Z1827,Z1827⟩,⟨(R u127 Z2868 127),(R Z7274 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4526 u38 38) u48 48) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R (R (R Z5534 u38 38) u45 45) u102 102),Z1191,Z1191⟩,⟨Z2076,Z6747,Z2076,Z2076⟩,⟨(R u126 Z3204 126),(R Z7623 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,(R (R (R Z4955 u14 14) u38 38) u102 102),Z599,Z599⟩,⟨Z1386,(R Z5682 u45 45),Z1386,Z1386⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R Z6891 u28 28),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3446⟩,⟨⟨(R u1 Z817 1),(R Z5228 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z5860,Z1640,Z1640⟩,⟨(R u116 Z2646 116),Z7052,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z5278 u48 48),Z884,Z884⟩,⟨(R u65 Z1701 65),Z6034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z7153,Z2719,Z2719⟩⟩,⟨⟨(R Z295 u102 102),Z4292,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1074,Z5441,Z1074,Z1074⟩,⟨Z1908,Z6514,Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4606,Z436,Z436⟩,⟨Z1235,(R (R Z5587 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6782,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7708 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5730 u38 38) u45 45) u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2488,Z6919,Z2488,Z2488⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z5304,Z910,Z910⟩,⟨(R (R Z1763 u102 102) u106 106),Z6150,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2771 u125 125),(R Z7198 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4390 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z5476,Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z6638 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7513,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4659 u48 48),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1288,Z5620,Z1288,Z1288⟩,⟨Z2233,Z6832,Z2233,Z2233⟩,⟨Z3333,(R Z7762 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5037 u14 14) u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1565,(R Z5794 u45 45),Z1565,Z1565⟩,⟨(R u57 Z2525 57),(R Z6972 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4088 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z5360,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,Z6242,Z1808,Z1808⟩,⟨(R Z2850 u63 63),(R Z7244 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4482 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5506,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2049,Z6730,Z2049,Z2049⟩,⟨(R u121 Z3058 121),(R Z7589 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4930 u14 14) u48 48),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1358,(R (R Z5654 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6868,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3382⟩,⟨⟨Z794,Z5210,Z794,Z794⟩,⟨(R u127 Z1595 127),(R Z5825 u45 45),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u116 Z2589 116),Z7021,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5395 u45 45),Z1023,Z1023⟩,⟨Z1836,Z6378,Z1836,Z1836⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4531 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R (R Z5538 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2080 u102 102),Z6751,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3244 127),(R Z7639 u108 108),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4963 u14 14),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1391,Z5694,Z1391,Z1391⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,Z3489⟩,⟨⟨(R u1 Z827 1),(R Z5239 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1653 u94 94),Z5962,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2656,(R Z7072 u28 28),Z2656,Z2656⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7097 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4227 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R (R Z5420 u38 38) u102 102),Z1051,Z1051⟩,⟨Z1851,Z6402,Z1851,Z1851⟩,⟨Z2907,(R Z7316 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4542 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,Z5555,Z1217,Z1217⟩,⟨(R u57 Z2097 57),Z6757,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3255 127),(R Z7651 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z635,(R Z4973 u14 14),Z635,Z635⟩,⟨(R u84 Z1425 84),(R (R (R Z5717 u38 38) u45 45) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2434,Z6901,Z2434,Z2434⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z5285 u45 45) u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u42 Z1714 42),(R Z6062 u28 28),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7174,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4325 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5455 u38 38) u102 102),Z1082,Z1082⟩,⟨(R Z1920 u102 102),(R Z6546 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7430 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u42 (R u12 Z455 12) 42),(R Z4628 u45 45),(R u42 (R u12 Z455 12) 42),(R u42 (R u12 Z455 12) 42)⟩,⟨(R u57 Z1250 57),Z5596,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,Z6798,Z2194,Z2194⟩,⟨(R u126 Z3305 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R (R (R Z5736 u38 38) u48 48) u102 102),Z1487,Z1487⟩,⟨(R (R Z2502 u108 108) u110 110),Z6926,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z5329 u38 38) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z6178,Z1779,Z1779⟩,⟨(R u126 Z2813 126),Z7216,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4402,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R Z5484 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6698 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7539,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,Z4683,Z512,Z512⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5627 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7772 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z5044 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5803,Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z6986,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4098 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5368 u38 38) u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1817,(R Z6310 u28 28),Z1817,Z1817⟩,⟨Z2855,(R (R Z7253 u28 28) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),Z4502,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5515,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2056 u38 38) u48 48),Z6735,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4940 u14 14),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1372,(R (R Z5660 u38 38) u102 102),Z1372,Z1372⟩,⟨(R (R Z2342 u110 110) u125 125),Z6884,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R Z805 u76 76),Z5216,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,(R Z5839 u48 48),Z1614,Z1614⟩,⟨Z2632,Z7038,Z2632,Z2632⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5259 u38 38) u102 102),Z864,Z864⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7114 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z268 u14 14),Z4248,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1058,(R (R Z5432 u38 38) u102 102),Z1058,Z1058⟩,⟨(R u116 Z1860 116),(R Z6434 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2914,Z7332,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4547 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R Z5568 u48 48),Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z6766,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7669 u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z647,(R (R Z4983 u14 14) u45 45),Z647,Z647⟩,⟨Z1433,(R (R Z5721 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u127 Z2439 127),Z6906,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z5290 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u42 Z1732 42),(R Z6086 u108 108),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2757,Z7183,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z312 7),(R Z4340 u45 45),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5459 u38 38) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z6566 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z7464 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4636 u45 45),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),(R (R Z5602 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,⟨Z3319,(R Z7749 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z5026 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5744 u38 38) u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2507,(R Z6942 u108 108),Z2507,Z2507⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4062 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5344 u45 45),Z943,Z943⟩,⟨Z1789,Z6202,Z1789,Z1789⟩,⟨Z2826,Z7227,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4427 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5490 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7557 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4702,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1336 u94 94),(R Z5634 u48 48),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2245 42),Z6856,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3359,Z7802,Z3359,Z3359⟩⟩,⟨⟨Z754,(R Z5052 u14 14),Z754,Z754⟩,⟨(R u127 Z1586 127),Z5814,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2551 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4108 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5382 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z6338,Z1822,Z1822⟩,⟨(R u127 Z2862 127),Z7265,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5528,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2073,Z6741,Z2073,Z2073⟩,⟨(R Z3120 u108 108),(R Z7608 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4947 u14 14),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1378,Z5675,Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z6888,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3441⟩,⟨⟨(R Z810 u76 76),Z5220,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5853,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2642 116),(R Z7043 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R Z5264 u38 38) u102 102),Z881,Z881⟩,⟨(R u65 Z1695 65),Z6018,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7136 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z287,(R (R Z4272 u38 38) u102 102),Z287,Z287⟩,⟨Z1070,Z5438,Z1070,Z1070⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6478 u108 108),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u116 Z2923 116),Z7342,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4594 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),Z5575,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6775 u108 108),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7693 u28 28) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z680,(R Z4993 u14 14),Z680,Z680⟩,⟨Z1447,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1447,Z1447⟩,⟨(R u127 Z2444 127),(R Z6913 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u84 Z906 84),(R Z5296 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6126,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2767 u125 125),Z7190,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4374,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,(R Z5473 u45 45),Z1109,Z1109⟩,⟨(R u7 Z1987 7),(R Z6614 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7502 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4650 u48 48),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1277 121),(R (R Z5606 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6822,Z2228,Z2228⟩,⟨Z3326,(R Z7754 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5032 u14 14) u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R Z5790 u45 45),Z1558,Z1558⟩,⟨(R u57 Z2516 57),(R Z6961 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4074 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5350,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1802,Z6222,Z1802,Z1802⟩,⟨Z2838,Z7241,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4471 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5495,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6726,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7578 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z545,(R Z4923 u14 14),Z545,Z545⟩,⟨(R Z1340 u94 94),Z5640,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u12 Z2252 12),Z6864,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3376,Z7824,Z3376,Z3376⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5200 u45 45),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1591,(R (R Z5820 u45 45) u48 48),Z1591,Z1591⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7012 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4191,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5392 u45 45),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1829,(R Z6362 u28 28),Z1829,Z1829⟩,⟨(R u127 Z2869 127),(R Z7279 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,(R (R (R Z5535 u38 38) u48 48) u102 102),Z1197,Z1197⟩,⟨(R Z2077 u102 102),Z6748,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7627 u108 108),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4957 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1388,(R Z5683 u45 45),Z1388,Z1388⟩,⟨(R (R Z2426 u48 48) u63 63),Z6892,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3469⟩,⟨⟨(R u1 Z819 1),Z5231,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1642,Z5864,Z1642,Z1642⟩,⟨(R u116 Z2647 116),Z7054,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z5279,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),Z6042,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z7154 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R Z296 u102 102),Z4300,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1075,(R (R Z5443 u38 38) u102 102),Z1075,Z1075⟩,⟨Z1909,(R Z6518 u108 108),Z1909,Z1909⟩,⟨(R u57 Z2941 57),Z7367,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,Z4610,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5589,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R Z6783 u28 28),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3301 126),(R Z7714 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5006 u14 14) u38 38) u102 102),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5732 u38 38) u48 48) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,Z6920,Z2489,Z2489⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5310,Z915,Z915⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6154 u108 108),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),Z7199,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4391 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),Z5478,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z6642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7518 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4664 u48 48),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1296,Z5621,Z1296,Z1296⟩,⟨Z2234,(R Z6835 u108 108),Z2234,Z2234⟩,⟨Z3335,(R (R Z7763 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5038 u14 14) u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,(R Z5796 u48 48),Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4091 u14 14) u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R (R Z5364 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,Z6294,Z1813,Z1813⟩,⟨(R Z2851 u63 63),Z7247,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4485 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5509,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6731,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4931 u14 14),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1363 u28 28),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2262 12),(R Z6874 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3384⟩,⟨⟨Z798,(R (R Z5211 u38 38) u102 102),Z798,Z798⟩,⟨(R u127 Z1597 127),(R Z5826 u45 45),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2598 116),(R Z7023 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4211 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5397 u48 48),Z1032,Z1032⟩,⟨Z1845,Z6382,Z1845,Z1845⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7295,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4532 u38 38) u102 102),Z386,Z386⟩,⟨(R Z1207 u20 20),(R (R Z5539 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,Z6752,Z2081,Z2081⟩,⟨(R u127 Z3245 127),(R Z7646 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z628,(R (R (R Z4968 u14 14) u38 38) u102 102),Z628,Z628⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨(R u127 Z2430 127),Z6896,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3491⟩,⟨⟨(R u1 Z828 1),(R Z5240 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1654 u94 94),Z5970,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2665,(R Z7078 u108 108),Z2665,Z2665⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28076 ok28076)
