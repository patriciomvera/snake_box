import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s13187 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953526425) (lf 3162391) (lf 9150666023434607001652)) (node (lf 14027202705) (lf 6375989319) (lf 1116976279532273688) (lf 1117024657037197370)) (node (lf 864779649611399312) (lf 140752589553824) (lf 1117024658043895920) (lf 123153758847072)) (node (lf 3154468903) (lf 132507057660081) (lf 8486367050803601473564) (lf 828752500785184780))) (node (node (lf 73735) (lf 8523358263) (lf 3391797) (lf 1035927976699035702)) (node (lf 84022336846697872777953286) (lf 16174948559) (lf 1116991672695062580) (lf 8486511185782886891584)) (node (lf 1351717) (lf 135805726941383) (lf 83567716024344) (lf 1080990362862747750)) (node (lf 106114751783085) (lf 2023543) (lf 1080949679992897564) (lf 8781541974282720559126))) (node (node (lf 1269899) (lf 9445602263833815416992) (lf 3408215) (lf 1035927978309894198)) (node (lf 12416393367) (lf 53332287348809) (lf 963875882433953856) (lf 1080981565829988424)) (node (lf 8486322024707295297670) (lf 8121098313) (lf 8265105198911463276568) (lf 8191029983444245594120)) (node (lf 12282405043) (lf 17181909238) (lf 9150638997438796218412) (lf 999900283486847014))) (node (node (lf 1695879) (lf 5973352521) (lf 3187075) (lf 8456306746)) (node (lf 12684894365) (lf 69825498701911) (lf 1080981567373705302) (lf 1117021358502264904)) (node (lf 1053936882281627786) (lf 69826572574827) (lf 9150395794262824747036) (lf 8191102041038283653128)) (node (lf 3691307031) (lf 17248821441) (lf 1080962874132201524) (lf 999913478834339920)))) (node (node (node (lf 286739) (lf 9150449853405433594008) (lf 3490073) (lf 1008906378532044854)) (node (lf 1466515) (lf 14027448519) (lf 864776899422322716) (lf 105559827742784)) (node (lf 1008911880453030032) (lf 15504007331) (lf 136348771008632) (lf 9150666047623862812768)) (node (lf 11879702699) (lf 1085498367919390896) (lf 963856087936204828) (lf 101164465717260))) (node (node (lf 1122439) (lf 4362477601) (lf 3359035) (lf 8855401025763917086774)) (node (lf 819738705199775878) (lf 1080987069898670224) (lf 100064618414134) (lf 1035933474257403968)) (node (lf 11611185315) (lf 1071983720075411622) (lf 8265006119719660945432) (lf 1117024657439916144)) (node (lf 132504104607919) (lf 8121147447) (lf 1035913684658733084) (lf 891813892027105312))) (node (node (lf 9887580933094851559428) (lf 98531217785703672605851654) (lf 3391845) (lf 105557948629050)) (node (lf 12416393353) (lf 48934106505241) (lf 1116998269764829248) (lf 1080987063388209224)) (node (lf 12416589961) (lf 131407411765419) (lf 8855446045267516456984) (lf 828750301493461000)) (node (lf 12282388627) (lf 17181909176) (lf 8633895980591412068404) (lf 8781650069469870669862))) (node (node (lf 3288473613) (lf 1486230763019452426) (lf 3383707) (lf 117656200593466)) (node (lf 2080595991) (lf 123160269340878) (lf 1117015861950873696) (lf 1008923970986836054)) (node (lf 26941055131661) (lf 132507192058063) (lf 819740898920677404) (lf 792708307113869320)) (node (lf 1107986675685179542) (lf 3514795) (lf 1008905279289163828) (lf 936857580050448454)))) (node (node (node (lf 1204363) (lf 12953559213) (lf 3162407) (lf 864791188845625398)) (node (lf 1286291) (lf 14966972619) (lf 1116987274648551468) (lf 105561572573248)) (node (lf 11476967587) (lf 1892455) (lf 9150287705672744402968) (lf 1117019159478976612)) (node (lf 16040452267) (lf 974947) (lf 85770363273244) (lf 8191075027137100775446))) (node (node (lf 9739988966106397196292) (lf 106115288670369) (lf 3522881) (lf 9150593966940080570422)) (node (lf 963870385950048390) (lf 48934106488855) (lf 1116992772206690358) (lf 8855473088855513284672)) (node (lf 10846928735012479320070) (lf 8121016421) (lf 9150449835259330035736) (lf 6272523563778688778248)) (node (lf 132503030833297) (lf 16712130743) (lf 9150404810258172526636) (lf 891800693055733792))) (node (node (lf 81605370723245044590002182) (lf 126458200121478) (lf 3457387) (lf 1035933474257109050)) (node (lf 10537361555) (lf 66526963769369) (lf 123154362794056) (lf 128649974808648)) (node (lf 101166211170440) (lf 1062978719843958954) (lf 1116976278525476888) (lf 8191075019440519381000)) (node (lf 20669964338) (lf 17181802684) (lf 1116991671687921716) (lf 891813893100847152))) (node (node (lf 9731940489) (lf 1712331) (lf 819738704125280280) (lf 123153758814266)) (node (lf 35736342732825) (lf 12986944728738332016672) (lf 136348502524004) (lf 1117010363385938006)) (node (lf 103915728511147) (lf 1080995317913796782) (lf 85766739279900) (lf 999900281473581064)) (node (lf 12953526455) (lf 3227913) (lf 1053941275965554740) (lf 8781650087062056714310)))) (node (node (node (lf 872488965) (lf 12684992669) (lf 3211569) (lf 8486367065097252634678)) (node (lf 1482909) (lf 16040845519) (lf 963869285364187188) (lf 8855401031261475225664)) (node (lf 12013854883) (lf 61029808136231) (lf 819738699897421848) (lf 1117024657037197412)) (node (lf 11215908654132681342992) (lf 2023651) (lf 8855446047466539712540) (lf 101165136805910))) (node (node (lf 106507) (lf 1153027620096901296) (lf 3227975) (lf 1116992771199893558)) (node (lf 48929945346057) (lf 122609976533143) (lf 136348502523962) (lf 9150666030031676768320)) (node (lf 12282355879) (lf 8121016393) (lf 83569595187224) (lf 6051207670890045292552)) (node (lf 132504104607889) (lf 1117028512710705334) (lf 94564711465004) (lf 828759099465662500))) (node (node (lf 1695889) (lf 44535120453641) (lf 3408249) (lf 6711476282)) (node (lf 10805813403) (lf 14899822746) (lf 136348770959432) (lf 1080990361923141704)) (node (lf 58827831877675) (lf 1974509) (lf 1116976278928293912) (lf 738665111585325064)) (node (lf 12416622757) (lf 17249018081) (lf 963869282075738164) (lf 108863999901766))) (node (node (lf 11879456905) (lf 1712269) (lf 963853892201398296) (lf 8456536122)) (node (lf 87046201075363972919787536) (lf 140752589668560) (lf 1117019160485757030) (lf 1117010363788755030)) (node (lf 8707709976289488437388) (lf 1974385) (lf 1116978477548388380) (lf 909801897425715208)) (node (lf 16711622839) (lf 3244301) (lf 9150620987438333214772) (lf 16711622839))))) (node (node (node (node (lf 286725) (lf 16711688377) (lf 3227927) (lf 1116991672091082804)) (node (lf 1812127763) (lf 7449731143) (lf 83571944439832) (lf 136347898544186)) (node (lf 1008894837687255184) (lf 6913040483) (lf 1117024658312331376) (lf 9150621011627589025888)) (node (lf 385063) (lf 141303419117745) (lf 8855301932278463594524) (lf 6272640659568023879692))) (node (node (lf 188423) (lf 8523309111) (lf 3424565) (lf 1080963973643829302)) (node (lf 100615582834835) (lf 16175079633) (lf 98965107228724) (lf 8855446067257749012544)) (node (lf 55528894341157) (lf 135805726941351) (lf 1116976278525132824) (lf 1117019159881777254)) (node (lf 132503030849709) (lf 8523817079) (lf 1116978477548732444) (lf 999881586957287446))) (node (node (lf 1400971) (lf 5033746499) (lf 3318163) (lf 9150639002936354357302)) (node (lf 88520954929289) (lf 66526963769431) (lf 1035933476472012864) (lf 1117010363385823304)) (node (lf 12416589991) (lf 1630363545429098538) (lf 9150548914451132366872) (lf 7305604282303086018568)) (node (lf 12148170915) (lf 140754200477880) (lf 9150666019036560490540) (lf 891803991590617126))) (node (node (lf 1695919) (lf 48933703852041) (lf 3219847) (lf 117654455763002)) (node (lf 846764701413228684) (lf 15101321431) (lf 1117010364392734806) (lf 1117024657037197384)) (node (lf 1053937981793255562) (lf 69826572574823) (lf 810733703289798684) (lf 7305676339897124077576)) (node (lf 828762948696850582) (lf 1157561459784024256) (lf 1116991671688036404) (lf 122058139484248)))) (node (node (node (lf 548899) (lf 3959775259) (lf 3244315) (lf 100062269489206)) (node (lf 10403111059) (lf 14966989007) (lf 963856091224653852) (lf 1035933474257174592)) (node (lf 2617548835) (lf 15772442787) (lf 702645111464624152) (lf 1080987064327864416)) (node (lf 11879702695) (lf 9445818464107209818288) (lf 85768618442780) (lf 891789697939456012))) (node (node (lf 1237127) (lf 175926222913568) (lf 3391803) (lf 963870384271835190)) (node (lf 963853893275631750) (lf 1761367) (lf 963870384875814966) (lf 1080969471202197568)) (node (lf 12148056227) (lf 1108012517094375590) (lf 864774698050256920) (lf 5534653800828964536328)) (node (lf 12953460909) (lf 8523800663) (lf 9150638988642703196188) (lf 101165807894560))) (node (node (lf 9887652990688889487364) (lf 98531217821735768159698950) (lf 3457381) (lf 963875879145439290)) (node (lf 828750302635278472) (lf 66526426882073) (lf 1116998270033264704) (lf 1117015860944044104)) (node (lf 828759099600830600) (lf 1071986469458690250) (lf 9150593950447406153752) (lf 7305631303900850290696)) (node (lf 819754100241744018) (lf 2105581) (lf 9150404814656219037748) (lf 828759099868315690))) (node (node (lf 2214731785) (lf 1695947) (lf 3408255) (lf 123152013983802)) (node (lf 6375596055) (lf 1843297) (lf 1117015862219309152) (lf 9150593984532266614870)) (node (lf 24741897609229) (lf 132507192058031) (lf 9150404801462079504412) (lf 891813890416492552)) (node (lf 1107986125593821334) (lf 3383707) (lf 8634085131775761973300) (lf 8191291226307494019142)))) (node (node (node (lf 1335435) (lf 12953559197) (lf 3309863) (lf 7896071254737473241142)) (node (lf 1482899) (lf 16040714443) (lf 819754097288069172) (lf 8265105220901695832128)) (node (lf 12013838499) (lf 7449927751) (lf 702645113209454616) (lf 126452293746788)) (node (lf 16040452263) (lf 974899) (lf 9150548916650155622428) (lf 7305658333195195957270))) (node (node (lf 9740205138888510980100) (lf 141300197695665) (lf 3547567) (lf 1008906380545622070)) (node (lf 1253401) (lf 52232641372183) (lf 100064618856502) (lf 9150620994035402981440)) (node (lf 10847144907794593103878) (lf 6913040457) (lf 864774699795087384) (lf 7305541231908302716936)) (node (lf 12953460881) (lf 16577781975) (lf 94562832302124) (lf 8191246169420499304480))) (node (node (lf 1187979) (lf 1035945575865442438) (lf 3482023) (lf 1116998268757737530)) (node (lf 85772310036618) (lf 66526426767385) (lf 9060515912) (lf 131948912345160)) (node (lf 101166882275464) (lf 16175177963) (lf 9150620972045170425880) (lf 6272631650169745866760)) (node (lf 20669964324) (lf 8523735135) (lf 8265006135112823734324) (lf 101166881636400))) (node (node (lf 10805715085) (lf 1941707) (lf 83571943882776) (lf 126450683117626)) (node (lf 53328528777241) (lf 141302345490641) (lf 136348770959460) (lf 1035945570495938646)) (node (lf 103915460059301) (lf 1080995317913600174) (lf 1035913683047759900) (lf 7674737322161552801800)) (node (lf 106115288719513) (lf 3293449) (lf 1080962874132430900) (lf 106115288719513)))) (node (node (node (lf 2483101701) (lf 864795044384964764) (lf 3244337) (lf 9150449851752004452406)) (node (lf 98966516727954) (lf 1712209) (lf 1035926879402246196) (lf 9150548936441364922432)) (node (lf 15235080355) (lf 131407143526599) (lf 8486322012608304431128) (lf 131949851967588)) (node (lf 11216124826914795126800) (lf 2023603) (lf 9150593952646429409308) (lf 999900282413105174))) (node (node (lf 352267) (lf 1153027620096901280) (lf 3293511) (lf 100064014663734)) (node (lf 48930482233353) (lf 122060220711062) (lf 136348770959418) (lf 1116998269160849472)) (node (lf 15503646887) (lf 8121098341) (lf 1080947480969412632) (lf 828744803935240200)) (node (lf 8855301943827497320592) (lf 2039929) (lf 1116987273641525292) (lf 891802892078989348))) (node (node (lf 1433739) (lf 5973286983) (lf 3424633) (lf 126450682888250)) (node (lf 10537361549) (lf 1654938) (lf 9060728904) (lf 1117019159478976584)) (node (lf 129204227498147) (lf 16175177901) (lf 9150359765465805717532) (lf 6272640657369000624136)) (node (lf 12685058213) (lf 17249018049) (lf 1008905279020531764) (lf 999907981276201030))) (node (node (lf 14026940553) (lf 129756332376204) (lf 1008889888475185176) (lf 1117019159478976570)) (node (lf 106113677893777) (lf 123709957996704) (lf 1117019160754192486) (lf 1035951066443448416)) (node (lf 3288719403) (lf 132507192107217) (lf 85770363158556) (lf 936823495189987336)) (node (lf 136901614297241) (lf 3162383) (lf 8855491096656953032756) (lf 136901614297241))))) (node (node (node (node (lf 548869) (lf 136902151184537) (lf 3293463) (lf 100060390441014)) (node (lf 1237139) (lf 7449862223) (lf 819740903148535836) (lf 963875879145504832)) (node (lf 1008911880453062808) (lf 7181475939) (lf 131950456062064) (lf 1035951068054077536)) (node (lf 7449468967) (lf 1153054011731837136) (lf 9150449837458353291292) (lf 828755799320117260))) (node (node (lf 319495) (lf 11732696719620319854622) (lf 3473717) (lf 1116992771199664182)) (node (lf 118209782161559) (lf 15101206673) (lf 100064618299446) (lf 9150593972437638709312)) (node (lf 55528894275589) (lf 135805189808295) (lf 83571339903000) (lf 9150666053121420951658)) (node (lf 12953460911) (lf 8121147495) (lf 85770363502620) (lf 1071939182068957206))) (node (node (lf 1663115) (lf 1630279) (lf 3375457) (lf 9150666024534118629430)) (node (lf 10805780617) (lf 53332287348761) (lf 1053947874981527616) (lf 117656200593480)) (node (lf 12416508041) (lf 131407546245347) (lf 1008889886126374936) (lf 693629115311538184)) (node (lf 12148170899) (lf 140754200477880) (lf 1116987274044571692) (lf 8191246172719034187814))) (node (node (lf 927837190414745734) (lf 5436416009) (lf 3416479) (lf 1035945568885194810)) (node (lf 2214846491) (lf 15101321423) (lf 117656804900950) (lf 131949851967560)) (node (lf 1417261) (lf 69826438324327) (lf 819740897981153308) (lf 765686709349597192)) (node (lf 1107986675685277862) (lf 3187075) (lf 98964502806580) (lf 130854232637528)))) (node (node (node (lf 1204359) (lf 1414162721943142426) (lf 3178785) (lf 1035927976698921014)) (node (lf 1253523) (lf 16040730831) (lf 1116978478555529244) (lf 1080969471201968192)) (node (lf 2886000675) (lf 128658297348258) (lf 8486204919017992585240) (lf 1117015861346893920)) (node (lf 16040468655) (lf 1153054011731607728) (lf 1080949679992668188) (lf 828750302432985110))) (node (node (lf 1368199) (lf 106115557171377) (lf 3162431) (lf 8486511180285328752694)) (node (lf 7896026202252887867526) (lf 52232775721031) (lf 100064618643510) (lf 1116998268758032448)) (node (lf 12148121765) (lf 1108016365720617126) (lf 8486367048604578218008) (lf 5903588682303826657288)) (node (lf 16174686381) (lf 16712130791) (lf 9150666010240467468316) (lf 999900283084193824))) (node (node (lf 11611119757) (lf 117661570228358) (lf 3539301) (lf 1008911876090232890)) (node (lf 1269787) (lf 66526963769417) (lf 105562176995392) (lf 123153758814280)) (node (lf 101166882275492) (lf 1071986469458690218) (lf 1008889887871205400) (lf 7674566185375712411656)) (node (lf 1482805) (lf 2105533) (lf 98960878813236) (lf 101166478983210))) (node (node (lf 3288473609) (lf 15772278987) (lf 94567060045835) (lf 1035951066443415610)) (node (lf 778271) (lf 53332690018337) (lf 126452897726564) (lf 1035945568885309526)) (node (lf 26941055082509) (lf 131407411994831) (lf 819740902544556060) (lf 936849886690279432)) (node (lf 106115288719541) (lf 3178761) (lf 9150593965840568942644) (lf 999907975236354118)))) (node (node (node (lf 1335443) (lf 12685058221) (lf 3457325) (lf 8265006136212335362102)) (node (lf 1286297) (lf 14966972615) (lf 864790093561856052) (lf 963875880085143616)) (node (lf 15235063971) (lf 7449927719) (lf 819738698957897752) (lf 1080992560946430052)) (node (lf 1450033) (lf 811091) (lf 1008892085149630492) (lf 8191102048734865047574))) (node (node (lf 10268844169) (lf 141300197630113) (lf 3162439) (lf 1035927976699265078)) (node (lf 18143619768329) (lf 103367511432038939215151174) (lf 105562176487482) (lf 1035933475868033088)) (node (lf 12282290339) (lf 8121098343) (lf 963853888912949272) (lf 7453115184498247565320)) (node (lf 16174817457) (lf 16577781943) (lf 1116987273641410604) (lf 999887084515426336))) (node (node (lf 1187975) (lf 48933703852103) (lf 3252619) (lf 117653516124218)) (node (lf 1286173) (lf 1818826) (lf 126452897726536) (lf 136347495727176)) (node (lf 101166882259080) (lf 1941739) (lf 1035911485635477528) (lf 7305649318299359805448)) (node (lf 12685058227) (lf 1720444884563640414) (lf 8633941016587685855284) (lf 891809489148756016))) (node (node (lf 11879456909) (lf 1663117) (lf 864774700399067160) (lf 131948912345146)) (node (lf 53330676293661) (lf 123710025113761) (lf 9060728932) (lf 9150666042126304673878)) (node (lf 8707709976289488486540) (lf 1080995317645164718) (lf 1053928081825677340) (lf 891787498916200456)) (node (lf 136902151184567) (lf 3178765) (lf 1116991671688265780) (lf 136902151184567)))) (node (node (node (lf 2483134469) (lf 4362559543) (lf 3309873) (lf 1008906378532159542)) (node (lf 1237015) (lf 62128917192777) (lf 1053941277911760948) (lf 963875881829974080)) (node (lf 12013887651) (lf 131407143526567) (lf 819738703521300504) (lf 136347898544228)) (node (lf 11216124835161333678096) (lf 1859763) (lf 1008892086894460956) (lf 891795195497594902))) (node (node (lf 614411) (lf 1153027620096835744) (lf 3195211) (lf 8855473083357955145782)) (node (lf 1261056276323049494) (lf 135254830145686) (lf 9060728890) (lf 1008923970718318664)) (node (lf 127005875298467) (lf 7584129097) (lf 1116976278525247512) (lf 7305586267904576503816)) (node (lf 3691421747) (lf 206716307161176) (lf 9150593961442522431532) (lf 891813892429758502))) (node (node (lf 1695883) (lf 48933166964745) (lf 3449251) (lf 131948912115770)) (node (lf 12684861595) (lf 794653) (lf 1008923973335646294) (lf 126452293746760)) (node (lf 783720904639398026) (lf 1941677) (lf 7084360458003596869660) (lf 7305658325498614562824)) (node (lf 846777897163571364) (lf 17248952545) (lf 98962757976116) (lf 111063023157322))) (node (node (lf 11879587985) (lf 5302214727) (lf 1035911486239457304) (lf 126452293746746)) (node (lf 123708011454621) (lf 140752589668512) (lf 126452897923174) (lf 1080987063388242016)) (node (lf 3288719399) (lf 141303419363537) (lf 864776895194464284) (lf 999873890375893000)) (node (lf 12953526453) (lf 3244303) (lf 9150639001836842729524) (lf 12953526453))))) (node (node (node (node (lf 286731) (lf 16711622809) (lf 3408153) (lf 963870381587251254)) (node (lf 1269907) (lf 14027448523) (lf 85770967138332) (lf 1008911876090298432)) (node (lf 1008911880453062800) (lf 15772475619) (lf 136348502573176) (lf 9150639026026098540640)) (node (lf 909359) (lf 1153054011731837104) (lf 864776898818342940) (lf 828759097855049740))) (node (node (lf 581639) (lf 1581121) (lf 3522869) (lf 100064014434358)) (node (lf 118209782145171) (lf 16174948497) (lf 864791193073483830) (lf 1008911878103760960)) (node (lf 10773348923200854310916) (lf 1108016365720846502) (lf 864774696171208728) (lf 1117021358905032810)) (node (lf 16174686383) (lf 8121147479) (lf 9150620974244193681436) (lf 8191102054232423186464))) (node (node (lf 1155085) (lf 56630687899719) (lf 3539297) (lf 1116992771602710582)) (node (lf 12416458905) (lf 66526426882121) (lf 1080969472745799744) (lf 123152013983816)) (node (lf 12416589989) (lf 131407411962027) (lf 8486511163792654336024) (lf 6051252706886319079432)) (node (lf 12282388643) (lf 16712122552) (lf 819754093060210740) (lf 999890383050309670))) (node (node (lf 2214731789) (lf 5973286921) (lf 3359103) (lf 1117010363385823290)) (node (lf 2214846487) (lf 14967038159) (lf 123154362826848) (lf 136347898544200)) (node (lf 26941055131685) (lf 132507192090855) (lf 7084369465202851627036) (lf 7305703361494888349704)) (node (lf 9076626847213796245654) (lf 3318163) (lf 963869283015376948) (lf 909835982286176326)))) (node (node (node (lf 1335431) (lf 12953559221) (lf 3195173) (lf 1116992771199549494)) (node (lf 12147990675) (lf 13893198023) (lf 94567060275244) (lf 1116998268757803072)) (node (lf 11208532131) (lf 195719848542244) (lf 8855139800492854706200) (lf 1080990361923141732)) (node (lf 11745452199) (lf 1153054011597390000) (lf 1116978477548503068) (lf 720658409657204758))) (node (node (lf 1630343) (lf 106115557105825) (lf 3440961) (lf 8855446061760190873654)) (node (lf 963870386017198214) (lf 52232775720983) (lf 1080963975187660854) (lf 105561572802624)) (node (lf 98967590576290) (lf 7584145509) (lf 8855301930079440338968) (lf 6051162634893771505672)) (node (lf 106114751766673) (lf 16712130775) (lf 1116978477951549468) (lf 7674737335355692335136))) (node (node (lf 774704907479523466) (lf 126457663250566) (lf 3441003) (lf 105559827677242)) (node (lf 85231410240267290920763402) (lf 53332287234073) (lf 117656804573256) (lf 126450683117640)) (node (lf 96768164659336) (lf 1071986469458493610) (lf 1080947480969642008) (lf 720650713075810312)) (node (lf 169328347856932) (lf 1941693) (lf 1053941275965210676) (lf 891806190613872682))) (node (node (lf 3288604689) (lf 1925323) (lf 810731504870522904) (lf 1117015860944044090)) (node (lf 1318945) (lf 53332287299617) (lf 131950455947364) (lf 1080981565830103126)) (node (lf 1351106279510458404) (lf 1080995317913796814) (lf 864776894657544220) (lf 101164197281800)) (node (lf 12416639157) (lf 3211529) (lf 1035926877187637300) (lf 1071965570348023878)))) (node (node (node (lf 89070240874630) (lf 12685058205) (lf 3178801) (lf 864791190724673590)) (node (lf 1482905) (lf 16040714439) (lf 98965106786356) (lf 8486466149786613104704)) (node (lf 11476983971) (lf 6912794663) (lf 7084369463003828371480) (lf 1117021358502264932)) (node (lf 62126769446957) (lf 679987) (lf 8486511165991677591580) (lf 891813891356016662))) (node (node (lf 83572548509830) (lf 869298094524989600) (lf 3211591) (lf 1080963973644058678)) (node (lf 48930482233367) (lf 103367511432038939215052822) (lf 117656804573242) (lf 9150639008433912496192)) (node (lf 15503515811) (lf 7584145481) (lf 1008889885857742872) (lf 630578720528236552)) (node (lf 16174686353) (lf 16577650871) (lf 9150449846254446313516) (lf 828755800930730020))) (node (node (lf 1433745) (lf 5436416071) (lf 3375481) (lf 123151745351738)) (node (lf 18143888236557) (lf 1818778) (lf 136348502523976) (lf 8456536136)) (node (lf 1400875) (lf 15906726061) (lf 9150666008041444212760) (lf 7453223270889304653832)) (node (lf 12685090997) (lf 17249018097) (lf 9150449850652492824628) (lf 936857586492899398))) (node (node (lf 10805715081) (lf 1941713) (lf 83571943997464) (lf 136347495727162)) (node (lf 53330676293657) (lf 141302345375905) (lf 1080990363466727526) (lf 1080981566769725526)) (node (lf 8707709974640019669132) (lf 1076488969238724782) (lf 1080949679992553500) (lf 8191246156226359771144)) (node (lf 12416639129) (lf 3195149) (lf 98964503035956) (lf 12416639129)))) (node (node (node (lf 1105927) (lf 8523358267) (lf 3375413) (lf 100062269603894)) (node (lf 47832447000599) (lf 15101206735) (lf 1053941278180196404) (lf 1008911876358930496)) (node (lf 15235113123) (lf 127008828350631) (lf 864774695634288664) (lf 9150666050922397696102)) (node (lf 11879702701) (lf 16510632114) (lf 1035913683048103964) (lf 8191246163922941165590))) (node (node (lf 1155211) (lf 1153027619828400288) (lf 3359063) (lf 9150620988537844842550)) (node (lf 1261056276323049480) (lf 135254360244374) (lf 105562176553024) (lf 117654455763016)) (node (lf 127005875364007) (lf 8121000009) (lf 83571340017688) (lf 675614716802023432)) (node (lf 3959857203) (lf 141303956299961) (lf 1116987273641754668) (lf 101166210547750))) (node (node (lf 1433735) (lf 4899528713) (lf 3506553) (lf 136347495497786)) (node (lf 10805813389) (lf 1826911) (lf 1035945571099918422) (lf 1080992560946430024)) (node (lf 1053937981860438154) (lf 1957999) (lf 8633886960198017777692) (lf 747672310840082440)) (node (lf 1499191) (lf 17248952513) (lf 1053941275965325364) (lf 114361558040656))) (node (node (lf 14027071633) (lf 6375989323) (lf 1080947482513244184) (lf 1117021358502264890)) (node (lf 123708011454617) (lf 1153045214564843680) (lf 1117021359777448042) (lf 1117015860944076896)) (node (lf 401455) (lf 132507191877809) (lf 864776897073512476) (lf 1071931485487562760)) (node (lf 16711622837) (lf 3293455) (lf 1053941277307781172) (lf 16711622837))))))
set_option maxRecDepth 524288 in
private def p13187 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21cc26e820510ea07d4260887908f207ec3f8487980aa00a405980f702121d420fac1f50fe31fc4255487590e6080c43a4837865620dc1964875805600bc15d84e509ba21cc260887910f611e40fd887490f7015401580b301ee04243c84879805600bc15d84c110e6137402a8207021211e407b80b90f690816015802f0576139401680290f8e1d843ca80b908f208140fd8877898221d611084aa90e721c4015802f057600b43f187db0f361f0415883c7075a0c5c26f487180c200bc01582e9075e0afa437c76f016e1cea3d6c0b50f5921b602a81090426040a435c06100aa0d6415447f1805600a40f087408f931fc43e283130f911fc618b83150fe121a6016802b004d219e0ca814e90cb134423b80f7097d1e5e017802b00521e5c3b580b50f510396016802b0382079a003c17d000d001600280e4871b042c0c280e480e301c401b438987120f2c1c6484184d6210206ec0dd010d218e1ee82a3060121861db839e82370ec408d485f876e0af242ec2f5103e0b5a226c3cb04da09ea1cac3ad0729109e213844c8f0b05b43c242d985be011402082d890af0d6442b485b88861092071c213007e0104071485988b2108406f4857808a00fc151827a81c703f40714855840207f404d4853855209ea428c04500820b6a1e2c03f0082038a1cac3db07890e461c8839505690ffe08e811f073d00ee01d817b07fd014601e827f00a101be034806f0e591b6619f833b0db1213e19a833906621b4a425c02b10952136182830e909700bc15d47a18f420c543c9478382f605f43c1442f884610ba424c2031021109e21381ce908f0f7c0da8386908b0f741e8483b841e0f4221dc26f05b5021e04380d2847703f411d443984de0b521fec3b7014a0af2120c3df036a09020d8c3df07a1068e0d181b087e706fc1064025835608e2003c025087610e441d83fd000e0392124c24907e600ca421c3070695210617382d4907f022c0694837860e0dca418c2e305a9207e04380d901a50c8602680e286370c2c00b430d86360c841cf4235861a0e7a117c235045e0f4240bc1c103b90e0e1aa835087030e0c1c083d086070c0c18747f586b20f423f9c37506e60c1c1a840b1810a02c2349c30706551596144824c811f023c233c12b002d118e1a8830b025d118608a812e88a70d5c0ba41e980fe040a0f1c3d70791009e0f1839b03d10016013800488a3039c2334433902e0af220cc27f083103a634987f2807300e40744033804200ca018c0210061012e01c804a8493009c124424b804e092a134c03d04d1012601c804880a311840284431886610c2213c433084d112e22984508887114c225440f88c6103a21ec3af07890506016814082c7010c0b1415d808605720afc04302bd045e021811682c3010c0b040af805602ba058c02b016100de0148036815b00ac05640ab805602aa069c04101a509460178250849b00bc1264437875a20b221ac02d0fe9106e04280a9805602a220ac4530829104e1f0881e88170f64129c3af078108fe1f082110ff508de0178252826708fc1e6823681cb00940994067803a019c0724083804a020a202c08105160192201c565044215ba200c1a500c90fee0d3806487e710d41f643f183ee07921e9c03f008a09ea112c43708c610f2105c07d00c906c60d8806482630a8c1c7400183c20002074c019009501461fd80508013008400440cf87e2106a004c01b0061000601080010886104c098800900061002000c02107e6101400040a187a60892041c08301d200ec10581e1019e0284201840a88d304440ba4465831a0e1222dc45b04550fe61f883f88143020c050442b88ca10aa22ec0ff0601116e217845d08b50ffe1ff805088ab06fc0e844299062073a06fc1bf039d01ce03980de88230a3403243f188aa0fc21fbc46908510f9e23183f687cb20dc0cd410d804a0432072c0e501ae014402483fb08c20fd2027c03f009d0016208841307ca0f9c1f6843b00090ff61fe8050800b0014019443988aa10e2086c10d0265106612182b3049500060188001014106660cc83f708c61062201c455080510761f3841c800b001412440df807e037c02744678046006c03580b50062014423383ec907b1184208443588c210d2206c05108ce1032200c0a10062100423083ec90770f9c20942ff81fa0bfa41cc199106f014420b846788c20fea08dc1f90785046608c811b073d0fae1f58466906b06fc419c3bd03a220c622c842188ca10821f5c3eb08ae0ef2417c3b107b607d41e2482d87ae0f02415c3a3077920a608a8016904f06f40e84409854e0e2a1f4c3e9081120961e7823c887f11a421f442388ba108a0d4c1b903520192411c3d907811dce3b9877b04ae1dd2410c3d907911dce130825b0ee510b6230842c903f08441e8481d80b2040a127c02f049e0ecc126481b805201dc0628036903301740308016822b044c08a839e902f0ecc15d828f805e0a3c1274815805e0a3c126481383b2026a408c3db0791203e1d683c6901b01dc061810290170154083480985ee0f42403c2f307a120161448803805e093a400c02900f600da3ffc21907a11ff610983d0822f045c0ae444988ca11223fdc35d07a11fe623484668fef0ea41de47f5822e063c0a046938d260b0c16386868d271a1416686928fe71a6c35282c10d1d) (q (ReplayFast.packedGroup 6 0xf22002c39d0655000e0368003000901ae19e833706821c42033c77304be092a02fc32f067a0cec36d404b8daa213c3674049873e00f6184801680730f7c1c540318432007e1ee801c8037043c0a0401986de018c1b8400f80aa031c06c810280130fac1ea4007876e07aa000c0b7000e097c003802f005a000413387c28003001c017802b0002099c3ce40018012001c017800104ce1f52000c00f0012001c00d801905be00bc00080b9016a1ec402f8277101100060be800700da003c07580008033097c133806100aa0aa41bc802f005a00ac00f800d0faa1e743e1806d01d605f413882790fce1e2c01e827f00a200641f283f507da01240b6803101aa1eec059881280370e5c003c02f005200e4004800f05be212c00d8007040a031c12d802f005600a40354007805e00b40158029003e1da43ba873f0ebe0a04075831704e209e43bc8737083201a4003401b801e00bc014801b0eea00ac39f82b3005a1d7c16f805f10960c5c26f827706520f441be83d90095006e00782df00be212c13b825b005e00ac014873d07a20abc1ec83dd0035017e1e6806f05f900260078009016e00bc02f8393079a0b7c0308055028e01bc17e82a906fe097c017802d005609c413387bb0f621e743e187ef0fce0a140c2831080bf0f3416f884b00c20154017802b0052017c03782fd05520dfc033877500d71cf43a582af05da1372033c02d005e0ca416f884b005600a412d873f0ebe066c15984de80bf00bc01480388013003c16f884b00c20154017802b0052002402f83970ed61cec3b78381055209dc40480cb044a1d2202fc02f00ce017c12e82590fbd017e3ec82630fad002605b800f010608cc030805f00aa0e04154814703760f6417b81650012097c025c00f05be212c015802904b61cfc159801a80130b7c425802f005600a400487750e7a0abc00dc4e10682138a004c02f005609e413387bb0f621e743c5806b016a006c00483f90095020e16f83d101060bf443580b781ae097c05b40d7805e00a43b9408387a2017c02a80c70462042417c838106ba06ea007c00f04be003c017824b07ce003c06b8083005e00b401582f501ba1f643ce87c30f6201ac05a80e704ee0f4407c87d502fa000207cc02f045a051c3dd801b005e00b43e1805f00aa00c41f683ef107a103c07c81bb06fe1fbc18a838c81f3042c0b28171024e1f3c199818102190376133800e81af020c01787ed0fb6098c3f582fd00de114205bc02f0495020e12f802f04ce1fb4179824a801f00bc014800f0ee501be063800d03ae038404d4067805e00a43b5876f04aa1db2007c02f0052003c01cc76b04b61dba00ec35b07a1003e1f3847d05ea003c13c8277100e075c00e8067025e05cc06e803880cf00340078269013500e6014802d005602cc06b825b0e7e1d7c3a787370e8a020c3b2401d80720f9c23e827104f209dc00e880703ae0a8c17a805f00aa003405b80dd00de06ec0b88219013600b4014801f0166035c12d875f0e9e1de439b875900ce1d1206bc02f005a00ac014873d0eba1d2c39987430ec6020e06b808280cf060c033406f805e00a403740b7805a00a44334067807a09f4033401d85ea02dc00e81d9001a201c1098201013502de0178029100e08b4037c76704b61da200ec227032a00741088178803b1244014806f00be00bc015801f001e057423684e702f600743aa87390eb21d1c3ab80e7016e09f4206401d803a066402540b7816e039c07c417b805a00a40be817b0eb5139e014806f005e00b4015801f0e661cb439a872b0f06039c13e88388923017c014800f02ca0574248872f02ce1cc2248c16902da1d4a23ec02f00521df412d877688a309dc1e84449906a11ca1f3c03903ea13a419f84e6865b116421088268497099413387e8844b02dc15884788073092c1758039005e00a4112877484970bac0fa824a844b07d4125822484d308640974225807209a40fa802d00521dec3be875f062e09c43bc822506590c661cc82be862300f4228424b859a0b3c240809503630b7424640398072099c12f8061005e1fb417483b308f500e61cb826900c20154017825f04ce00e43f487b1055221ac0d8403980d6099c0fa802f00561e743f480b504f21e2c00c803107de0f9c024803901ea092c240833908f9092e0b2802f001e025c09787bb06320ce410084c28363031c43681b10211090e21081d2844b090c13e806106220ba4155822504950cb627c833f09d90ca6196839906510e5e017839384ce097c3ec4269805e00a412b82690ed6098c3ec42b5872e0e4c15a426984ca09a2220c3a307a90bbe137834a84d3095c0fa802f005209a416682cf05de1204063874a84d3095c014802f0ee90896112826886331244250812309e109262248440801707e443440038016000c124419b805e00a43bf83190ee9033e067819a83eb21c40fa447b80c200bc01582bf05d10816102847b09ba0b3c267447b858a0b24268420588f611dc160847883eb21cc101802d0f221f1c01587a303ea07ec4398055040a04243da80b503f21d023c8c1f510e61f143f8820703f600ac017879f04ba015408488650f211fc610188728f8b07d415881fb017221cc10281f9005e00b43e2874183c211c2102c20710e507ee017802b00521df43a082b10eed07d6015802f0576) (ReplayFast.packedGroup 6 0x4260df82ec801f1784268400389a20ee4001800f03ea0ec41d78109012a1b6c162887709c904261dc880b001e00ac014800d0136081c065400f87721344084800f05ba1222007c4d10006003c16186df09a2000c00782cd076e14da084c4d10006003c16883b90362042404a84748363134416882c3012a11e2084c4d10006003c16883b70212088404a847082130254241400f89a206c41dc800f0006141c02a84e3076e0884258405589a20b1404a848080070ee400182830576018415582e903ea1344007805505ba123404a848102120f5215dc3b90006003c14181f509c60edc25882210a0d0a0e1dc8003001e134416f828305760ec41d786b30442139215dc84b09c50a0e00184d105561b3c26882e10772000c007802f005a0eb427e82bb040e0a0c3ec42bb8762134417084b30556015401581090db603dc04f878e801f134426481f5075e0aea001c3b900060b7c00783651096130215dc4c105c21332007c00105760d9425483b7001e183a1b2c4d10006000436842bb85760e8436c42bb8006128c16f84d1005e00ac17082bb0931000e0018365005a00ac0fb802686cb0d941f984a30442124a1f9c4d107420b7400180950db212121b2c3b90742125436c84a686c712cc10f84a4862f088410e84bc801f087c25b400389a20ee41d0806100aa00bc0168029021212e42398001001e0c5c1db84c105d2000a18bc00f09a212e41dc847300aa04241dd802d04121e5c43b83b30f5603dc2618283862e1efa007c3b908e6015408483bb00c200ac01482ab05d2003c104879b0f5a1dc2007c2ab00c212e417483b508e60ee402a810909a20e841cc802f0506125400780f709361eca141c4d1077a1164215800906be000403082ab05d200bc01680290006130c1b1836505ae131c2628359019a12d41a6815707e5000e004818701ee1e9c3d9875102da0a0c18b800288e712e41dc8475043e11ca25cc3a1077a116421084b90945183e1db84e48973115425e43b989a212e430783b905860b3426743b987721c4600084da8db306f441943b989721c4436c800906be00b425c83bb0c1e0ee401783288e2300b401581808df7003437cc09501a51b7e00084ce8db3134430785e180021b62007c4d10932128c170802d00560184174879500521d8423780b50bc21e9c00782d6893700bc016831709360ca41af80088db7120c17084788973212425c46d9899e1b4617084da89731b440f884b10a0e088c25c46d18c1e138c2688061005e00ac17486cf0fb61e6c15887e28d9f141c17084e28d6712ac17084b28c1f183c1d7817a8c1f0ecc00084d50c0f000419884d28bdb0f7c3fa45e1805e00b43de82b30f81134600084d089bf00bc016802b076a15041ce81ea81cb0ed4072441187fe058a17fc35309bd09061078240835f0f8417f410f821e11520d0c1af0342019203fc07f082116ae10c87fa841706341054319814e0c622c6c0a7057e135c15e4561879a0e3a2a2c0a703cd028e05181e6850b0ed409d828486470c8c1cf4515843e14522a0c3b5065514de26d8535844212a225fc4bf0d751136150844c8a570b8c16b4525848e1be226fc367069902de05b84de89d31f2c3c287b689cf011400b44e1879a0e1a145c28b05d1137e194840d10290dc620683708153022c05444dd8156079a23dc47b10950a4614882da89af0a5440144bf8d060874323447d876a125c1cf4423884611f2196c21f0c090bce33782e10ccd071619682f28387070c0e28016892f071c0e4801689230ddc1c4448f843e1aca004c3a3001111f632982230c3511b606882da88cb024400b445b814a009a217c21f0442181a214c7d304521eaa213c21d0a49108e110821f0c1d106602c8108882707240f2440f86ae104a206c3b3064d0fee05482be87f30e8c1d386f687eb000424743ef8c020cf42f143ed86661c7a120c1fd0481077623381dc854b170c0918600853f0a9414f806487d7048c1f24049876601221c6c30907190f9e0f8825587be09521f2c42710990f5607b87b482df06540b7439584060e521e4c207078d0d0e1828342872f0164174439383f20f1a1c6c137065508ae07b822a800f0294003429185220ba21c5c03f008a014c02e885286ff000423b4371849a0ca21b7c5fb0682177a196c2d105860b3429a431180a604241e242f385e60b2c16986bc85e714dc163854085db0e8c419428586560c9c14b824c84ff09fc19d83410da109fe38a833f0dbd09f616e85aa84d30ed4184839e84cf1a9416e858484c70ecc1cf425d867e1b320e9c1d31099092e2f682dd0ac10816125820484b30b841ea41658546059212ac1b50471074e42d81d2849711941c74243824607660ec87f684630f5c08d422d85460e12112c1b707f50816149837683b306f421441d781ea03c42a2410b8422042a08bc1170779066e19d833f0bc1066619d833f0b19035e06b857e831f061436382d30a89061616682d10a71060e19d833d0dc106060f8802682fb207c17e417b8002135a0b9c001097d05c6372872106661c6a0b6c45b077905961ee82f8828f01fc15441278846074a08bc24308b1043e217822a821b087c33b410b835605e207cc32d0fed03ae19c86fa81cf000424b40dd835604ca06bc0f30a55031e19886d8816f063c08b408385320644032406f840e))) (q (ReplayFast.packedGroup 6 0x40b9822109be12a2005c00109b6133400583d707820ec4000853502e5002e266817303f213d40058221095907e626684af03f208ba257c173065e141411084ae899b181c0bd4335866a13b2264c32f09f10d8e10c804d06ba05e218bc09700050ac60308798845f08bc18b8172845f05cc434836283c300bc016822f03c20ac43df42b385661e92255c2cb10550ea61d383a90955131e365833d0e110a0e1a5835103220a0a13fc681067a197a0c1c27f0e2e060c392416782ce1e02244c6810d72087c39444878cea1aac10f871a851f20d42f940838086020a0d1c28f034615ea155c081055109ee15581c50d960b1429e407587ba0a8c1c7827b00ea108a240c1c50a861b0c16786ea87370e6c1ce83268847013c13d4211843208442c28579043e16ba1fec3c709ae0ff2201c32d0cc10a3e20181a3899a161c111856681130f340be82110432132404483b3076e068c147842309020b7410f8573067215c2240c423051e084410c8089076e13f411182dd0acd108e147821101120edc1d2c48109110a3e1088219099202241db81a307660a3c38283390d990a3e1088219051e086404483b705ba141a147c2dd0b0d068e21184e28113068c27282d70992084410c821509c60a3c04d808501120afc28684870b3a158c2bd8513037e0b4441984cd074a131c2d4448785ba19c410e84d7098e18ca147c211042a08640d1828f090e14362c382dd0d4d121e10c84870a0f13342bd448785ba19c4173c21d0c65068e26482110432068c1738266851f0f3414742e78432132410f83ee83470b9c0d182110432121c27ec2dd0add121e17381a30422086424382cd05ba15f2243c2e70346084410c821502120b742ae42e783460e8c10882150c9a174c41a8211042a068c10c83cd0c9a0b9c343828f05a614a2173c2230c29068e27282d705ce0b7c16d821910a213f416e821f090e09bc2ba8571059a00241af8361034615da27ec21f0cae0cfc33544e58432021a271c5af05ba1c321f7c66f05ba15e20cdc19b07dd133610f821d0ad9068e1e683cf034513261e682528347068c1c344c7863e07aa250c35f032a0e1a147c4a1078e0f54134828e894321440be80030119126e2a4852f01ea143a1d5c49b094105f629582e302f906660cc85a0811b023400b40a181da028212cc3ab04b1116e1ef845a87430d4c1d04269838e09a2262c8150aca09ea249c49302a5061e06488008143061c050449d812200f21b7c49d06de17ea261c1f9101d129e1ad87fe893b177c19e85f086df17fc25383df06de17ac16e87f50426157a1b7c36f0bfa12741d885c90bfe212411085d4893b0dbc41185fc86df12741b744c183e202e20c0c13b030112fe1038820893b12740b2449f8326054a24ec35907ba127424f82a304160c0225ec3b3057d12e61088254896f0d441a5819106e9082e105838e896b0b8c2958831107e10ca1fdc2bf010a0fea259c3af079112c642c882a847b08f419344a78baa087c2e744a583520f7c02f4169867a0cec373410184de0f5203ec07d0201011e023816909d10d0e1b083428187030c01344a3843a088c348448383ee0fb222dc2110039033e06781050f550fb609d845a84eb10bc309406b86a209d40bb404b809601ac1f6833f06721c3a1f6c06b07da1c62177c35505dd0fb603583ec80df0f5c037447b86b22112213c13b06510e660d6835b026104b610a812d07710dde1e583cf047108ee40e82e881730f84109823a816b02d405c432584de0e0a11ec39d07320792001c00308f5031e24184270442088c28f405f842608f2025c04b018e017c371432384da0c8a18fc31f064a0e7a191c35510850c7618e832286930d241bb41b7836e0e3c03d8154821b04343564393872619f410e8640894318ec357821d0cf1126e24d86170446193a24dc2210933087c30544958726088410f860c884f120c21385328927006c0aa44838906147205cc7ab0e9202e43c6448d884612fa245c7f70c75122630a82230c99121600981768907145428b4481843e0884304432d84420cb223ac6690c56087434e44738276054a009c01308e5114e01f804308a511ce0d6812e88e30f34188446f825e0552002c39b00090096108802488a304ec195839d03c90b96147880504f5034e06982da834f09ac17282d480ef01dc01b4139834e04e40a9420b84160e12224c36b00fd10ae1da81ea87e707f412a43d5810e0b6a105c29904150f1e1db80a5057d0bfe18382fe877307bc40b43a186ce210a1c9c6b50ca2088c30c4365851208da176c1f10276053205dc3730d260dd205ac86f017602d43cc42bb88a20c02141c3ff02b908be0f087bc83f70ec41c941f58b2e143407b858083db0f64180408b811602aa067c0cf0d4e14cc0798586819f033c2ce80f10a99033e07b80f50a25030606080ae806701b4067803283630ebc1e3415f841e07b440b4101845e040208fc15f02ba047c1a5406183c21efa02ac3a71069003e38884d100c20ba400682d7001e07d40d881fb00aa128416182830df6026a141c02b0f46025406c82ed08dd01560fd81f505ae134401582830576123402a809501b21e8c24082ed816a1ed215dc2dd09a10a0e0fd83ab05860b5c00686f900561e8c006809b01b21ed405a8448836307d4268849909c60b7424584b70362) (q (ReplayFast.packedGroup 6 0x27612c82e106be109c1cd82450856027415b40858d220cfc35740618066002201ac015038e1372019c1f702760ed442883f108a20e6c14b836b00ca089401a8472801704ec1da800a80130c9c004803301fe12d2019c10900120edc065833f0776214409d81f1010a05a4030819b00660b1c258812100f100ce0f883ec80130c9c004813b076a032c1dd8851021207c4042819a801707041f8400981960cec19f86c101960cec1fc833f0776002429d837f00c1002601981f1001204b406a813b076a028c00582928067032c019833b067e1b02019c12d01960cec1fc833f077606640b4868d0a7612ac165845f01e20fa408b816d017e0494091817f0065066609d83b510a207dc051803d050904b608480cb0676002426081988213032c19d833f077605a4346821f00c1002619380cb06760cfc1dd86c902d21b0400482dd0331002609d83b510a200241af820081970eec025810901960edc42886d30906153c169871b074604b416186aa825b04ec0f88085051e19d2084c0cb021204b406a84b4825b0c9c1a0858b01ff214414f822e81970c9c11e80cb0dde03fc2a782cb076a0e9c09d81f10cea20d409685f2827f024c00b40ff847a04240f980ff027e0ed40f3813b01460a4e069881506520a4c05d423d890e032e06583268017069400540cb8682032c35f413f827e08f409940cb874e032c1da8341077604ec0f8831b00c20b4441a812d0bb90dfe16588348637032c0f381ab0211032e0f382cd0682079c1dd80ca859b04ec1da81f7014609a40ee80d283cb07040f781e4847b0ed40c6823c8147072405141e782121304243810909820c6a0c2c21f0cb1057e10f86628213057c084809903cd04f609e8540811f085c428808f077104260c28109059a1b4a084c1850be61c6c08486748587087c33a418583ce02641618341077606140308169021217721a1c3b500120d7c11e43278776012a18dc341077601840b4821f0d110b0e04a81e783ce16841a0858a83cf0b740af412d83820792042c1c1025a02140f3415f8d8e0d0437e400985c20b0c004412d825a057a18bc02d0685090e016839f0dcd065e1ac8846817b0d9c423402d877a065c05e802d04460c5a016c02d077a0cb40cb80bd0486088c18d420b8416218a18dc3df035605f4193852085f30f7c16fc1b502630d6409842438446196418b845b06fe090a05ec197005a0cb41de8591080202f41ef82df02fa1b1216fc2cb05ea14fa05ec3df02fa1b140d5853f05be027c20383f501790b7e210882705be179217ac0ff10c50b7e10783f2801703fc0054197877a0c6c016832d0c4e0f7c0cb846b036a0be416f844106be0e2442382f510490be617c885d05f9065e210860507be065c1ac883a88030b7436643f581de218a1dec32d005a0ea610985ec873f1894110868e8687197c31282230dcd06ae1f080ff010e0c0413882da805b00b4030822302d105660ac834281fb06ac02fc3e101fa017a016c02d0c3d05a636b81690dc90cb61968611065a128c324432d88060874196862682c30ffc0b041b9837210221bfc20f08f50cd610d87f4864f0b2c32a419788aa171a0c2c1850d8d032e16886590daa1b4c344858b0d7e14e41d380f1064e05b40cb85b9043a032a193c6d50d7e01542ee431b8ad20b7430e43178ae20b7432b42f180ae064c01b814e85a31b5429c82cb0d7d0b1e19d853b05a21b22121c6050b66090c2e6414d87fe00be10c802e80f305440a68079006d0186030865e8577063424f4201853e0c9a0d9c1b30401020e16e858e8003000404142b1800220a2046c00101190a7e000849c8417000410542258002089201ec00100790126000804884f70004252422f800211f2100c001080107860008448834300040d0407f800201fa0eec00109cd07660008464838700040e141a980020a7a0bdc001092d04b60008466811f000404740e780021012072c001035101960008064802f000400b40cb825a187a030c65906761972017c35d009a05da016c62306761892015c39f0053000418d400f80020772006c27b0901002e100813280070d5c1e8400180160004101800b10220006005800d000203f41f08213057500060bd800b000606ac00784d1005207f40f8800106fe0fd407384a905a2090c269402982f6000c00581b5001e00a423f834108ed00a600084d102f60b44015802d004e12a4016802b05610036006800b000606d4017802b057e0ecc025400d801a003c04d800b03fa000c01480e50196000c00581b50a021324278402982f6003c16383a900020ef422f83e90952003c00581fd005211e401581e10f3100a600581fd005600a405a802d01de018405e40cb801606d40ec80cb066a0766198833b09ed003e04b800e8197002c0da84ee801f003c25680ca801f0c5c00740038006002c01680290402054a001c2f1045e002c0168029001a053c0a9812103e200040bd80e70952076416380031096026c13b8213100d12b6100800a85e3002c016802903fa054a117c22f00160f840168029060203f41788152858f12b416982c708f112b623b82cb099d0bc6005800d10a908be00584d1045e00040bd820103e207f41bf84a901ce0b4407c422f805a00a40a941f985c21f8a065c00b005600a407f80ca82e703dc178400b8002136c005800109aa) (ReplayFast.packedGroup 6 0x8e00785ca801b00340458026801b00240118231004204ec09a800d04a21f640ec800d020a1eac084819701e2024c07a4023827607ec025402180420f840f880230266069418080e705f9008e0f88181103600844178023036a012a011c3e103e200940118027029602ac00a812e804707c409a846e804320bc010821303e2078412a804a804320bc01081f1001a01c43c481e100960de40da87d3026601a4406803b00461e62010c82f001a07c43b7802103c2012c1bc81b50fa601b401dc7d3044e077c099817f0206207411d819d046e1f8c20b841d0fb203b42168051050202843ee803b0fca0d243e641e183e206020edc3b7039215120eac3a903b209a4025408b8116075a0dbc26f0505000621c82ef064a0e5c000407980f21c8a07bc355087209bc07b40bf84da02fa0bac043007e05d20c0c13b076a060420980aa822304bc08884628327034421d40f781ee0d2a0b4c841036500b619f802c80730a8c42b835902d200e4211826b01c902f61a980bc831b06d4176416987be05a20a0c18d05e104ae007846081eb089c07a4107820e026a035c15b00d5043608a823481ff03fc1c740978ab60b742de400f8132003a049c2470a7901e629286e6801f04ac0498097001e07bc03c40d3821a1c72043c0870b5901e606981dd026a01e2098c26f01a503de14c84b681e303dc078859a80b70e9402d41098a6207a42c2408785ba1c22007c099024a003c0ff810103e5013e09b814e801f025c04381e3001e076c04383cd079e013c0db8036809f0494007824303b604c40438215042e0f341e781b7009e0b9403380cf84e20f5200cc30b0031021e04381db001d021e0438821024a07cc0c98087001e08541e78125012e075403c8141021210d406741938326021c0f0812503e507561e68097103607d20c9c00f03aa076c04b830705de0c7403c40eb81d6051a043c193001e049410b809703ca00dc1cb808705ad07960f280c6832704c400783cd087a012a098c00f079a064c0928045848604c4246401980520064021804483eb200418041e187b2064a02dc67105ce1a9a00cc01900520d1c1a2805b03c1042615d83750212124a0c1c47504ea088c217864a82ab21340c1414182aa05040a8415d86aa0e0c0ae834a83d303cc07886a4832307a40c841f3801612320f4c341067e153a0f3c51105ba152a05bc2ff060e0e841b380b683cb041405780b483c3011440c837483af0a4416b41c58dfe0b742d141c386aa0e2c01441bb88360af20dcc353071d068e1838262833319d438d82230c6d06462ab833d0aa1003600681c5033105760c8815c808b0d341a780450051040e02b8102833f0a24155419b852a09320ccc199059e0b042a141998a960b2437541978a861bac0798592827f09f4383412b90a204ac09f4193875a07fc1e140a3906214ac17184b504e2028a0c5c03d045d06261b1802f031210420bbc043007e05da0bdc35b008600fc242817482db03c40b24141831605020b2c58301ee166206bc16503ae035c34f416986b206e2023c195008d05962bf850b01ee16520b1c17902ee067c0b1415385ba068a092c20f03fa003e4288093001d032e1b082588147036417d400f8386003a03ac3e108b9015624a8392803706d40aa81530036064c065400b82be049419c834100160cfc387400b80160ce419f8125001218d41d4807480170154051812506720cfc2cf82dd00150156092833f0672167c16e8055001501d619c833f024a19cc10e8074824b04940afc009005b0eec016412d8d5618dc10e8674824b04b41a0833f024a1c6a096c12d001204c619f83aa825b06d41ef885106b20e1c1c7836b01fd04961a0833f001218dc1118674823f0784099410980b206ea083c3b70b1903d60fa80f101ea151a07fc2a705420192075c059020d028e1ee839880eb1aa419c868880ab0f7402a83590546081403a400b867e03aa004c00b0672028c36b800900160ce405181848013002c19c80a300121a22005c0a3001619cc051800b0e26002c004821f0d51030e10f86648147002c198833f00121a2c36e821f0cb5002600483df05be030c00481f1036a095409980a3042607a2061c0ff001206d40f98133021204e40c980c2822f0d641c7410990a2028c03f813281ff065c00440cf86160d32065c3df06ee0e1a05fc11f069d028e1ef808f047102761a983670709023e1e78560810b0f3c270407d811205da030c309011900ce42883dd06b20a8c10581648017002c09d83b500c20e6c1948033057207aa030c00b10a205ec1318049061a0c6202ac3dd06b208b201ac3dd026100ce09d840d076a214415e80a70079002e004803300160f74051819906b204c403e8862806704ec1da81f1036a12e41768473006600d403b8241025d002e09d83b500aa002c0e2806103ca071405f809d01950186042808f00c1002e02a813b03ee002c04280bf0686032e2ed833f0bd102fe2ec833f0bcd02162f2833f0bed01860f780ce80ab04ec0308055038a021405f809d0d2a0cfc34240bf8d3e0cfc343405580c202fc02a80cb0dd20cfc35e40cb82be0cfc16e80a30b1101560e2813b013a015419f821f0cad01560e280550cd502764158457087e1fe41d1809c817f02fc12e8700817f028c05f833f05ba164205fc2dd0b49028e428829f0509)))) (q (q (ReplayFast.packedGroup 6 0x16d203fc0090d0101f600484ba80e70024301403d8012191201cc0090b5d00b60048726805700242b5400d801219fc0158009001a116c392872709fe00940ec8223066e190c13480aa8057002409f823f001b00242e0867f001e0dbc000812301be1094221815500120004006802b07c2009419980ab09fe00e40d3836b01ca00f2015c009027d0036004800d0e4a084c1f3802c801b002400785c1000213fc016832f01560ed40f880b90256058404a800d02d200aa00ec3330049000633b871d00020074039807f044618e2039c07d039a01cc33b801d0d5a00041f0871d09e605f411180210c7101ce000801d03561ab2000c0010389007611380d28003034c0078001003a0254039401d844e01fc38e8639044619da000c12501fa007433b85f5037e1c7437f871909e6074420f800300021fe437880cb0e2d007606a83df003901ce33b85bf09e60ea40418001004207c41db8841025605840d9802b805601cc09940838c72088c38e407f89821ab200ec211003901f600785f4805b190c33f82230e4d002e01686990016192c34e82310446184a016c0630d29002e34d8009801200b40054041893218ea005c3ab005a0104005807d031e01fc22c842108aa03e4305407f9056122a03ec02d004a0d0417c819880830254020400b805a0494012800b068217ca005c125005a009400580bd067217ba035c3370049018e19e8024809708843544025809607ec0124051801e0082025c02500960e54196404b804a212402586dd0c420884345404b80960cb4012823101420cbc087404b909200960878025005a0024012c0930dce04942f1865f0096028401285bb021e0c5c091832f024e02ac22783b502b21b841838355036d009602886cb07c2009418b40518106197c09285e300a216ec02580a109b2043c18b86e702460cbc06f80ab084a112c0ac82690dc2064c00b4051824a1364001809500420c5a025c0f30dce012c32f83a9025d012e2c781cd0096014416e86cb07ba0cd2028c58f062e073426c83df05ba1b2c0be82f50041012e22d8092809319dc09185d0805713a401581670f0d011e15682b28087017417440418202002a01fc041007e1a5a020c8490dda014405540138406004a01fc0c30de500f61ac80fe805f06f41f5402b89d2011c0b587b8800f003c003402981ea14c406383a903ce03d4298802905f2155a014c379018d00061378193038603dc000804901da04741924007800e008200cc063017d00560da83df022d004e00981b507be21441bb8847023e0e3a009c013003604e40da825502662144047807f0109004e0da83df016600dc02b805900f601b2008c4b50007000c00c8099002a0244025800701120ecc0d180130395000e00c800703e60224001809110a2005c42080fb009a06840084019812a0ebc04888490132022408383d908e200ac158814c8007010404880db00060ebc083801705620f2c03e4003813202440208007000600641d9803d04c6072c0898188803300540254003802a036c048804101120d5c0018029005e0f8c00c82330022010a017c091008200a4017815b008500be04a800701520244020802906ae0d44171843280330224001801507c6036406e401586b6116c00387ff07ae0112009c115061601aa008c46902f1001e003802f002600641db810c800f004c00380110029001e04487fb06ba004c003804907a605d41c0838b05ee0f14077400780260ff41e3831f000d00be01780a506ba00fa017c35d005e00fe044817700260edc15f885f09ae0056430818b053e0052017c08902ee0edc053801707fe00bc007803e80fb0ffc03e403f802a026a009c1c70392004c01f80168027028c0e3801903820724044835d002e058c1c5801302e9006600c839d038e0724021c35703ba0d4402180168057005c188809a80330edc430816500560d5c0d6801880570224229802a82cb024400a410781121fea00ac015014e07241db800f020e04ec0f540c78322031a00ac015002202320afc7d104521ea2033c25100cd052e10c80028237003c10440c7821e052c063811b0a4d052e028853c818f014429e82270296028411880c68297052c29e833b021d052e0af811b87b6052c08d85188297052c29f415f8a7e149c10f85208297088c290410387b2040a09ec309027903c60788600826b0db4191406b86ae01aa00cc307003104be10f868e821f043c36a812f0012187a087c12f0c3e043c4178688825f1b5c1118658821f061436b402583e20092084c66b021219bc19f86568213043c26181090cd5043e424864d0c12088433841098cae0ccc336410387b6016a07dc27305b503d6291821f0ab1008e01185b081e7003c2f14023804618e2078c009005a17ca077c00f0135033622a841f07ee06fc10c802f06c6055c0ca820d021e0334077832081db11b400b406980d2126a055c67b0e4602ac24740e787be129a055c0ab0c7e19ec1118722815702ac27d81d48157003c2fc85a70156154c0d582dd0e0502ae2d381cd09f602cc16e870307c205f4010406584f603ec03240a18142057c37140a18dca028431182230cb9028632e86e5105e087c34640938dce1a3c10f865e81171f0c157879280db06e4248406982ca03cc0b686a280a3002401640238246008a01dc1230605009e09181bf07c9) (q (ReplayFast.packedGroup 6 0xaa00dc01b003e00ac0178087004500be0518001011e002200fc01f043e003200fc03301f2000200dc001003600c407c401b8062003410f8022801b035400a802f0036007c00680fa8037000400a80db037e029409181cf084a110c01d801a805f005406d81bf0136000c00580170002034c07482e1005e029409181cf084a107c221843f07220c3a017c1cd002a00a62d580cd07c5005e0038029005e005404d8003043a022404880ed048a01e409e8016805300bc0038245002a000c10f80ef0016088c01a80a9005202aa017c041005e000c06e80350155010600a8044805f001c03e8245005304f40ec40238002018c04c401b815606fc00a83e500c6002405b80ca801f0054007805e802b00a40118015001a006a011c015004603cc0174023802a000c0f880230006014c02e82d901ea010c15480750fc100f609a8004805f000c011c007012a014200ac02b06b22144423836906d60194003400580060ba421c400380c20014027800100c600f4001800f017a008c025800300c202dc015400580060184015800100c6001400480b700d1001601780610006000403180a70146001400a8221014900be00780610002018c0278005005e03c400a804100e501a607c82230131000e0308003000d018602783af096606ec02783af09660fec416829509ae21441e083cb00c2000c0ec829f025604dc1ff837102821fcc137837280c30ebc1e0804f1092054c081404f83f6013a02fc0bf010a030a027c00710a2024400b82690055010605e8221018500a6020805f005101060d2884900c206a4020804f109201840d98299052a001c05c8143065101860718006809f21240154041835e001a01fc03f0f5e02843a6403f804a02cc3a540299092001a009c03f000a033c00983ad0052208c4288565086e000c0ec819f0256013a01fc0cf0026214414f8005019e004c1d68851065604640ec402987922002008c0d700c601a2002c2710002018c002800f01e20004009885104ee0044053810d0052200401f8041060e012e0e98008808308bc01e81bd07ca0574004403f80020c2409b80f9001e00040df80df07ca10940048415070604440ab816f029d00a64288061045e006e01e8099044601fa008c011012a001a008c27904ee006c009880100520c2409b812902a2042c08d8011050900a600d827904ee0014007800101e201fc0df802900120f9409081630432001a014c40f01f5006e014800504e2006c00982a900f60aac00080fd00c60ecc42882db007e04dc08a814e807f005c068808a8053006c00282a904e20e5c16a401b80260a24146832902760a2400280010026006c0148801083612f4031803d01ee039200dc01305120a341948851026e0232002c00710a2004c002813703b100164288005051215941278003012a20040958225029d0016009832906fa0dec1e887fd00260014428829f012a1504131809101c200a440080ad023602d2009c02b007e004c0ef806f1002006c02081df0755010600e81df00a900fe424804b0072004c110817080731ac400e86aa8027012c01c81fb002618da01cc231109200e200dc203003500e600980410c2d004e00e804b007207ec316863d0c820f5c129803f05c20a6c037851b00260b1430c8173088a111c3fc843104b208ac13b84a08097018c025806b03f618d2025c06300d621240258712807300ac25f82a300562124410840b10460ec40608187100a031c01f80ff0072190407b8554807300e4110851a807300fc402803901ce027c31e80630c6903fe296861901ef00e404f80e78f3a028439f40c78056212441183b100d60074096402584ae0092059c2650049028612f8024813b0984012409784b6009203ac29d004900e61648024806b091c01240218582009200cc3550031001e000800f000e00841ac884505f200d40d6821a8043214403a803900c601fc04c8223007a003c01080fa80eb00ac003885107aa0234134827100ea0112043c3dd0546027201cc4b5000d00ae01280ab06660002003c101000200e40128851001e041c050802b0166001c04b8123024e0ccc22780ab02760ed423080c7004206340f881db010e04c40ac8008818f031c01c4007814200ac01c8851000e031e10f80fe8167000408080a10056009416680b28143088c01c402b80560282045c2dd018d00ae16e802a808f011c189808a808f011c3d082af0fdd022e18a808a80cf019c012408f8246074a00fc0f7003d00e604782dd0071033610c817b01ce000402280250006075c068818b01670ccc0554085843e01ca016c1bf019a04841f2400d804a0cf40004009801a02cc016821f01090006004800080930024024410f80120bca014c0090051008e0048022810f002404340ab801202aa03cc00900f1043600482a4820f0024125410180120fba04bc009012d03fe004826681fb002426340fb8012122207cc00904fd03de004821081eb002427540f38012140a077c009099503b6004850881cb002437a40dd8012199a06dc0090ca5034e00486a48197002435c40c7801216b2061c0090bad02fe00485d0817b00242e540b380121ada054c0090c35029e00485c2814b00242db40a380121712050c0090c61026e00486ba81330024394409380121a0a047c0090e1902260048646810b002433f40838012) (ReplayFast.packedGroup 4 0x2c017828b001e007c00e802103f1003e035800e8003000c0128017002a0d94000803502be025c2144035804a005c040803d005e009401d8016801f00f40178039002a000c006800f0c7a18a401a862e801f00f400a80410442003c37b8035804200d43ec404184421c8201cc015007a00e2012c003013a005412880250fb1000601e802f008200c40a380410002005403b8066808300040178015007a03140338095008900ee14582a9050e0b52008c03b0082011c3e440098012004201cc0090071011600480ea800306c400040438012016a020c009030500f60f180008077002402a403383da0002018c009083100be4108000805b0f04000402b87b20002014c3bf0001009e1d6800080470f5c000401f80121a82005c0090015007600486b48037081c00040078012001a00cc3cb0989005e3ef8017012e1f5a00bc00d002b203c00040058006066c002400f8002003c380801d086e1c12007c70b00c61c02006c00304a100264248000800f03640824005902a0b52000c007001e006c00080090872001414c80188013000400d8015009a052c1f1844d0009000600f8015003600340e680090052000418281cd002e000c10f80dd01060124084810f00420f9418782490569007e00680010126007c004802d004e028a00fc01b007a))) (q (ReplayFast.packedGroup 2 0xe5c05d8015002100160028013004600ac1e5838b002e002c003801d007e0e340ec8008802f000c00b4001828a000200fc0c900010076014800080370524000400f8006003c40d80178026019a00ac027106d003e013802d000f002c015800300620ba400382d68017006c000c04f000600040128017002a) (q (ReplayFast.packedGroup 1 0xdc02b8059072e01b41ba8010800f010c007801300650016003800b000a01c40018018800f001400580010006013c057802b003a008c01b805700b2) (ReplayFast.packedGroup 0 0x4f000e0bac0028003005a009c00680b10026019c00f801b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13187 : (runProg 6 (evenMask 217) (s13187,get4 s13187 0) p13187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s13187 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u84 Z1437 84),Z3422,Z5415⟩,⟨(R u71 Z370 71),(R u7 Z1995 7),Z4042,(R Z5584 u93 93)⟩,⟨(R Z805 u79 79),(R (R Z2506 u108 108) u110 110),Z4722,(R (R Z5842 u114 114) u127 127)⟩,⟨(R u7 Z1141 7),Z2920,Z4986,(R Z6949 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u31 Z1560 31),Z3564,(R Z5449 u100 100)⟩,⟨Z514,(R u102 Z2059 102),Z4306,Z5633⟩,⟨Z864,Z2656,(R (R Z4814 u93 93) u100 100),(R Z5867 u127 127)⟩,⟨Z1210,Z3018,(R Z5044 u114 114),Z7277⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1658,Z3718,(R Z5502 u127 127)⟩,⟨(R u74 Z575 74),Z2247,Z4434,(R Z5677 u100 100)⟩,⟨Z969,(R u52 Z2683 52),Z4869,Z6761⟩,⟨(R u121 Z1265 121),(R (R (R Z3118 u108 108) u116 116) u122 122),Z5308,(R Z7594 u28 28)⟩⟩,⟨⟨(R u71 Z329 71),(R u52 Z1835 52),Z3866,(R (R (R Z5531 u93 93) u100 100) u127 127)⟩,⟨(R u74 Z690 74),Z2407,Z4610,(R Z5703 u100 100)⟩,⟨(R Z1074 u93 93),Z2827,Z4950,Z6815⟩,⟨(R u31 Z1358 31),(R u126 Z3306 126),(R Z5360 u100 100),(R Z7760 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1443,Z3437,(R Z5424 u93 93)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u71 Z2010 71),Z4070,(R (R Z5592 u100 100) u114 114)⟩,⟨(R Z809 u79 79),(R u121 Z2548 121),(R Z4732 u127 127),Z5850⟩,⟨(R u71 Z1158 71),(R Z2927 u116 116),(R Z4993 u100 100),(R (R Z6997 u28 28) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u31 Z1614 31),Z3589,Z5478⟩,⟨(R Z540 u79 79),(R Z2081 u100 100),(R Z4322 u100 100),(R Z5638 u114 114)⟩,⟨(R u84 Z891 84),(R Z2662 u116 116),Z4831,(R Z5872 u127 127)⟩,⟨Z1217,(R u57 Z3022 57),(R Z5050 u127 127),(R Z7446 u28 28)⟩⟩,⟨⟨(R Z269 u38 38),Z1788,Z3776,(R (R Z5509 u93 93) u100 100)⟩,⟨(R u74 Z586 74),Z2251,Z4462,(R Z5690 u100 100)⟩,⟨(R u84 Z1013 84),Z2761,Z4886,(R Z6783 u28 28)⟩,⟨(R u121 Z1277 121),(R (R (R Z3123 u108 108) u116 116) u122 122),Z5323,Z7631⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1893 u38 38) u45 45),Z3881,(R (R Z5558 u93 93) u127 127)⟩,⟨(R u7 Z716 7),(R (R Z2452 u79 79) u127 127),Z4666,(R Z5796 u114 114)⟩,⟨Z1079,Z2857,(R Z4954 u100 100),(R Z6835 u108 108)⟩,⟨(R Z1392 u95 95),Z3337,(R Z5397 u114 114),(R Z7823 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z1541 126),Z3498,(R Z5431 u100 100)⟩,⟨(R u106 (R u74 Z473 74) 106),(R u71 Z2018 71),Z4246,(R (R Z5597 u100 100) u127 127)⟩,⟨(R u65 Z843 65),Z2613,Z4749,(R Z5855 u114 114)⟩,⟨(R u71 Z1171 71),(R u57 Z2939 57),(R (R Z5001 u100 100) u127 127),Z7199⟩⟩,⟨⟨(R Z162 u20 20),Z1649,Z3619,Z5492⟩,⟨(R Z545 u79 79),Z2198,Z4362,Z5644⟩,⟨(R Z938 u20 20),(R u52 Z2668 52),Z4836,Z6719⟩,⟨Z1224,(R u121 Z3048 121),Z5220,(R Z7470 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1815 u97 97) u100 100),Z3806,(R Z5516 u93 93)⟩,⟨(R u109 Z632 109),Z2261,(R Z4486 u100 100),(R (R Z5694 u100 100) u114 114)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2770 u125 125),(R Z4892 u114 114),Z6790⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5338 u93 93),(R Z7690 u28 28)⟩⟩,⟨⟨(R u71 Z361 71),(R u102 (R u98 Z1951 98) 102),Z3990,(R (R Z5571 u93 93) u127 127)⟩,⟨Z770,(R Z2479 u64 64),(R Z4686 u114 114),(R Z5805 u114 114)⟩,⟨Z1104,(R Z2873 u127 127),(R (R Z4967 u93 93) u100 100),(R Z6845 u28 28)⟩,⟨(R u84 Z1425 84),Z3353,(R Z5404 u114 114),Z7831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z1546 126),Z3546,Z5438⟩,⟨(R u106 (R u74 Z485 74) 106),(R u71 Z2023 71),Z4278,Z5622⟩,⟨(R u65 Z851 65),Z2632,(R Z4801 u100 100),(R Z5860 u114 114)⟩,⟨(R Z1203 u20 20),(R u121 Z2955 121),Z5039,(R (R Z7253 u28 28) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1654 u95 95),Z3645,(R Z5497 u114 114)⟩,⟨Z555,Z2233,(R Z4414 u93 93),Z5650⟩,⟨(R u84 Z948 84),(R u52 Z2674 52),(R (R Z4843 u100 100) u114 114),Z6750⟩,⟨Z1228,(R Z3069 u127 127),(R (R Z5252 u100 100) u114 114),(R Z7512 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),Z1825,Z3859,(R (R (R Z5526 u93 93) u100 100) u114 114)⟩,⟨(R u74 Z679 74),(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4508 u100 100),(R Z5699 u100 100)⟩,⟨Z1032,(R u126 (R u102 Z2812 102) 126),(R Z4903 u127 127),(R Z6802 u108 108)⟩,⟨(R u74 Z1328 74),(R u126 Z3302 126),(R Z5354 u100 100),(R (R Z7750 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R u102 (R u98 Z1963 98) 102),Z4014,(R (R (R Z5576 u93 93) u114 114) u127 127)⟩,⟨Z783,(R (R Z2501 u108 108) u110 110),Z4702,(R Z5816 u127 127)⟩,⟨Z1128,Z2878,(R Z4977 u93 93),(R Z6870 u108 108)⟩,⟨(R u84 Z1429 84),Z3375,Z5410,(R u84 Z1429 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z1438 84),Z3425,(R Z5417 u127 127)⟩,⟨(R u1 Z398 1),(R u7 Z1996 7),(R Z4046 u127 127),(R (R Z5586 u93 93) u127 127)⟩,⟨(R Z806 u79 79),(R u57 Z2509 57),Z4724,Z5845⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2924,Z4988,Z6959⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u31 Z1566 31),Z3566,(R Z5451 u100 100)⟩,⟨Z522,(R u102 Z2070 102),(R Z4310 u127 127),Z5635⟩,⟨Z882,Z2657,(R Z4824 u93 93),(R Z5868 u127 127)⟩,⟨Z1212,(R u57 Z3019 57),(R Z5045 u114 114),(R Z7287 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u1 Z1672 1),Z3756,Z5504⟩,⟨Z577,Z2248,Z4450,(R Z5678 u100 100)⟩,⟨(R u84 Z1001 84),(R (R Z2741 u54 54) u61 61),Z4874,Z6772⟩,⟨(R u121 Z1270 121),(R (R Z3119 u116 116) u122 122),Z5310,(R Z7614 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z1836,Z3868,(R (R Z5553 u93 93) u114 114)⟩,⟨(R Z702 u110 110),(R u109 Z2428 109),Z4614,(R Z5705 u100 100)⟩,⟨(R Z1075 u93 93),Z2830,(R Z4951 u127 127),Z6822⟩,⟨(R Z1388 u95 95),(R Z3315 u127 127),(R Z5361 u100 100),(R (R Z7763 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u31 Z1461 31),Z3445,(R (R Z5425 u93 93) u114 114)⟩,⟨(R u65 Z424 65),(R u71 Z2012 71),Z4086,(R Z5593 u100 100)⟩,⟨(R u1 Z814 1),(R u121 Z2551 121),(R Z4745 u114 114),(R Z5851 u127 127)⟩,⟨(R u71 Z1161 71),Z2928,(R (R Z4996 u100 100) u114 114),(R Z7018 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3591,(R Z5480 u127 127)⟩,⟨(R Z541 u79 79),Z2189,Z4334,(R Z5640 u114 114)⟩,⟨(R u84 Z892 84),(R Z2663 u116 116),(R Z4832 u114 114),Z6714⟩,⟨(R u84 Z1219 84),(R u57 Z3030 57),Z5052,(R (R Z7449 u28 28) u108 108)⟩⟩,⟨⟨(R Z270 u38 38),Z1791,Z3780,(R Z5512 u93 93)⟩,⟨(R Z597 u108 108),Z2252,Z4464,(R Z5691 u100 100)⟩,⟨(R u84 Z1017 84),(R Z2766 u125 125),Z4887,Z6786⟩,⟨(R Z1282 u93 93),(R u126 Z3201 126),Z5325,(R Z7633 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u109 (R u102 Z1899 102) 109),Z3882,(R (R Z5566 u93 93) u114 114)⟩,⟨(R u7 Z723 7),Z2454,Z4668,Z5800⟩,⟨Z1082,Z2858,Z4964,(R Z6841 u28 28)⟩,⟨(R Z1393 u95 95),Z3341,Z5399,Z7824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z1542 126),Z3505,Z5434⟩,⟨(R u106 (R u74 Z476 74) 106),(R u71 Z2019 71),Z4254,Z5618⟩,⟨(R u65 Z845 65),(R u52 Z2619 52),(R Z4750 u127 127),(R (R Z5856 u114 114) u127 127)⟩,⟨(R u71 Z1174 71),(R u57 Z2941 57),Z5027,Z7220⟩⟩,⟨⟨(R Z164 u20 20),Z1650,Z3620,(R Z5493 u127 127)⟩,⟨Z546,Z2207,(R Z4366 u127 127),Z5645⟩,⟨(R Z940 u20 20),(R u52 Z2669 52),(R Z4837 u127 127),Z6724⟩,⟨(R u84 Z1225 84),(R u121 Z3058 121),(R (R Z5223 u93 93) u100 100),Z7471⟩⟩,⟨⟨(R u71 Z318 71),(R Z1817 u97 97),Z3830,(R Z5519 u93 93)⟩,⟨(R (R Z646 u79 79) u93 93),Z2262,(R (R Z4490 u100 100) u114 114),(R (R Z5695 u100 100) u114 114)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u126 Z2800 126),Z4896,Z6794⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R u31 Z3231 31),Z5345,(R (R Z7693 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z362 71),(R u102 (R u98 Z1956 98) 102),(R Z3994 u93 93),(R (R Z5572 u93 93) u114 114)⟩,⟨Z771,Z2488,(R Z4688 u114 114),(R Z5810 u127 127)⟩,⟨Z1107,(R Z2875 u127 127),(R Z4974 u93 93),Z6864⟩,⟨Z1426,Z3357,(R Z5405 u114 114),Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1547 u93 93),Z3547,Z5441⟩,⟨(R u74 (R Z487 u66 66) 74),Z2030,Z4294,Z5623⟩,⟨(R u65 Z853 65),Z2651,Z4808,(R (R Z5861 u114 114) u127 127)⟩,⟨(R Z1205 u20 20),(R u121 Z2957 121),Z5040,(R Z7254 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1655 u95 95),Z3649,(R (R Z5498 u114 114) u127 127)⟩,⟨Z564,(R (R Z2237 u105 105) u108 108),(R Z4416 u93 93),(R Z5652 u127 127)⟩,⟨(R u84 Z952 84),(R u52 Z2677 52),(R Z4846 u100 100),(R Z6754 u28 28)⟩,⟨Z1232,Z3071,(R Z5256 u100 100),(R Z7548 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),(R u52 Z1826 52),Z3860,(R (R Z5527 u93 93) u100 100)⟩,⟨(R u74 Z683 74),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z4510 u100 100) u127 127),(R Z5700 u100 100)⟩,⟨Z1056,(R u126 Z2813 126),Z4935,Z6806⟩,⟨(R u74 Z1331 74),(R u126 Z3303 126),(R Z5356 u100 100),(R Z7751 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),(R (R u102 Z1974 102) u110 110),Z4022,(R Z5579 u93 93)⟩,⟨Z798,(R (R Z2502 u108 108) u110 110),Z4704,(R Z5838 u114 114)⟩,⟨(R u7 Z1132 7),Z2907,(R (R Z4978 u93 93) u127 127),(R Z6874 u108 108)⟩,⟨Z1430,Z3382,Z5412,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1439,Z3428,(R (R Z5419 u93 93) u100 100)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u7 Z1997 7),Z4062,(R Z5589 u100 100)⟩,⟨(R Z807 u79 79),(R u57 Z2512 57),(R Z4726 u127 127),(R Z5846 u127 127)⟩,⟨(R u7 Z1148 7),(R Z2925 u116 116),Z4989,(R Z6972 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u31 Z1578 31),Z3568,(R Z5452 u100 100)⟩,⟨Z529,(R u102 Z2071 102),(R Z4314 u93 93),Z5636⟩,⟨Z884,Z2659,(R (R Z4825 u93 93) u127 127),Z5869⟩,⟨(R u84 Z1213 84),(R u57 Z3020 57),(R (R Z5046 u114 114) u127 127),(R Z7289 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1765,Z3758,Z5506⟩,⟨(R u74 Z583 74),Z2249,Z4454,(R (R Z5679 u100 100) u127 127)⟩,⟨(R u84 Z1004 84),Z2746,(R Z4883 u114 114),(R Z6775 u108 108)⟩,⟨(R u121 Z1271 121),(R (R Z3120 u108 108) u122 122),(R Z5312 u127 127),Z7615⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R u52 Z1837 52),Z3875,(R Z5554 u93 93)⟩,⟨(R u7 Z707 7),(R u109 Z2429 109),(R Z4618 u127 127),(R (R Z5706 u100 100) u127 127)⟩,⟨Z1076,Z2836,(R Z4952 u93 93),(R Z6825 u108 108)⟩,⟨(R Z1389 u95 95),Z3318,(R (R Z5362 u100 100) u127 127),(R (R Z7765 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1472 u30 30) u61 61),Z3469,(R Z5426 u93 93)⟩,⟨(R u106 (R u74 Z470 74) 106),(R u71 Z2013 71),Z4114,(R Z5595 u100 100)⟩,⟨(R u1 Z823 1),(R (R Z2556 u97 97) u114 114),Z4746,(R Z5852 u127 127)⟩,⟨(R u71 Z1165 71),(R Z2929 u116 116),(R Z4999 u100 100),(R Z7192 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1643,Z3606,Z5489⟩,⟨Z543,Z2194,(R Z4346 u114 114),(R Z5641 u114 114)⟩,⟨(R u84 Z901 84),(R Z2664 u116 116),Z4833,Z6716⟩,⟨(R u84 Z1221 84),(R u121 Z3046 121),Z5054,(R Z7450 u28 28)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z1813 u97 97) u100 100),Z3783,(R Z5514 u93 93)⟩,⟨Z599,Z2259,(R Z4466 u127 127),(R (R Z5692 u100 100) u127 127)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2767 u125 125),(R Z4888 u127 127),Z6788⟩,⟨Z1288,(R u126 Z3203 126),(R (R Z5328 u93 93) u100 100),(R (R Z7648 u28 28) u108 108)⟩⟩,⟨⟨(R u7 Z340 7),(R u102 Z1900 102),Z3907,(R Z5567 u93 93)⟩,⟨(R u31 (R u7 Z725 7) 31),Z2461,(R Z4674 u114 114),(R Z5802 u114 114)⟩,⟨Z1088,Z2863,(R Z4965 u127 127),(R Z6843 u28 28)⟩,⟨Z1421,Z3351,Z5401,(R Z7827 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1544 126),Z3531,Z5436⟩,⟨(R u106 (R u74 Z479 74) 106),(R u71 Z2021 71),Z4262,(R Z5619 u114 114)⟩,⟨(R u65 Z847 65),(R u52 Z2620 52),(R Z4799 u93 93),(R Z5857 u114 114)⟩,⟨Z1182,(R u57 Z2945 57),(R Z5036 u114 114),Z7224⟩⟩,⟨⟨(R u84 Z184 84),Z1652,Z3642,(R Z5494 u114 114)⟩,⟨Z551,Z2210,(R Z4370 u93 93),(R Z5646 u127 127)⟩,⟨(R u84 Z945 84),(R u52 Z2671 52),(R Z4840 u100 100),Z6725⟩,⟨(R u84 Z1226 84),(R u121 Z3059 121),(R Z5233 u93 93),(R Z7483 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),Z1823,Z3854,(R (R Z5523 u93 93) u100 100)⟩,⟨Z652,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z4494 u100 100),(R (R Z5696 u100 100) u114 114)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u126 (R u102 Z2806 102) 126),(R Z4897 u127 127),Z6799⟩,⟨(R u74 Z1320 74),(R (R Z3232 u61 61) u64 64),Z5348,(R Z7714 u108 108)⟩⟩,⟨⟨(R u71 Z363 71),(R u102 (R u98 Z1957 98) 102),Z3998,(R (R Z5574 u93 93) u114 114)⟩,⟨Z774,Z2489,(R (R Z4690 u114 114) u127 127),Z5814⟩,⟨Z1126,(R Z2876 u127 127),(R Z4975 u93 93),(R Z6865 u108 108)⟩,⟨Z1427,Z3372,(R Z5406 u114 114),Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u31 Z1554 31),Z3550,(R Z5447 u100 100)⟩,⟨Z493,Z2047,Z4298,(R Z5624 u127 127)⟩,⟨(R u65 Z854 65),Z2652,(R Z4812 u127 127),(R (R Z5862 u114 114) u127 127)⟩,⟨(R Z1207 u20 20),(R u121 Z2962 121),(R Z5041 u127 127),(R Z7274 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1656 u95 95),Z3663,Z5500⟩,⟨(R (R Z569 u10 10) u28 28),(R (R Z2238 u105 105) u108 108),(R (R Z4418 u93 93) u127 127),(R Z5673 u100 100)⟩,⟨Z958,(R u52 Z2678 52),(R Z4847 u100 100),Z6757⟩,⟨(R u57 Z1239 57),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5296,(R Z7590 u28 28)⟩⟩,⟨⟨(R u71 Z326 71),Z1827,Z3861,(R (R Z5529 u93 93) u100 100)⟩,⟨(R u74 Z684 74),(R u62 (R u46 Z2364 46) 62),Z4594,(R (R Z5701 u100 100) u127 127)⟩,⟨(R Z1070 u93 93),(R u126 (R u102 Z2818 102) 126),Z4939,Z6811⟩,⟨(R Z1336 u122 122),(R u126 Z3304 126),(R (R Z5357 u100 100) u114 114),(R (R Z7755 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1990 7),Z4030,(R (R Z5580 u93 93) u127 127)⟩,⟨Z800,(R (R Z2503 u108 108) u110 110),(R Z4706 u127 127),(R Z5840 u114 114)⟩,⟨(R u7 Z1135 7),Z2912,(R Z4979 u100 100),(R Z6878 u108 108)⟩,⟨(R u84 Z1431 84),Z3385,Z5413,(R u84 Z1431 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u84 Z1440 84),Z3433,(R Z5422 u93 93)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u71 Z2007 71),(R Z4066 u93 93),(R Z5591 u100 100)⟩,⟨(R Z808 u79 79),(R u121 Z2544 121),(R Z4730 u127 127),Z5848⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z2926 u116 116),(R Z4990 u127 127),(R Z6982 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1606,Z3570,(R (R Z5453 u100 100) u127 127)⟩,⟨Z535,(R u102 Z2072 102),Z4318,(R Z5637 u127 127)⟩,⟨(R Z887 u20 20),(R Z2661 u116 116),(R Z4826 u100 100),(R Z5871 u127 127)⟩,⟨(R u84 Z1215 84),(R u57 Z3021 57),Z5049,Z7420⟩⟩,⟨⟨Z247,Z1773,Z3764,(R Z5508 u127 127)⟩,⟨(R u74 Z584 74),Z2250,Z4458,(R (R Z5687 u100 100) u114 114)⟩,⟨(R u84 Z1007 84),Z2758,Z4884,Z6779⟩,⟨(R u121 Z1276 121),(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z5315 u100 100),(R Z7627 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R u52 Z1838 52),Z3880,(R Z5557 u93 93)⟩,⟨(R u7 Z710 7),(R u109 Z2438 109),(R Z4650 u114 114),(R (R Z5707 u100 100) u127 127)⟩,⟨Z1077,Z2852,Z4953,Z6832⟩,⟨Z1391,Z3326,(R Z5384 u114 114),(R Z7819 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z1539 126),Z3489,(R Z5429 u93 93)⟩,⟨(R u74 Z472 74),(R u71 Z2016 71),(R Z4206 u100 100),(R Z5596 u100 100)⟩,⟨(R u65 Z840 65),(R (R (R Z2585 u34 34) u54 54) u58 58),Z4748,(R Z5854 u114 114)⟩,⟨(R u71 Z1167 71),(R Z2930 u116 116),(R Z5000 u100 100),(R Z7198 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1646,Z3616,Z5491⟩,⟨(R Z544 u79 79),Z2196,Z4358,(R (R Z5642 u114 114) u127 127)⟩,⟨(R (R Z915 u66 66) u114 114),(R u52 Z2667 52),Z4835,Z6717⟩,⟨Z1222,(R u121 Z3047 121),(R Z5056 u127 127),Z7469⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1814 u97 97) u100 100),Z3805,(R (R Z5515 u93 93) u114 114)⟩,⟨Z620,Z2260,(R Z4478 u100 100),(R (R Z5693 u100 100) u114 114)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2769 u125 125),(R Z4891 u114 114),(R Z6789 u108 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 Z3208 126),(R Z5336 u93 93),(R Z7669 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),(R u109 (R u102 Z1905 102) 109),Z3986,(R Z5570 u93 93)⟩,⟨Z758,Z2472,(R Z4682 u114 114),(R Z5804 u114 114)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z2872 u127 127),(R Z4966 u93 93),(R (R Z6844 u28 28) u108 108)⟩,⟨(R u84 Z1422 84),Z3352,(R Z5403 u114 114),(R Z7829 u108 108)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u126 Z1545 126),Z3545,(R Z5437 u114 114)⟩,⟨(R u106 (R u74 Z482 74) 106),(R u71 Z2022 71),(R Z4266 u100 100),Z5620⟩,⟨(R u65 Z849 65),(R u52 Z2623 52),Z4800,(R Z5858 u114 114)⟩,⟨Z1197,(R u57 Z2947 57),Z5037,(R Z7250 u28 28)⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R Z1653 u95 95),Z3644,(R Z5496 u114 114)⟩,⟨Z553,Z2214,(R Z4386 u93 93),Z5648⟩,⟨(R u84 Z947 84),(R u52 Z2672 52),(R Z4842 u100 100),(R Z6727 u108 108)⟩,⟨(R u84 Z1227 84),(R u121 Z3060 121),Z5245,(R Z7502 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u52 Z1824 52),Z3858,(R (R Z5525 u93 93) u100 100)⟩,⟨Z654,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z4506 u100 100),(R (R (R Z5697 u100 100) u114 114) u127 127)⟩,⟨Z1023,(R u126 Z2807 126),Z4901,Z6800⟩,⟨(R u74 Z1326 74),(R u126 Z3301 126),Z5350,(R Z7749 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),(R u102 (R u98 Z1962 98) 102),(R Z4002 u100 100),(R (R Z5575 u93 93) u114 114)⟩,⟨Z777,Z2500,Z4698,(R Z5815 u127 127)⟩,⟨Z1127,(R Z2877 u127 127),(R Z4976 u93 93),Z6866⟩,⟨(R u84 Z1428 84),Z3373,(R (R Z5407 u114 114) u127 127),(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨Z88,(R u31 Z1557 31),Z3563,(R (R Z5448 u100 100) u114 114)⟩,⟨Z503,(R u102 Z2058 102),Z4300,(R Z5632 u114 114)⟩,⟨(R u65 Z856 65),Z2655,(R Z4813 u93 93),Z5866⟩,⟨(R u84 Z1209 84),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z5042 u114 114),Z7275⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1657 u95 95),Z3716,Z5501⟩,⟨(R (R Z572 u10 10) u28 28),(R (R Z2239 u105 105) u108 108),(R Z4422 u100 100),(R (R Z5674 u100 100) u114 114)⟩,⟨Z961,(R u52 Z2680 52),(R (R Z4848 u100 100) u127 127),(R Z6760 u108 108)⟩,⟨(R u57 Z1242 57),Z3104,(R Z5301 u114 114),(R (R Z7593 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z328 71),(R u52 Z1828 52),Z3863,(R (R Z5530 u93 93) u100 100)⟩,⟨(R u74 Z689 74),Z2401,Z4602,(R Z5702 u100 100)⟩,⟨(R Z1073 u93 93),Z2825,Z4948,(R Z6814 u108 108)⟩,⟨Z1341,(R u126 Z3305 126),(R Z5359 u100 100),(R (R Z7759 u28 28) u108 108)⟩⟩,⟨⟨(R u71 Z369 71),(R u7 Z1992 7),Z4038,(R Z5582 u93 93)⟩,⟨Z803,(R Z2504 u110 110),Z4716,(R Z5841 u114 114)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2914,(R Z4985 u114 114),(R Z6880 u108 108)⟩,⟨(R u84 Z1435 84),Z3388,(R Z5414 u127 127),(R u84 Z1435 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13187 ok13187)
