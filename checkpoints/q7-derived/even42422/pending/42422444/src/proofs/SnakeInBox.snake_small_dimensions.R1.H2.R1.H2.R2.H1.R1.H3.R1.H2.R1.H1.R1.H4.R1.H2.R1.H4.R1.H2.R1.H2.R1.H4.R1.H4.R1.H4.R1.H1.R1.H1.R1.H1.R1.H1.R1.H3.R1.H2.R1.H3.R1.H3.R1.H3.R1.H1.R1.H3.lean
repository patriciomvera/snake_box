import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647037456424) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 17046683754) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 7305577260705321746440) (lf 48933166964745) (lf 48933166964745)) (node (lf 13651122103079349665842) (lf 1071975470918910040) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 900799099506311300) (lf 116557561380948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 8412670170690432434248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 7305577262904345001996) (lf 14027448521) (lf 14027448521)) (lf 140203706269886)) (node (node (lf 1812127763) (lf 704552) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 666609718516678668) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832722075) (lf 7969732112650693017622) (lf 14832722075) (lf 14832722075)) (lf 3359031)) (node (node (lf 15944730714125) (lf 1116987273641639980) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369022) (lf 101166210785318) (lf 21475369022) (lf 21475369022)) (node (lf 1892455) (lf 7969759143044550311974) (lf 1892455) (lf 1892455)) (lf 3162479))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9371846809433940754486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 828752500516749320) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 8781623064364780814404) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 1026943869403299936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 1008922871206690900) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 6272640659568023879692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227913)) (node (node (lf 10537312403) (lf 1144019866924613672) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 1103496267310956556) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 7969876227838769135638) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1103489672657010736) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7674728331454972461094) (lf 131407143297191) (lf 131407143297191)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 7822284280641524072506) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436432397) (lf 855785093397463048) (lf 5436432397) (lf 5436432397)) (lf 17114783975)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 123152416637014) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641470535) (lf 936849886958714892) (lf 52232641470535) (lf 52232641470535)) (lf 3227927)) (node (node (lf 819742003734659206) (lf 7114244136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 1103466581167652886) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315920) (lf 6272640672762163413028) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244369)) (node (node (lf 14966841503) (lf 123158724870216) (lf 14966841503) (lf 14966841503)) (node (lf 6778593349) (lf 1103492972131467326) (lf 6778593349) (lf 6778593349)) (node (lf 1630363545428901930) (lf 891813893100847152) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060024331))) (node (node (node (lf 73735) (lf 900825487919087680) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 9371846814931498893376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 7969885227341442498568) (lf 7449862223) (lf 7449862223)) (lf 2007229)) (node (node (lf 3288473609) (lf 1116978477548617756) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 9372063008604333998182) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 7305703368091958116372) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 1515657) (lf 11543429164) (lf 1515657) (lf 1515657)) (node (lf 140200686117047) (lf 1103496268250480666) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 891813892295540772) (lf 7181492323) (lf 7181492323)) (lf 3514795)) (node (node (lf 1335331) (lf 868438) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 1103500669920936016) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144045712428351662) (lf 1071961177267748926) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1105960)))) (node (node (node (node (lf 548869) (lf 954857688331354156) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 837769592020877366) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 8781316786604770230280) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 7969876249829001691198) (lf 2007219) (lf 2007219))) (node (node (lf 352267) (lf 116557561544788) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 1008916274136924232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206673) (lf 8191020978444014092300) (lf 15101206673) (lf 15101206673)) (lf 3227907)) (node (node (lf 14161191059) (lf 868392) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1103472078054785036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161633435) (lf 7969741119849947774998) (lf 14161633435) (lf 14161633435)) (lf 3522871)) (node (node (lf 156132597465100) (lf 9372062976718496792620) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691421881) (lf 1103490771497566246) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 7969786164642314584102) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703))) (node (node (node (lf 1204363) (lf 15301640203) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 9371900852629469298742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 7969732104954111623176) (lf 14564270277) (lf 14564270277)) (node (lf 8121147495) (lf 8191327255104513048646) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 1117015862219309152) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1117009263874195540) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 7305658327697637818380) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 117108525670533) (lf 1035937872303685672) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 1103464382010146836) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913153249393488019486) (lf 7969930271034297679894) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342663)) (node (node (lf 4228112407) (lf 136351925076026) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103500667773452336) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 7969885243834116915238) (lf 16711999717) (lf 16711999717)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1035927978913873974) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 9150449853951027707962) (lf 102816082665643) (lf 102816082665643)) (node (lf 182523896823820) (lf 936849886690279432) (lf 182523896823820) (lf 182523896823820)) (lf 2039929)) (node (node (lf 1695883) (lf 10469687324) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 1144039658134208598) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 7969885229540465754124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162395)) (node (node (lf 1237129) (lf 1117015860944044072) (lf 1237129) (lf 1237129)) (node (lf 864795044787617948) (lf 134702523662358) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 193520556769360) (lf 7969741127546529169444) (lf 193520556769360) (lf 193520556769360)) (lf 3424597)) (node (node (lf 1581215) (lf 136352864600136) (lf 1581215) (lf 1581215)) (node (lf 125908377182403) (lf 1103492972534120516) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 1071957878195994672) (lf 15906676909) (lf 15906676909)) (lf 9060401163))) (node (node (node (lf 1122439) (lf 1144019867529101376) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 1008911876090413120) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 8781587002582412951560) (lf 16040730831) (lf 16040730831)) (lf 134156258083004)) (node (node (lf 1187981) (lf 900814488306286632) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578662) (lf 1103466580228128776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 7305793440084505690132) (lf 123709622493385) (lf 123709622493385)) (lf 3522857)) (node (node (lf 972878684649324680) (lf 11543593004) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140200551866543) (lf 1103478676735262756) (lf 140200551866543) (lf 140200551866543)) (node (lf 1035953273856082082) (lf 1071957877390688292) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424613)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1103512765085892696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040730801) (lf 972885284000301124) (lf 16040730801) (lf 16040730801)) (lf 109960223064104)))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 7379562420672666271798) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 828744803935240200) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859795) (lf 7969930293024530235454) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 1144030862913814612) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8486511190180933402696) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 7231799293808627335180) (lf 1745107) (lf 1745107)) (lf 3318163)) (node (node (lf 12013756563) (lf 864791188308672552) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1103478675124649996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960373571738) (lf 855785094336987158) (lf 120960373571738) (lf 120960373571738)) (lf 3350935)) (node (node (lf 86322065875085) (lf 12214517814) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575609) (lf 1103503965637296166) (lf 12953575609) (lf 12953575609)) (node (lf 15504007335) (lf 909828290939273254) (lf 15504007335) (lf 15504007335)) (lf 3252619))) (node (node (node (lf 1597587) (lf 868363) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 7674593206973476683784) (lf 14027399305) (lf 14027399305)) (lf 8523800663)) (node (node (lf 385035) (lf 1117019160485757030) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 9150593983432754987092) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 7231889365801174908940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 47832447049751) (lf 1008922871206674472) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 1103475377126588436) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 7231871359099246788634) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 1302679) (lf 123158187999296) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 108864000139334) (lf 14161600707) (lf 14161600707)) (node (lf 16711999689) (lf 8191327237512327004198) (lf 16711999689) (lf 16711999689)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1144014369970962486) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 1144016568389910586) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 7231979435594699227144) (lf 5436465223) (lf 5436465223)) (lf 206716307144792)) (node (node (lf 1433759) (lf 10469851164) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1144050653250650198) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 7305649324896429572116) (lf 48934106603593) (lf 48934106603593)) (lf 3293467)) (node (node (lf 14563860617) (lf 1144040757645852712) (lf 14563860617) (lf 14563860617)) (node (lf 69823350956087) (lf 1103496267982045206) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 7969759141945038684196) (lf 15101321425) (lf 15101321425)) (lf 3178841)) (node (node (lf 1843357) (lf 125358553464916) (lf 1843357) (lf 1843357)) (node (lf 954873085387358340) (lf 936857581996605510) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13503516619794991923246) (lf 7969885249331675054128) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819740903148535836))) (node (node (node (lf 1122313) (lf 1008916276754251848) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 8412724209487914467392) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 5682263784414951669772) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640382)) (node (node (lf 11879456905) (lf 1026915279751708712) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 134702523547656) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 7969885233938512265236) (lf 15101272265) (lf 15101272265)) (lf 3309867)) (node (node (lf 10404224882845061103626) (lf 7822320301741961707564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7084410014100092207262) (lf 1103490771363348516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604253569890156580) (lf 7969876235535350530084) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359079)) (node (node (lf 11476983971) (lf 126459138850916) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 6124949611188743929864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1712305) (lf 972886383511928902) (lf 1712305) (lf 1712305)) (lf 9060401192)))) (node (node (node (node (lf 1106053) (lf 12483387450) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8486367065097252634678) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 7969669054559328321544) (lf 14027399367) (lf 14027399367)) (node (lf 991349) (lf 8191246189211708604484) (lf 991349) (lf 991349))) (node (node (lf 3020136461) (lf 9329000534) (lf 3020136461) (lf 3020136461)) (node (lf 7449468971) (lf 9150620998433449492552) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 6272631652368769122316) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 46731190509587) (lf 864793387331960872) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 891789699885613068) (lf 16711688377) (lf 16711688377)) (node (lf 1810589) (lf 999900282413105174) (lf 1810589) (lf 1810589)) (lf 3506497)) (node (node (lf 14832345229) (lf 12214681654) (lf 14832345229) (lf 14832345229)) (node (lf 12953559217) (lf 1103489672254357546) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 1071957877524906022) (lf 15503777959) (lf 15503777959)) (lf 3449251))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9150620988537844842550) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 828755799051681800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986667575)) (node (node (lf 81605370723245044590002182) (lf 1144050653854679160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 1117009263874359380) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 855785093665898508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178773)) (node (node (lf 10256777044239291965446) (lf 1144030862041055272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 846779546229620890) (lf 1103490770289606676) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17114587295) (lf 936849887898239002) (lf 17114587295) (lf 17114587295)) (lf 3440973)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 134704134553680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136354878750920) (lf 882806693443436586) (lf 136354878750920) (lf 136354878750920)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 1008908580172857402) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 7822320312737077985344) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (lf 1121531563521802424)) (node (node (lf 1187857) (lf 954848888681562140) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 9371981942711529554020) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 7305658332095684329492) (lf 66526426882121) (lf 66526426882121)) (lf 3522845)) (node (node (lf 1777813) (lf 100067101294636) (lf 1777813) (lf 1777813)) (node (lf 69823216705591) (lf 1103472078994309146) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764496) (lf 7674638258362913259556) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342687)) (node (node (lf 1581201) (lf 139652204838996) (lf 1581201) (lf 1581201)) (node (lf 1026937276696404100) (lf 1103512763877933126) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114718415) (lf 882809992917844030) (lf 17114718415) (lf 17114718415)) (lf 1008892087766876188))) (node (node (node (lf 9740205138888510980100) (lf 109960491778120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 9371981922920320254016) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (lf 140203773386943)) (node (node (lf 14027202705) (lf 12214255656) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 1103496267042521096) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967087315) (lf 8191327227616722354196) (lf 14967087315) (lf 14967087315)) (lf 3178801)) (node (node (lf 12550660251) (lf 954857684774584364) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588483047582) (lf 1103503965503078436) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 8781587017975575740452) (lf 15906676933) (lf 15906676933)) (lf 3359083)) (node (node (lf 15235113123) (lf 15435907174) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 5534689829625983565832) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 972891881070067792) (lf 974931) (lf 974931)) (lf 126453166161960))))) (node (node (node (node (node (lf 90117) (lf 819749699509993516) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 139654620758136) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 7674512142180183867400) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023669) (lf 1071978769453793374) (lf 2023669) (lf 2023669))) (node (node (lf 1138699) (lf 1008922873824018516) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 8486457146985404858440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206735) (lf 7453151215494289850380) (lf 15101206735) (lf 15101206735)) (lf 3162371)) (node (node (lf 10134659219) (lf 15033172008) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1103463281961631756) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005387) (lf 6494001593950499291158) (lf 14967005387) (lf 14967005387)) (lf 3408183)) (node (node (lf 156132597514260) (lf 1144008871808516140) (lf 156132597514260) (lf 156132597514260)) (node (lf 175926223028272) (lf 134702523793446) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 828759099599880230) (lf 56631493189671) (lf 56631493189671)) (lf 3244399))) (node (node (node (lf 1204359) (lf 1106006) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 954863182332723254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013061) (lf 7305649318299359805448) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007253) (lf 7969930297422576746566) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 1035951068658057312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1026937269984608340) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486509076) (lf 6494001588452941152268) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260681)) (node (node (lf 14295408787) (lf 954873077803057192) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814629402) (lf 1103500665357533196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 7969885235038023893014) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1103490772168654896) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 7969876236634862157862) (lf 135805189808295) (lf 135805189808295)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 100064618528822) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 864793388808405050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5033730061) (lf 882806691161735176) (lf 5033730061) (lf 5033730061)) (lf 17114783927)) (node (node (lf 1695889) (lf 105563585773596) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1117015860944044118) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 7231979437793722482700) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 1237141) (lf 136347495612456) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 1103472078725873686) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818520) (lf 828753601907441700) (lf 193520556818520) (lf 193520556818520)) (lf 3342673)) (node (node (lf 1302685) (lf 125357748158536) (lf 1302685) (lf 1302685)) (node (lf 55531042054213) (lf 1103500668712976446) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 909828291610361904) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064618266635))) (node (node (node (lf 188423) (lf 105562176667712) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 954868681233039424) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 8191246156226359771144) (lf 14027448523) (lf 14027448523)) (lf 1941725)) (node (node (lf 5435957257) (lf 9150593952646429409308) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1103458883646619656) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 7969786154746709934100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260711)) (node (node (lf 1777801) (lf 123156845821996) (lf 1777801) (lf 1777801)) (node (lf 140200686117039) (lf 1103500666297057306) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 909828290805055524) (lf 15369789635) (lf 15369789635)) (lf 3539297)) (node (node (lf 2617548835) (lf 16643981398) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1103503968455868496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 891820490707484740) (lf 1958125) (lf 1958125)) (lf 100064618266664)))) (node (node (node (node (lf 155659) (lf 94567328825388) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 8412553067204515938358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 6051207670890045292552) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023651) (lf 8781532989073698357310) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 1117009264881107028) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1035937872303800392) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 8781316788803793485836) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3252619)) (node (node (lf 10403111059) (lf 16643981352) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1103473177566429196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060556353738) (lf 8191102048734865047574) (lf 122060556353738) (lf 122060556353738)) (lf 3359035)) (node (node (lf 10537361557) (lf 105565330604086) (lf 10537361557) (lf 10537361557)) (node (lf 106115691421873) (lf 1103492970520854566) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400238163494748198) (lf 855785095410728998) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3482023))) (node (node (node (lf 1335435) (lf 15436144742) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1026920777310191670) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 8781388844198808289288) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147479) (lf 8781623065464292442182) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 1144037459715145824) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8412724220483030745172) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 8781397853597086302220) (lf 121510599237829) (lf 121510599237829)) (lf 3244301)) (node (node (lf 954848892909928580) (lf 109958276907048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 1103466581033435156) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913288357382309134366) (lf 8191327228716233981974) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3408201)) (node (node (lf 6375596055) (lf 109964048269376) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103503966308384816) (lf 14161584323) (lf 14161584323)) (node (lf 15504023753) (lf 8191246172719034187814) (lf 15504023753) (lf 15504023753)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 100064887128118) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 9150485882748046737466) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524299477004) (lf 972878683709308936) (lf 182524299477004) (lf 182524299477004)) (lf 1693419988264583256)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 1144040757645852758) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 7969930265536739541004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 1515671) (lf 1035953265466703912) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 1103489670912180246) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 828755800930730020) (lf 15101321437) (lf 15101321437)) (lf 3473749)) (node (node (lf 1843359) (lf 139651399532616) (lf 1843359) (lf 1843359)) (node (lf 125908377215173) (lf 1103496271069052996) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 7231979457584931782704) (lf 1957999) (lf 1957999)) (lf 85770966990876))) (node (node (node (lf 1237127) (lf 954873081225707592) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1026926274868330560) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 8191327221019652587528) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 11879456909) (lf 954857684640038952) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1103472077786349576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 7674728321559367811092) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 134702523777060) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 7231979450987862016036) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 11476967587) (lf 15033253984) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1103512765488545886) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941713) (lf 999906881764573252) (lf 1941713) (lf 1941713)) (lf 109960491499560)))) (node (node (node (node (lf 548883) (lf 12214919222) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 7822284278442500816950) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 7231799291609604079624) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 8191327250706466537534) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 123154362794070) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1008916274808094792) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 14161240211) (lf 1035927976698888232) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 101164465954828) (lf 12953526455) (lf 12953526455)) (node (lf 122059885199514) (lf 891813891356016662) (lf 122059885199514) (lf 122059885199514)) (lf 3375425)) (node (node (lf 103914386186389) (lf 123157516910646) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575601) (lf 1103512761730449446) (lf 12953575601) (lf 12953575601)) (node (lf 16040911047) (lf 936849888703545382) (lf 16040911047) (lf 16040911047)) (lf 3375481))) (node (node (node (lf 1597603) (lf 1138794) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 8486529194683838267446) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 7969741112153366380552) (lf 14564270217) (lf 14564270217)) (lf 8523800631)) (node (node (lf 385031) (lf 1144040758250029158) (lf 385031) (lf 385031)) (node (lf 16040583343) (lf 8486529211176512684116) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 7969759128750899150860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687)) (node (node (lf 10256632915856606773254) (lf 1026937269984591912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 134702523645972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862863) (lf 7453232287984164061210) (lf 140202833862863) (lf 140202833862863)) (lf 3195211)) (node (node (lf 1564831) (lf 125357211287616) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 134703463465030) (lf 15235342531) (lf 15235342531)) (node (lf 2040037) (lf 8781623047872106397734) (lf 2040037) (lf 2040037)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 1144014370239397942) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 9371972912422530613306) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 7305766411889671651336) (lf 6376005711) (lf 6376005711)) (lf 16712130777)) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 9150612004428334268512) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882133) (lf 7674584206371291693076) (lf 66526426882133) (lf 66526426882133)) (lf 3391773)) (node (node (lf 14564139159) (lf 136347495776296) (lf 14564139159) (lf 14564139159)) (node (lf 69823350956063) (lf 1103500666028621846) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305049) (lf 828759099465662500) (lf 15101305049) (lf 15101305049)) (lf 3277145)) (node (node (lf 12953297041) (lf 126458065109076) (lf 12953297041) (lf 12953297041)) (node (lf 1026930679425286276) (lf 1103496271203270726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503584176538449985582) (lf 8191246178216592326704) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 819740903416971292))) (node (node (node (lf 40134925950981) (lf 1008916277022687304) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915728511141) (lf 9150593972437638709312) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 6051198665889813790732) (lf 16040714439) (lf 16040714439)) (lf 1720444884563509310)) (node (node (lf 14026940553) (lf 1035922479140667432) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 1103489669972656136) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 8191246162823429537812) (lf 16711950553) (lf 16711950553)) (lf 3326251)) (node (node (lf 10671595675) (lf 900814489246040108) (lf 10671595675) (lf 10671595675)) (node (lf 9371810785588751548590) (lf 1103492970386636836) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1603345245796859940) (lf 7674737337554715590692) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408231)) (node (node (lf 12013854883) (lf 15301689444) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 6272523563778688778248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723101360) (lf 999907981276201030) (lf 130857723101360) (lf 130857723101360)) (lf 123154362794024)))) (node (node (node (node (lf 1138821) (lf 12886007872) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9150449851752004452406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 8191029983444245594120) (lf 114912455614601) (lf 114912455614601)) (node (lf 958565) (lf 7969903274725300846660) (lf 958565) (lf 958565))) (node (node (lf 80999653353768227677749252) (lf 136348502523990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 9371981927318366765128) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 828752500785184780) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 46731190509573) (lf 1116994970222805032) (lf 46731190509573) (lf 46731190509573)) (node (lf 136352328261814) (lf 1103490769752735756) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 7305793441184017317910) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 103914386137229) (lf 136351656640566) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526449) (lf 1103500667370799146) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526599) (lf 7231979452087373643814) (lf 131407143526599) (lf 131407143526599)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 17046757502) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 9371981917422762115126) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198019) (lf 828759097586614280) (lf 13893198019) (lf 13893198019)) (lf 17114800375)) (node (node (lf 1187979) (lf 837755296490520604) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 1144030862041235540) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 882806691430170636) (lf 52232775721031) (lf 52232775721031)) (lf 3195157)) (node (node (lf 84023517546408279781031942) (lf 123151745466408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 1103492969312894996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1144037465621381278) (lf 7305793443383040573466) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457357)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 134704671424600) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 909828291207708714) (lf 61030076604459) (lf 61030076604459)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 1026922978950807610) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 900825484362317888) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 3113076)) (node (node (lf 1140957193) (lf 8265096193911231774748) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1117018059967381604) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 7453232284685629177876) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 12416360585) (lf 105564659515436) (lf 12416360585) (lf 12416360585)) (node (lf 96111964126363120197550110) (lf 134702523695130) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 1843345) (lf 15033172054) (lf 1843345) (lf 1843345)) (node (lf 1630279) (lf 1103496271471706186) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 891817192172601406) (lf 17114718383) (lf 17114718383)) (lf 1116978478555529244))) (node (node (node (lf 79791760605864921497911300) (lf 1117002668079775816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 9372062987713613070400) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 828743704692031500) (lf 53331750412361) (lf 53331750412361)) (lf 140204243271902)) (node (node (lf 1204243) (lf 12885426216) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1103500665089097736) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967087307) (lf 6125057705276382412822) (lf 14967087307) (lf 14967087307)) (lf 3211569)) (node (node (lf 12550627475) (lf 8486457131592242069548) (lf 12550627475) (lf 12550627475)) (node (lf 9371806279240076607646) (lf 1103512761596231716) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15906676901) (lf 8191327236412815376420) (lf 15906676901) (lf 15906676901)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 136354877866086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 6124985639985762959368) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 999913478834339920) (lf 974899) (lf 974899)) (lf 9329000488))))) (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 7379535399074901999670) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 7969660047360073564168) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 7305793463174249873470) (lf 2007267) (lf 2007267))) (node (node (lf 106507) (lf 1008922874092453972) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 954873079279550536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206729) (lf 7674512144379207122956) (lf 15101206729) (lf 15101206729)) (lf 3187075)) (node (node (lf 10403094675) (lf 15301640232) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1103464381473275916) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005339) (lf 828753600967917590) (lf 14967005339) (lf 14967005339)) (lf 3424567)) (node (node (lf 156132597514252) (lf 8486529189186280128556) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926223028272) (lf 1103486373450989606) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7231916401692590342182) (lf 61029808136231) (lf 61029808136231)) (lf 3285391))) (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 8412670160794827784246) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 7453223270889304653832) (lf 14027399365) (lf 14027399365)) (node (lf 2023543) (lf 8191291226307494019142) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 123154631311456) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 1035944469373567060) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 828753600296828940) (lf 119311307530437) (lf 119311307530437)) (lf 3293449)) (node (node (lf 14295474325) (lf 1008916274136809512) (lf 14295474325) (lf 14295474325)) (node (lf 105016045559979) (lf 1103503963892465676) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001951) (lf 8191246163922941165590) (lf 53332690001951) (lf 53332690001951)) (lf 3260743)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1103492971191943216) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 8191237165519779430438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 100064886964278) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 8412580091001303466042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383245) (lf 891813890416492552) (lf 5436383245) (lf 5436383245)) (lf 16577781943)) (node (node (lf 1302667) (lf 109961632350236) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 1035953265466703958) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 7305793435686459179020) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 10134659209) (lf 139646433148968) (lf 10134659209) (lf 10134659209)) (node (lf 12953559197) (lf 1103473178237517846) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 7231871364596804927524) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 12953313437) (lf 126457259802696) (lf 12953313437) (lf 12953313437)) (node (lf 6778691653) (lf 1103512763341062206) (lf 6778691653) (lf 6778691653)) (node (lf 1941733) (lf 936849889374634032) (lf 1941733) (lf 1941733)) (lf 102263909990407))) (node (node (node (lf 319495) (lf 1008911878707740736) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 9150539929242110165056) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 8781541966586139164680) (lf 14027448519) (lf 14027448519)) (lf 1941693)) (node (node (lf 5436219409) (lf 9150611967044938924060) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 1103463281693196296) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900403601495457864) (lf 891813891221798932) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3309863)) (node (node (lf 1777849) (lf 125355869110316) (lf 1777849) (lf 1777849)) (node (lf 140200686117023) (lf 1103473179177041956) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 936849888569327652) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 2885984291) (lf 17046683734) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1103512764549021776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958097) (lf 909834889216999492) (lf 1958097) (lf 1958097)) (lf 100059182333963)))) (node (node (node (node (lf 286731) (lf 1008900883859898412) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 8486340043499488362550) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039078920) (lf 6124994647185017716744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023635) (lf 7674737351848366751806) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 109958277021768) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 6124994649384040972300) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 12013723795) (lf 17046683688) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1103475376589717516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060556353690) (lf 828755799991205910) (lf 122060556353690) (lf 122060556353690)) (lf 3391803)) (node (node (lf 10537361549) (lf 109963377180726) (lf 10537361549) (lf 10537361549)) (node (lf 12953575613) (lf 1103496269055787046) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012120989734) (lf 882806693175001126) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391859))) (node (node (node (lf 1597579) (lf 15435874315) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1116992771199778870) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495625) (lf 828753600028393480) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 8191327260602071187536) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1035953267681312868) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 8486511196778003169364) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 828755799320117260) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 1237015) (lf 1117002666804314152) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1103472078591655956) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321423) (lf 828752501724708890) (lf 15101321423) (lf 15101321423)) (lf 3424585)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 134702926594110) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 7969930279830390702118) (lf 2040039) (lf 2040039)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1116992772206690358) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 9371846811632964010042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 999900281473581064) (lf 1695823) (lf 1695823)) (lf 206716307161204)) (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 136347495776342) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 7305586274501646270484) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 1777815) (lf 1117018059967332392) (lf 1777815) (lf 1777815)) (node (lf 35738356244535) (lf 1103490770423824406) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 7305676355290286866468) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 1286289) (lf 14227783764) (lf 1286289) (lf 1286289)) (node (lf 125908377182341) (lf 1103500669115629636) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 7305793455477668479024) (lf 69826438324327) (lf 69826438324327)) (lf 10470088732))) (node (node (node (lf 1368199) (lf 109960223178824) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1116998268757917760) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 8781623031379431981064) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 14026940557) (lf 94563771711528) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 1103473177297993736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 8191237155624174780436) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 139649520484396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 1103486373316771876) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603345245797105732) (lf 7305793448880598712356) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3506533)) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941681) (lf 1071964475802632260) (lf 1941681) (lf 1941681)) (lf 116557292929064)))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 864791189785149494) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 7305586267904576503816) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 7674737355146901635140) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 123154631229526) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 9150593976835685220424) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674521151578461880332) (lf 14295916691) (lf 14295916691)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 1116992771199516712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 134702523580428) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 936849887629803542) (lf 1843421) (lf 1843421)) (lf 3408193)) (node (node (lf 10537312397) (lf 125356540198966) (lf 10537312397) (lf 10537312397)) (node (lf 106115557171377) (lf 1103478677137915946) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 972878685722574886) (lf 16040911015) (lf 16040911015)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9150611981338590085174) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 8191102041038283653128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986798679)) (node (node (lf 385055) (lf 136348770959466) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 9150611997831264501844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 828759097855049740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 10256777031044682629126) (lf 1035944469373550632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 1103486372243030036) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 828755800259641370) (lf 140202833862815) (lf 140202833862815)) (lf 3293515)) (node (node (lf 1826975) (lf 126456722931776) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 134703731900490) (lf 14161633475) (lf 14161633475)) (node (lf 1876169) (lf 828759099868315690) (lf 1876169) (lf 1876169)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 954865384644313146) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 9371981919621785370682) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 7674701293364533772296) (lf 7449747535) (lf 7449747535)) (lf 16712130745)) (node (node (lf 1695919) (lf 139648446742556) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 9150621011627589025888) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 828753600833699860) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 1220745) (lf 139646433312808) (lf 1220745) (lf 1220745)) (node (lf 34638576148527) (lf 1103503964563554326) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305041) (lf 7231916400593078714404) (lf 15101305041) (lf 15101305041)) (lf 3244383)) (node (node (lf 15100780689) (lf 14227947604) (lf 15100780689) (lf 15100780689)) (node (lf 8412670170696942895236) (lf 1103500669249847366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503584176538181550126) (lf 7969930285327948841008) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954848892238331932))) (node (node (node (lf 40134926016521) (lf 1026930675263766600) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 6124985642184786214924) (lf 16040845519) (lf 16040845519)) (lf 140204310388959)) (node (node (lf 1450129) (lf 94565113888808) (lf 1450129) (lf 1450129)) (node (lf 105015777091735) (lf 1103490769484300296) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 7674755343157132083220) (lf 16711885001) (lf 16711885001)) (lf 3457325)) (node (node (lf 10537361555) (lf 8265042159511796252716) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588751548574) (lf 1103496268921569316) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789637) (lf 7969885242734605287460) (lf 15369789637) (lf 15369789637)) (lf 3424615)) (node (node (lf 15235080355) (lf 136354743648356) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 958515) (lf 1071965575314260038) (lf 958515) (lf 958515)) (lf 125353386082344)))) (node (node (node (node (lf 1204357) (lf 13422878792) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7822320307239519846454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 6272631650169745866760) (lf 14564270279) (lf 14564270279)) (node (lf 958549) (lf 7969930296323065118788) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 136348770959446) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1117002666804592712) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 7305649320498383061004) (lf 48933972254741) (lf 48933972254741)) (lf 3178761)) (node (node (lf 1243008891726479364) (lf 1144016568389681192) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 1103492968776024076) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 7453367393773962166294) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 121506572181645) (lf 139650191573046) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118384) (lf 1103512761998884906) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 7674701309857208188966) (lf 127008828350631) (lf 127008828350631)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 837769595577647158) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732491784) (lf 9372062982216054931510) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 113263322349706) (lf 7305703361494888349704) (lf 113263322349706) (lf 113263322349706)) (lf 16712130791)) (node (node (lf 1187975) (lf 1116978477548240924) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 9372062998708729348180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 891813890684928012) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 10671546515) (lf 125351037157416) (lf 10671546515) (lf 10671546515)) (node (lf 12953559227) (lf 1103496267847827476) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 7969885237237047148570) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 6778560579) (lf 134705074077790) (lf 6778560579) (lf 6778560579)) (node (lf 1630363545429098570) (lf 855785096081817648) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 1035930178205564986) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 8265042170506912530496) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 7969876220142187741192) (lf 6375989319) (lf 6375989319)) (lf 2007277)) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 9372063007504822370404) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7674593213570546450452) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 14563844233) (lf 109962706092076) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405495) (lf 1103489671180615706) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 855785095276511268) (lf 6913040483) (lf 6913040483)) (lf 3440993)) (node (node (lf 1843393) (lf 15301640278) (lf 1843393) (lf 1843393)) (node (lf 56630687899719) (lf 1103500669518282826) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452495) (lf 936853188446388286) (lf 140203773452495) (lf 140203773452495)) (lf 1116978478823964700))) (node (node (node (lf 9740205152083120300038) (lf 1144024265575612488) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 954873077937373256) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 7010429357724455305228) (lf 6510223433) (lf 6510223433)) (lf 140204243271870)) (node (node (lf 1543675923) (lf 13422362664) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1103503963624030216) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967087259) (lf 6493992586751244533782) (lf 14967087259) (lf 14967087259)) (lf 3244337)) (node (node (lf 6862900449933387776138) (lf 9150539918246993887276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1103475378334548006) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 828755801064947750) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 828743704423596040) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 1071971072872398928) (lf 811091) (lf 811091)) (lf 136348502523944))))) (node (node (node (node (node (lf 286725) (lf 900814492802809900) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 7822257256844736544822) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 8191020976244990836744) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 7674728344649111994430) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 1035944471588290644) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 9150539933640156676168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399313) (lf 7969660049559096819724) (lf 14027399313) (lf 14027399313)) (lf 3195139)) (node (node (lf 12013707411) (lf 15435874344) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1103466580496564236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966939803) (lf 7674593214670058078230) (lf 14966939803) (lf 14966939803)) (lf 3473719)) (node (node (lf 1279038238836817932) (lf 1116987273641803820) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 21475369008) (lf 1103489671985922086) (lf 21475369008) (lf 21475369008)) (node (lf 13208400242012121219142) (lf 7305703377987562766374) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935))) (node (node (node (lf 1597575) (lf 15301927012) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 9150539923744552026166) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 7674584199774221926408) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 8781587036667273412678) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 1117015861950873696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 116555346788436) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 7010510422517748121612) (lf 121510330785989) (lf 121510330785989)) (lf 3326217)) (node (node (lf 14295408773) (lf 1026930672914726952) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559963) (lf 1103512759985618956) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 7674755344256643710998) (lf 69825498701855) (lf 69825498701855)) (lf 3293511)) (node (node (lf 6375596059) (lf 12483117114) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1103496269726875696) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 7674737338654227218470) (lf 1892581) (lf 1892581)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 1008906381149601846) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664867) (lf 8486367067296275890234) (lf 96218878664867) (lf 96218878664867)) (node (lf 182524299526212) (lf 909828288926007304) (lf 182524299526212) (lf 182524299526212)) (lf 1144050661371723958)) (node (node (lf 1433739) (lf 116558702215196) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 1117018059967332438) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 7969876222341210996748) (lf 65426780905495) (lf 65426780905495)) (lf 3326231)) (node (node (lf 12416376981) (lf 1035951066443415592) (lf 12416376981) (lf 12416376981)) (node (lf 12684992669) (lf 1103478675795738646) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 7305658340891777351716) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391829)) (node (node (lf 15100797085) (lf 13422641224) (lf 15100797085) (lf 15100797085)) (node (lf 125907571876035) (lf 1103490773510832196) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941677) (lf 972878686393663536) (lf 1941677) (lf 1941677)) (lf 109960223064075))) (node (node (node (lf 581639) (lf 1116998269764829248) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9371900858127027437632) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 7969930263337716285448) (lf 14966989007) (lf 14966989007)) (lf 1810621)) (node (node (lf 9731940489) (lf 1116978477548781596) (lf 9731940489) (lf 9731940489)) (node (lf 11437260579116744491030) (lf 1103464381204840456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900407449987498056) (lf 936849887495585812) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326247)) (node (node (lf 14564139145) (lf 126455380754476) (lf 14564139145) (lf 14564139145)) (node (lf 140200551866551) (lf 1103475378200330276) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007331) (lf 972878685588357156) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1103503968992739416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958065) (lf 936856486981271620) (lf 1958065) (lf 1958065)) (lf 102263909990440)))) (node (node (node (node (lf 548875) (lf 1116987274648551468) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 9150422830154240180278) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912455614661) (lf 6493929528659879837704) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 7969885257028256448574) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 1144030862645379156) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1117002666804428872) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 6272568601973985820684) (lf 5839167571) (lf 5839167571)) (lf 3285391)) (node (node (lf 14161207443) (lf 837769590141796392) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 792710508083281932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060556288154) (lf 7969786155846221561878) (lf 122060556288154) (lf 122060556288154)) (lf 3309887)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (node (lf 106115691389105) (lf 1103500667102363686) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007367) (lf 891813892429758502) (lf 15504007367) (lf 15504007367)) (lf 3506547))) (node (node (node (lf 1335443) (lf 1106026) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1144014369366655030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564335817) (lf 7305658325498614562824) (lf 14564335817) (lf 14564335817)) (node (lf 8523800679) (lf 8781623070961850581072) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 1117018061242564708) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1008922871877861460) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 7010528436916257636364) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 47832446984211) (lf 116554004594728) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911276699) (lf 1103473178103300116) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114603743) (lf 828753601236353050) (lf 17114603743) (lf 17114603743)) (lf 3490121)) (node (node (lf 1302683) (lf 12885606464) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 134703329247300) (lf 13624729795) (lf 13624729795)) (node (lf 1892553) (lf 8191291208715307974694) (lf 1892553) (lf 1892553)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 9371900854828492554298) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (lf 1693419988264583256)) (node (node (lf 1695879) (lf 126454307012636) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 139646433312854) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 7969669061156398088212) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 12416376969) (lf 1117019159478976552) (lf 12416376969) (lf 12416376969)) (node (lf 69823350956091) (lf 1103492969447112726) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321433) (lf 7674611236765148987428) (lf 15101321433) (lf 15101321433)) (lf 3359063)) (node (node (lf 1581213) (lf 123159530176596) (lf 1581213) (lf 1581213)) (node (lf 1026937276696404162) (lf 1103512763743715396) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826438291503) (lf 7969876242132420296752) (lf 69826438291503) (lf 69826438291503)) (lf 10470121500))) (node (node (node (lf 1630343) (lf 109960491614280) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1144019866924793920) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 5534689831825006821388) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640414)) (node (node (lf 1187977) (lf 1008900880973791272) (lf 1187977) (lf 1187977)) (node (lf 105015777091763) (lf 1103478674856214536) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 7674737328758622568468) (lf 16711885013) (lf 16711885013)) (lf 3260715)) (node (node (lf 10404098780955983101962) (lf 819749695953223724) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 1103489671851704356) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603345245797105700) (lf 7674728330355460833316) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3539301)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 6051162634893771505672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906513073) (lf 936857586492899398) (lf 15906513073) (lf 15906513073)) (lf 116553870016523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483354682) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 8412580088802280210486) (lf 56628540137507) (lf 56628540137507)) (node (lf 119311039013063) (lf 7674521149379438624776) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108019663920054450) (lf 7969885260326791331908) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 24740957921293) (lf 126452897726550) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243499) (lf 9150611991234194735176) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 6125057699778824273932) (lf 1728707) (lf 1728707)) (lf 3449251)) (node (node (lf 1220629) (lf 1144014369366392872) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1103489670241091596) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 972878684648833046) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 12684861581) (lf 126456051843126) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 134702523826218) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 999900283486847014) (lf 16577781927) (lf 16577781927)) (lf 3424633))) (node (node (node (lf 1089541) (lf 16643981323) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 9371972910223507357750) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 6494019600652427411464) (lf 1663051) (lf 1663051)) (lf 7986798647)) (node (node (lf 647199) (lf 139647305891946) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9150621005030519259220) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7969786150348663422988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 10256777044238822162438) (lf 1117009263874179112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855787295844155546) (lf 1103489670777962516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587343) (lf 891813891624452122) (lf 17114587343) (lf 17114587343)) (lf 3342667)) (node (node (lf 10671579287) (lf 12885770304) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 114361558278224) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 7969786166841337839658) (lf 2040009) (lf 2040009)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 102263641784378) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 9372062984415078187066) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7969849198544423469064) (lf 5302214727) (lf 5302214727)) (lf 16711884985)) (node (node (lf 7600842271574581133446) (lf 9150485866255372320796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 9150621013826612281444) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 7231871355800711905300) (lf 66526963769431) (lf 66526963769431)) (lf 3490077)) (node (node (lf 1515669) (lf 1144050653250650152) (lf 1515669) (lf 1515669)) (node (lf 34638576148511) (lf 1103512760656707606) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272273) (lf 7305703376888051138596) (lf 15101272273) (lf 15101272273)) (lf 3318163)) (node (node (lf 15101075613) (lf 136353669906516) (lf 15101075613) (lf 15101075613)) (node (lf 1026937276495052932) (lf 1103503967784779846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 8191327243009885143088) (lf 17114718439) (lf 17114718439)) (lf 85771235803164))) (node (node (node (lf 9740061023700435124228) (lf 1035937874518523976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 9371972915721065496640) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 6272559594774731063308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204310257855)) (node (node (lf 1712273) (lf 1116987273641295912) (lf 1712273) (lf 1712273)) (node (lf 135802505339063) (lf 1103492968507588616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454554312) (lf 7969930269934786052116) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522861)) (node (node (lf 12550643867) (lf 9150485875051465343020) (lf 12550643867) (lf 12550643867)) (node (lf 9371810785588751483038) (lf 1103500666968145956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789605) (lf 7969930278730879074340) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 12013887651) (lf 139653278580836) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 828739306377019400) (lf 44535120453701) (lf 44535120453701)) (node (lf 974947) (lf 936859785516154954) (lf 974947) (lf 974947)) (lf 126452897726504)))) (node (node (node (node (lf 1335429) (lf 13422911560) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9150485880549023481910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 6493992579054663139336) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 8191327254005001420868) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 139647037456470) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 9372062992111659581512) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623812) (lf 7969732107153134878732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 1116998268757737512) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 936825696159399948) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7674728322658879438870) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 105565599039546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 134702523875376) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 7305793449980110340134) (lf 135805726941383) (lf 135805726941383)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 7379562422871689527354) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 7969786148149640167432) (lf 5436432453) (lf 5436432453)) (lf 16712130743)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1026943867054456918) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 909828289194442764) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 12282159251) (lf 126450683002920) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 1103500665894404116) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 7969930273233320935450) (lf 53332690018385) (lf 53332690018385)) (lf 3178833)) (node (node (lf 14966579351) (lf 13422477384) (lf 14966579351) (lf 14966579351)) (node (lf 5704851525) (lf 134706147819630) (lf 5704851525) (lf 5704851525)) (node (lf 1630363545429098538) (lf 882806693846089776) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9150485886046581620800) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7674737322161552801800) (lf 7449731143) (lf 7449731143)) (lf 2007261)) (node (node (lf 5435957261) (lf 1008892084881113116) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 1117019159479009382) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 7969741118750436147220) (lf 66526426865737) (lf 66526426865737)) (lf 3211559)) (node (node (lf 14564139157) (lf 116559775957036) (lf 14564139157) (lf 14564139157)) (node (lf 140200686117051) (lf 1103490770692259866) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181475939) (lf 882806693040783396) (lf 7181475939) (lf 7181475939)) (lf 3490145)) (node (node (lf 1008911880251736208) (lf 15435874390) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630687883331) (lf 1103512764146368586) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773452463) (lf 972881985465417790) (lf 140203773452463) (lf 140203773452463)) (lf 94567328481320))) (node (node (node (lf 9731907717) (lf 116557292945492) (lf 9731907717) (lf 9731907717)) (node (lf 6936768500368374268044) (lf 8265096218100487585864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 7231790286609372577804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140204243140798)) (node (node (lf 1812111379) (lf 14227767336) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1103512759717183496) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832787659) (lf 828752501456273430) (lf 14832787659) (lf 14832787659)) (lf 3309873)) (node (node (lf 1286173) (lf 1026915279752052780) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 1103478676869480486) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 7231889380094826070054) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 55528357437477) (lf 16643981418) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 7231790284410349322248) (lf 44535120453641) (lf 44535120453641)) (node (lf 811059) (lf 999917876880851032) (lf 811059) (lf 811059)) (lf 136348770959400))))))
set_option maxRecDepth 524288 in
private def p30200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaf278dc1a500ca0b8c78d40a1811a03a405043f380de0fca7bcc54f0ddf06d429d46cf8dde1b3a387c7570e1d1cde38887368d931e843644f7780620f5a7bac08f03763d727b9c5b706353dc60f482b11eaf01b47ab4f6f8362035a7b6c03307ad3dae0f4820c9ed304fc08a4e3f812238fa7b3c2ad0bc13d96034804d01011ace23385f281731acc05c4f63829e0c427b0c42101013d7e07c846501ad3d7607c8f5b88ce035a7acc25705793d5e2ca822a9eab03d406b4f538e3e1a72348c06101161a4479c4f518d961c8279bc06d08323cda7a7c3a51e5d1b7636e80b89d770a5475d4f4d81f23d227a5c7210e671e8c3994f4981220a8406b4f478592035a772c0b91dca04d2725ce4b08fd3d1603682a301ad3d060d280871e813cce0308f329e870b8c3724f4182023cfe1718efc9e7b0c440a583088d6b02e435a87570f0e175279cc44f00c20e9479c4f3b80c23ce61ff83e48d6302e435886a100f53cde2cc83f09e6b155c2454f33801201e235bc6b701713cc62d3820c9e5f16ec21c468b80c21a2a356c6ad01713af675e821c8f1b1ea43c68600921f0d3c4874f2d8a7a11fa795c061046a00f403b4eed8d421bf2763c66d0ba91b960308eed0eae1b9410d8011000e3b1a776c0610d4a1b1477646dd8dba0882794c25705993c9e36086cc9d9b005c05c8ecd0d0d1bc63ab86f09da302447684f2583d60a12394c7110e513c8e029826f03d6081a357c6af01713b3e18f80b91d9e05b2790cf11070d3c7e07582cc8d8707a43614f0180ae3c0278ec06101b6026c03c86a10d553c6e080813284870c7c1214eb380da3aca78cc2a506ed3c5e04482429e1318647844f1585720e1a386c7a90e191bbe3c286ee87d701bc23283a707d53c4e075827505993c463cb87169e1f0a8c1144f0d8c9a3c2e32d87950f521e9a75bc0b91d6e01e2759c2a31d653c26313864c8f2f1e643cb4f078d6a02e23a3c7a90e8d3c1631885230ce53a6e0dc837a86470b441ac83228f671ed43d98e9a8d771aec3d1869e9e0711a406b4f0183d2081a376c0b91d9a1bb2375c7a10dd53bfe0f3858504451b863c886e08d431e443504ef980ca08dc77c4efd80c602e4772813a8e171ed43854efb81a60dea051c08d01453be601d80768d531e8c35446f98df20af2778c69b0ce53b8e30c869b1d353b7e3d186ec8dbb3b8c370469380ca3bc2348c72901721a4c35b46858dba1b9434286910d3a1c9c76f47238d6202e2345c0b90d5a1ac4342868b0d3a1c8c76fcedf00f53bde1d080b907ca1ac477ac7910e453bce37287570e4d3bc60f3821c9ddf0e9426283e89ddb01dc00281329dd7013472a4ee981ee17ca773c09308c6035a347c68f01711b063c886c09dcb1b04771c7910d611a3e34786b29dc302e435a82bf0dff1a4437f4edf80120f9276ec5cd12cd1af63d086bc9db716bc0404ed980ee02e475bceb70d391b0e157806d05e608a2347c68f0d8604ca76bc08d01413b0e76186dc9dab068c0994ed38f421b72365c7a30d953b460f582548e3f1e8438f4ecf8d963b363d186ae9d970e4c1bb4ec9817e0b32371c6c30f0a1b8a763c13300ee3b1635e8ec38f421a72760c7a30d75083e048820e9d7f1a44372477b8f521dea75ec6e501721a4435a420f85560942104c209003e083a75dc1e704353ae615d86f981721be475bc7a10d593ad603682af1d6707a41144eb180da0abc0f4822a9d5f189c3388e399c72192a756c06f074e0fba755c0210066081a723c04f1c8d3aa631787a58ce21a6e3d9869b06eb1e9432d437386ea03441b94ea781a60dda384c5d70cf91a6634c87089d4b07cc0fa86169d4708546844ea18c7613bc30f83190cb13a7e314864a9d37189c33946958c32193e74d87a70d2a1e543274e9d8eba1a5e34b87970c953a6e30c865a9d330adc1bf4e9781ee077a74ac63507ba1322749c63f1d23187c18b86589d13196c2a28e890f4d0c5631f861f062a1962747c71907013a360f5805304153a2e31986728e031ed43804e898f521d6a743c7970d2e1d742a14e8588fa15023a4c7990e913a0e31d867c9d0303d4166474589921d143a7c7b50e9d39fe19a833705b6093a2b4c5690c2d0b2e16582c501ad39f62f186688ad300bc01885689cf70d14334424d8556093273cc2a9049d39de3258e758a821e5c3cc875c9ce71874268848f093d39c6663825f1b9d07b60f681eb067139be19a8339012207ac155824e84db07ac136824c9cdb0d7c19a4e6b857a1b743d086f89cd30cfc19c4e67868619a2732c06f07d500060048005000211441fe84bf07c604d4731c7251cc31e143614e5f8192033c01a45738c3615cc72ec65b0ed21e643d541ef83da07bc30b4e5b80de11ac1f54e5988ea035a72bc0bd0196077a72ac06908620202729c61f0c761962728c0d103bd393e03480f101013936034842d0101392e38f87a10e7d39262aa86689c8f01a4079842701013916034846508360fb2721c46508360faa720c65b06fe1e9c3d487149c7f0ab41284e3d8c3219342b78e3b8f2a1d9e3d487668deb196c37a878b0f5938e63c98e378f6a1eca71ac6190c5a193a24ac493092a00d2718c1f1055208c2534c4d508fa38c252dca5b09ae136452e4a5b94b613845344e3394da29cc26a8a5e8477085411d464b8c32192a718c3dd0815) (ReplayFast.packedGroup 6 0x41d602d90738afa0832838c05b006941be0f2825d1e2d41b614681e504b209120dbc1b70216050282dc46b20b541ae0dc833105560dc2834c331049909e613c80eb0145419e10a8d8aa0cb15742b750638ee21d923dec75f0f79418628d84b0a0bf04140be505d892212c282dc3af07d941662b690578ed21df282ac5c50cd1414e30f83d9868e171c33443cf879e00841ec505180b60f62827c74d0f55413628b84910965412e3a387670ada17f424f5049892212da823c7970c321a322e0c3750ef21702822c78f0efe170a821c519207941063a38523207f1d6c2a0503d82ee143281dc6270c9540e61558376a06f15942b18034a06b124428550338c1a142a7a3c2c31e8d40c619f8668a05f176c2ec81d4a05b176c06b502b9e220e020eac1d5038e035a814c6d90309409e09284b2a04b134c325502389a6193a810c77f0f1d407e16385f2a03b186c1ba501b8116022480b46d58d2e1b5280cc6770669405e2af85c29d370aac1988e9aa02b01943938ef51d7e1c8c006821ca027022c22d86aca023023407480d6a01f0074103500d874e1044732500b80aa3b5a804c0570419401e1f28f5300f540160da80f71eb5400e03184c50f32398c09d50018c4208327ffc03f07f60f947a980789ffb373c6e884071b99373e1fd84011b9d3fee0788e4d809e39327fcc1a905c604ca7fbc105035e062c0be4ff582fa044c2854ff3809a10cc0404ff18d3a01ea7f7c0550145167e233853a8b37166c2cf86169fdb08d475d4feb84ee19a27f4c51f0cd10ece1d983b10c2d3b3e04482971d9d3f9e761821c9e370b8c78d86e304353f960cc8ed687330e643344fe388ca0fb27f0c4bd02693f7e2ec867a9fb30a9407a8fd883db07b41064fdd83660dc27edc1e31e563b0c10d4fd987260b327ebc06b037a035a1cac3950cd13f562048fd380f21a9c3a1847e9fa317b43344fcf86ee0de41a08fc29f9b0a9c1664f6f80d63dba2f7c5ef0cd13f2e06a848a9f9307041b84fc780a23b5a7e0c0eb00a63f027e2c31f034a05b27e1c2d506713d7615281c11eb93f0613a80a29cb3070472c4fbf87420f8a7dec10302813eee23883f29cb30acc72c4fb988e20fc27dbc3a71f6b11c47324fb383a20d247244fb18f1e1cec2244e5581e639527d7c4191cc93eb62328e649f57164c1f94017826a398400b4fa9832e06647d24fa788ca122a7d2c5eb0cd1066e0cd866884fb09f413d8668833b03b40ce8ed69f4719e42f04fa1874e39927cfc3a707a13e7601983d29f37187c3344f99898a04ea7cbc49d023d3e2e7c583709f2b0e9c1f94f93804a081a7c8c31d06e13e3e2c083f29f1b014c76b4f8b856619ea7c4c3a107c93e1e23283f28507012476b427f8506199413f4f85874e104c1ea4f83832e027a7c0c67905660de27b0ce5d0ae13d7e0248f4f81d2028a7a0c57d07a93cee02980ed1dad3cbe18e837d06e11aae04d86ab0d4201da78ec0ed01453bfe1d383d49de701440534eef8cb63b6e38d83809d8f065c0cc8668875b0eb41d586169d7b014c75e40a180a6028275ec27d01451a6e34d866e9c671eac3af854094b703dc24547b580a206540504307860e183c18747b19de60f923d7c4611d8d1eb60328ebc8dbb019436e469188ae1a42342c0670d09090e04482428f53022c79747a781163d3a3d1c29b1e811e860338efe8f3311647774791810a3c723c5ca5b1c651e260348eda8f0f01bc7b0478580de3d7a3c0c4511e7501ee030807a80ef018403b407980c201e203ec06100f915c630d857082db021c0b6421b80ca086a122c089048905be043816e82e3021c0b843e580ce0f9204dc08501350f8e03383e287d3019c1f443e780ce0f9a10fc065043d088e0328222843b019410e422180ca088209dc063027504d60318134826f018c09b413980c604e2099c0630265128e30e84a2894318742504439811610e2326c6190c99194630c8650893f187424f456d8c3615b22b7c61b0add1dd63cc87748e5b1e6439647058f321c123b4c7990ed11d863d487a68da71ea436946898f221a22356c7a10d591a0e3d086828e631e843c0471d8f421cc238dc71d0e351bde38e86f68dd31c7437446d98e3a1b623afc7610ebd1d363b0874c8e7b1d8439e472f8ec21cba36bc7610dad1dfe3c5877e8eef1e2c3bb473b8f161cea3b5c78b0ed51de63da87788ee31ed43b847118e221e223acc7110eb11d0e38887428eaf1d5c3c347538f0a1d4a343c7a30d0d1b6e3d186da8cb71ec432d47ab8f5e196a3d3c7a70cb51e3e3d6865a8d1b1eac32d46018f1e180200bc68d002d1a2634480168d0f1a1c00b46838d06005a1adc31f034a0a5c1ad4ebb80ca3aea76ac10100c63b5279bc4651e6d3c3e0368f0e9cf3024473c424d81220932136c09104d9390e0378e42814f0234053422980da08a221ec093087908c60368230845b01b4116422b80da08aa117c06d045d09560488254849f0244127425181220942129c09104a512ce31184b287db01bc1f6414180d6050204fc08d013d029604680a48aff18842bf44b98c4612e225ac623096912c631184b0896f188c25b408180d2020232cc61f0cb105f6047817c87df01bc1f743f180de0fc272dc3af1cb5393e0268e4e9dd703cc7754e3180da38c27bfc56307713be60708ef89efb0d0c1404f7b8466)) (q (ReplayFast.packedGroup 6 0x439e0368069185a360c11c8d42a1cb08dc11a8d52a1bf1fa43fac83f0fdb085443b42cf8c76133427a84ef0cae0b3c86f430f8fe20f743f442cfa1ca18ec2d685b30fda438c013801907aa01a43fa82cf10ee221c45683c3188608d46af42cf804e00641ea8215061e0b3a3fac06f00d2311411a8d60861f1614037806d00d601a43ee83dd0cf20c3c42147ed804e00641ea806f0fe21fa43f687f70fea0f741e18de2a07f01bc0348c45046e3702167c06d00d621b4435887110ee21d431a861d091e08542ae883f061a0b3c3c6903ea1cb01bc0368069004e00646c78d93185a17c42d98d8307aa363487183fb1a8608e43f450e38032009410650e18b66083286fc67b0bca37ea86ec06d00d60d8418350db819e02f424550c58cc2431286cc28f0f591a16342821ca1af184430a81faa1a30cfc19a50cd87420fe41f150c783c642f614e821ca10f397c1f6504f88e60fb2811c599214d3e8e06180c11f453f9e321867c9eef018c0d58f069b7703a40c6809e9a6b0edc30b4d2d852a088a68fc10f028134360c8905e99ff039c0404cad995a1b9a658c2450de632b638885d0991f323c2e84c95a05619420c9c19320bd324630b88b788de0edc21e48af886e143a452c78f0efe16f244cc82703fe1f82448c06d045600ac06b48898f2a1d9c2b648738bc63a0a437c33d0cd121762eb885b8c8219ea429c3c31097157c2b648458c860d8433f4841878215b241ec1b320fd20362ae856d088e1cf43b6444b8f1e1cec225480b803a3dda402c3510701200e275904c8fcf015405347dd9bda313c1fd8df48faf30b46c683fb1b1d1f4e6be8d910b7636623e7c81901051f16277865884273f9c03d40978c32138432740838f9e025c402883d218e031c05d808d003600ac11487e70fa6084c10a885d0f12169c42d820b03fe308464d80db19fe023c69680931ac621743e2883d018e031404182e31aba0dec0d1866b0bae32846b447d3900a024c046801b012200ac6be8ca51b22096c12e8d831a8617c4105857d1b26151621f8d8c89971d3c26540978a8a025c3e785150126023c3e940978a8a075c04b87cf10221f7404c87d7048222d23ebc08d012232b22a2d0cb0a891c2632087088a8b025c2a287cf0fae16d4401480984be32b2401c7ff111a2044016801b005622bc1eb820b078a07fc6af47d7911a22a406480bb005a006c401887a8a8b073c86585450fae15143e7808d005a006c40588810b6e21bc04c83bf07a232ea3ecc7d9192a10fc64847d98882110c68f4545839e15123eac61d077e42d22a2d0cb011a00b400d80910b6e0f443ea8873101a1f6444283bf0132151465847d58f9e211432c84cd21961f54404861d091e1eac3a6849f077e13d440347d58f9e211432c90cb011a024442087d5111202641208cac908318748278840908b03240628093011e183431d853b0a25210624784cf093e13d41df881e902b42042a1480389160f4423e83bf1bcd1f4e288860d0e1713cc32c40978c32025c8658841108a0d5e3159022812f432c40180970fa618641ab8815110a0b443858359219a224240ac1dd0c321d843ca862d204a22521abc097114a1f4c049808f219a143c45b90bd06ad1f4e4018097039e14543e787d9013202340488815195917ee3a6849e8a8b09044524097812e432c0e785450c5a186486887d48a8b073c3e940978bf6025c865884086af14847714097a18e1f3c401862d0c32024c04680830122023c3d587610ebe1e5432584d711320b44120870b1a6a34346568dbb06ae0d5404b909d089e11642a245fb9006137430c908710960dd43b082410ef21e5432585f70c4a17ec31385bf0e16214c2e5834b0cf9200e40190cb101218b486981dd1019435628a90cca1a71864868c4dd0c9d1f3e18c88390f9e206440190c38c5a42de30c8f0c995f023400d80910056083414348198686023404882c721851f3e3e788189943116c35a4c8f8eae3c1a40ac2410c32212c31685170a2a42dc32747cfa18e073c1c880c7005608a43e7881521a2023404880991942323c1718caea1a3090441950cf8abe15ba866c093011e14bc28750cb8126023c28b84910a21432600d802b040d431e0628029028143168008286a187171c14250c18f1e1dac2b650bf8efe16fa85ec84b06b222da85dc2872173006c015820ca04340842df50b79112137445250b5a09e127a859c2a903e208aa858c2a3214d42be49983c1124513262fb85fd09913aa62e68ea88e1709041ba870b064142b60fb81f90c2d42ae30b81f9067142a6044828d1e0d429e0f4822aa14b3c741a38ed69e97115c1d283e91e9610e2851c06503c61a0a850c0f507360b3284fc58507cd42760808ee49a67022c22c86ac9a6334cc2218d309ab303840718d58a13706e4198817ca13303d484bc1b301ad425607a9093836a035a848c47307e1423e6e08ddb03660a941c983708f671ecc3c9508d9c7619322b8c55f0ae1422e83f80d7011e0ce2844c441087e31fa843c619210b3c2c71a42ed81ee03a464242e785ce17ec17650838e221bca0b6c1a3020205b2840c75f0f553e5e0228f968ba716ec2e9507f81220aac06b46bb880e127435d8078a0fb03f40808c708d771aec08f507b8b8e028a83cc54b0332077a83bc6870d3d3b960318ee49e4f068c0b68f270269) (ReplayFast.packedGroup 6 0x8d43f94ced87ea301c1fd840107fe33b42a8854f19ed33b667c8ced19d3009c00c84eb07a1300e60283fd1805301e0348c0700d62fe45fe87c702ca30141fe84bf1806154444948a18776156c2ba856d11411f1e1fa80cf017a01a429e847d19d21f1c2458c02a0ab1c9477a8e610e46002c09a47c78a7a1f1a7ffc2150ff938be335853a9c07122c63347c787ea033c05e8ce9091611f409780691c061f1c6334e0380d211f46e9c15f189133a67018dd302be33a26e9c47d1ba610046d98e2e9e8315742b64e9385363d0a717cdd308020fec701847d025e01b40128f41116238bc7ff8e93201315f48044fff9c3a17947104f4180da00942d390091d271ff4747ce8f046a08e46d685f11b113a3e6a48d77046e17c46ad4e2f88020fd406780bd00da16142458dac9ba704bc3e3847d025e01bc0368e231b5217c46e882371ba538962458e229c0711f41fa80cf017a01bc701848b19dd380e23e83f507f6100486d8ceb1c0638948718cd29c4b01b466e8235025e374a701c06d19ba04bc2be8cd3046a374e3fe8db39cea19426bdc0391db133a623e83f5019e02f4674848b19cd33a60ac847d07ea033c05e8ce9025e1f1a674c48b1bf122666f7887587f6379a438c2371b7d21ae01380191e81217e87290e6909312b427b47f78afa438a3fac62120a91f263e086ac8f8f138426a889a842f009c00c82168c03129427b45a9819e009c21e447b834642721efc06d00d230cc0358c190c8619d4320867721fe11ec62b42178af20f4a098c7c91dc904be10b81310cae04bc27783f500de01a4013801907be212462243df87ea01a4013801907fe0fdc3fb42d38fc63112097c1310b5222642db886d0c7213bc435848f0c3a1334438865719d21f1c10b806f00da01ac034805f004e00643f485ad0b661fd443a83d5042a15746c78c2d1a0a36341ef80e3025e180401f82d320ee01e22d4c5b700d604c432b806d060e0d2c2d484cd10be21c46748e8e9a8f0054003900699d31d7c2a145a9863204c427785a8913313d441f47f589ea21da2d4c7f5026213d410b806f004e006444c85a907aa1f8c40e489982621fd467484f5042e01bc6a388991be5351e06780cb00de009c00c853b21ba16cc1ea87e321bd33a609884f5042e01bc0368d8f11330ffc40e484987fe10142d983d51bc51fd609884f5103a01a401380190fea1fde6a38c428feb085c037806907ee31123f6c06f0fda0ffc2028ce88fdb01bc0348c0107ee2ffa3f1c3ff080a378a23dc2e310910b3e10685c90cd104c63f6821700de01a43fa8e03062e0b3c3f887e30b6604c42db910518c104c607187f10fe61f04037806d00d6017c00c8025041a22642db87e908f60ffc69185ad02621fdc6d482199e561a7410c86ac9863123c24f489980de35d41ff9100859f01bc0368019004a226416783ff1b5216cc11a820d1ae90b3e0368069186616b416748998b6e20723fac7ed042e01bc0368069003200946358db11c520ffc880823521c235ea3f6c7f51d2616dc44c821700de01a401380190b661fb41fe840908060f4c62c4899913230c26a3c5b307a922662db889899f712fc67d4d1987423ffa618c5b71861341e6a382391b0d30c610b830f00de01b44358c31115a363a618c06d00d621b425f8d05115b055c826430f80de01b403483fd081230ba10bcd19062e085c3fa830f019e02f42db848b00de01b403580691862341c87d8da69133226443884d11125226626784db10d91fd63f9910109aa1fc2187c30f0b5a22b426a90f6861f16b42db87f4859f204c10a882a842f346418b8217059e38942db830e87c308cc11a8c3e861f01b40348019004a16cc106830f186636b46a485f10bca00f444c8d891b6608e407082931c2601da187c019004a16cc10685ad00d20c3c6e9823507c2319a6e9c069185235dc11b8dd2861f01bc3f187f70432375c2f290ff0be20c3c7178dd0a1ff01bc0348c6d0b0a3182717c019004a083403780e1061e35d444c8f2b1c273bb415e4dd7819601bc0358d291c460b8c2c28e111f0238ba1f0c06d00d230cc00c80250be20f826e9c019004a17c42d9820d1ab522b64238215114516c606780cb11590f8661f823321c230a210bcd1906320b3c0378dd31c5201b46d8806b1a5638b441190ff1a320334065805f062e440c3e087e3026204bc17191071c260de431d867b0bd216c42128dd70fee387c14780e1042e0f841ef803f1d99441e167806f1ba638a441191058b5a1fa41ee87f6a20708dc2f88dd69ba70b3c41190ff1a3201bc036806b1ba6342c6928401062e16dc3f487ed907e16b43f64e25863234626e9c06f104612fc71282cf21fe374c3f984d5220316dc3f44dd380da01bc6d582370be2374a87fc06f00d601a46358c1b097e318a87ec7f1108608542d688969a330b3c0348e03189a0b3c7018d18a1f7100425f886c9a3301ac0378dff1be6346420084bf21f316dc43650f7912e210c10a87f09c07033c0658659115b18ec29d488784461b8c09d42cf8cae0b3c06780cb00da14ec6cb82cf110e032c067853b0cae01bc6fd85e51be6161470148878cae0b3c06780cb09ea13bc29d8027003216b42d98877110e22b41ea83c31bd543d61a88e8b21e70dfc878c71b0f7d43be1ee87f0a1db147c1e850eb84ce0b32874c5190cd1))) (q (q (ReplayFast.packedGroup 6 0x38646018def01c603f40368d8f0d7e398476086a3023e3cac24d886b1ac11f0e035806f1a2601b46c7805f060e376c14d82e30f861a3a1c2cced00de0fd40358d131c32300c6f784cd00da363c290812f08fa229c66e838506960b8c1838846870b01bc6e08ddb072621941c28f110ca13376631806f19da0fd470c8c031bde11f40368cdd1b1d3866187806b19da01a408b816899db05946768d239a460c3a69ec0bd004e006476b83d102fe4362691c3f51a37045c01380191fd533ae43880bd00323f946754ced98c60c3c0378ced02ca438a676c5eb19d933de1e184d11c2d33b65fd855500de33b467b8d1a99db05946764d1ba1ce01bc1fa80cd019601b403581651ffa33b468d8d231b5203f477c869d0d7a1b247fc8e0f21b639242a88cef1c5234f40d38ed505c20dc469dc31d02e1346e03783f5019e02f4036806b080e346c6cf80fd1df21a7435e848b00de01ac68d806d1b3e3fe47028e490aa233bc70c8d3b034e3f82873c1170be205941fa806f004e00647f590e3a1c610242038e14a1c7385c2028e22a1bf06a474950d98936047a81fc06f00da40fc6c74f93846a355a670c0191f25318e0378069061e31146318ce0a13b02240f3868699c719ac1bc4ce180de01a4671806900de0fd4013801919c2126c24e83d118b1338608b84cd209a21fa631c30f00d201bc08b83f5004e00646318c5f19c231842018c591fd741341e84cf18082060408f4cef8196008c0c7832702f9339e01380190a360f42670c06900de05946224c6399c201a4037806b182a15442ab8c63097a3182672c611096d3386034806f188a01ac60a8ce119c705946304ce1897a337e26a84d9025e229a66cc5f11b7d2ff606680bd072a3fac166430f97fa05941874ccf83c6086a666c18d1dad2ff65fe83f5061e300e2ab90da97fb0c3c5fe815919cd2ff66018069061e0ffc0ac8bfc98070c3c037815919c93006013801909560f425ffcbff188a101c6f14bff88020fe46214bf987ba36a244bc62b0c950c3e1878ce902ae300a187c06b112e2ffc5fc8401061e055c667430f861e2fe42628cef112e2ffc2008ccd02ae30046714ccd80da055c66f4bf997fe01bc0368bf902ae33625fccbff00de01ac5fc815719992fe66778bff00de2fe40ab8ce097f3225c11b830f17fe2fe4037815719e130260708237051e1ab4772869d000a01da5ffc89700de33bc187806d00d62ffc6f88d171b2a371c602c4c5180308dc3f84bff80de0c3c036806b0802344c6c7903f17f312f43f84897861e0fd4037806917f2311462584bb07f2310c0368069185a01bc6228027003217941e98897189d2fee1fa90da97f3055c18783f500de01ac0348c0117f2301426283f917fe01a40368bfb00de300401380190bca0f4c60488978b4e225a712c89309c2226c18b90fc99ef0e5c3344cef9c4a17c4601c06f180633dc678840919dd33de20083ff19ed300e037806918063002712c5f102ae33a244bc585112d33a60378ce91c4a10041ff8df89c4b37c42048dee99db2f542038bc68fdb2f4c3e3c405178d0f7e2628892861f1f1c676840107fe1fb41ef830f02ae37e2187c7ed061e0f7c3e38ced08023892804c1e70f5938962a88e0382ae37fa6e9c871179933b63f683df0f8e01bc6768dd30812055c6f74dd380de055c6f84cf9852a1a4a676c30f0fda15446764cf3846a3f6a676c06f02ae37ca3e3c3df0fda1f1c0ab8ce980de01a46228c4b07fa31223e3c7ed061e15443e34cd38dc20872668c23321b121c601380190c4618841ea47c780d2055c62643df861e1fb403487c707be15340af8c4c87bf1fb418787c710e233440af84eb07ee01a462183f507bd33463f687c700d2374a438c7c719a61fb2424c4c90b0d1f1e18787ed0f8e0fec20283bb00de21c42a6884890e301bc0af88988f8f0c3c3f683f500de1f1c2a6815f09d60f7c3f18de69093057c6f947c787ea13ac1ef815f1bd50f7e013801907a10c3e3e3830f07be33cc45143df87be04bc3f683f510921f1c3f6830f07be21c4036806919a230b462183f7189217c42d38c3b0fe608cc8718c2099a30f7c0af87ec90e30fd4013801910e212b42d383d4980f08d46b2487187f60ffc037806d0fe6057c44c8d8d0be221c21efc30f0f8e1fb41ef83ff0802334467443df861e1f1c09788a7019e032c0358069180e31ac60c8ced19e6228c449853b098e0f7c325806f00da1e543b388a10bae1692679c3dd112533b61fa80cf017a01a462e83f71c0533a61fd83ff00da38746d185f119ba373a187c7ed02b20c3a669c06f00d2057c622430f80de01a41878c0718c10c3e18783f5019e02f40378c071c2e1014712430f8f8e04bc453830f0fd93346036802520123a3c3f94c078f8e04bc60388a6861f0c3c603c4d911250c3e1fa80cf017a122c013801907a212b4187806f00d20094630900919f2301a187c06f00da36a41878da6980f35d42048d728fdb1f1c1fa806f00da01a40138019180e33646008cd319de1fb467483d30afa33e46684ce9980e01bc6698cef00de01a4600840919e21fb41fa8ce899a701bc6038cf30aa2334a675d0a51f49334e3e38c0700d201bc600806d19b217c466e8ce0980f301c3e383f519da436c6694cdd846e1fca669c3fb07fe33ac66e87f719a533760368cdd19f3) (ReplayFast.packedGroup 6 0x1e6603387988f2300e43c84ced8a3233b2631c51718c5300e0f98c0290d7016c4354d3786a23a2a696c1c11f0134a607690a48f0f03c43c34d23867a39b23f9c5910fe509b6155826c99ff012467f419d80a20672690cce71a12028a68dc43d09220ea425b4d0f887a00cc1da903d04a5342600f80211a0f093c06a843c9a03198c33d86810c1a0cc428645c38ac2170a678c5850d0933b60bb850e99d719943318ce982ee143430a833889d3198c2744ce78182030c12780330879338e23a82ad01ad337e2b0904499bb11c48064cd9824a12da668d0290cb5332e307833289d313a42ac4c6382ee2192626c1e90451306e16a8308906320a44188c19a0361de480e4c1786c23f9a609c1ff20c93046151822e980b00bc00e820c98070bc41164c018736077a5fec1e904592fee070868495c3185418648ab9d8a01e2451c0ed01491a166a386849143079c696489980ae04aa449c3c50ae1222628d84b2910718d4315863115c121fe19c82671cdd1aae01c86aa90e3078c14d821a8507039c141486b84ce15f40f5820a90cb124428647c38c4e1f0a42fc593209d211e0f88e788d57036c355480f9a0e08dc7c947fd8b8e0b321ecc51d07b11fde0de83788fe7182c30286111d4a1f26151822a813f015404f430f810e04040d18ecc826318a409842e585ca220c26b887e85cb1374269889282631574444864c80bf161485e404385ca04c402f830f008601ac03687f3080234241fd8d210fee34040f183ff1a5217c4687828f046e3be43e4869c8fe701ac034806d183230341fe83f9182e304c2f88c0f0fe6154460d84bb0fee302c11987f08fe7389425d8cde8fbb08dc1478ed88f971a7403b47c99da643bc10e47c39c7219ba2bcc1e319a1151e840854884db0c9413644c7840e15fa1efc6230c3e13da1cbc2e120d50e162ea838f19c504c609882e582ca010a098c30f01fa010c02f83f500da04c420083fb07fe374c17283851b5a387467381dd03a20e5c6ea80e11df208dc147869d0d7a3b4c3fb8d771fb6078c170821d0d26375c7164397819a032c03680230bda2ff433490a119960cfc139817d1d1e34fc0c087ca870b348c17285510262017c1fd840100da368c70f85f1180a373a172c05f05ca131441142e580be0b941c283f5026210041fd8dd3061e0ffc07e804300da04bc2a387630e360e5c5fd8dad1c3a131c43383df1fa2375477c869d0d7a3fe41c044c780da36b41cd8dd5046e1ff21efc0cb017a009c00c90ed03bd0e5e06580bd072e219c0ef8347101e3c543fe4385914e0f7c09742e587ea033c05e848b00be04c41ff840107f638740368dad061e045c1fa82e5098a131c325879d209a1d7c4358d77046a15043f942e58262017c1ff84011126194410bc79d0ebe1522098c13100be12fc411413187ea01a402f813118ce0fdc62e8d1b061d04c602f830f07ea033c05e848b01fa01a429e855118d606ac22e84c50d261b1c3ac8528808701a410b83f5061e01ac60880fd0f8633a4624805f08a20fdc62182e5035613140988c3b070a1afc7608af1004e00641e883d3093612ac2bc857d07323084021811f02fe13ac72b413180d201ac608806d185a0a3c072813085cb085c034805f0f8631241fb8c4319d213340368c2d00de01ac626854f08fa04bc45382e5108e0c1c1a58ee3115619e433b8c4f061a161430985a511450b9609788a700d231340358c1100da30b403782e305ca3104771864b11561e5433c86770ece313c2c288a3114216921c2c21700d2017c3e18c4907ee310c67484cd061e01ac60880fd00da30b40378ff918821a4c626854f08fa04bc4538ee3115619e433b8c4f0b0a228c2d2861311420c343b588470f360b943254217842e038406d805f07fe0fec1fa83851b8a36fc6758cb4870b17c410b80db00be0ffc1fa80bd00de006467488991772330460085ed0cd209dc7c1421780be0ffc037806d042e0e1444c8d931e561fdc6b24385861e085c02f83fb00da0e146c68ef919b10e16187803b042e01dc2f887f710bd085e34e86bd0d3e017c1ff830f00d60e143e18ce91a2a03f410b854f0d2637ea10bc30f00be0ffc0358d1501fa33a41fa88711d8200ec0658027004600641e883d31a7a126c25585791982047c678817f1cae085c69c47c387ea033c05e8f3500d20c3c08b806b02d11a4e0d584c502690e1602f83fb00da36341ff8de70d4a1bfc34e8ed3019a01bc03480250bca17c43ee8dbf0b0a0a4c11b82bd0d26095c1278db880bf0fd406780bd00de318c6768e1900be1f8c79a8dee842f21bc0be405f9c3201bc6768c6300da363c1fa8019004a300c6f780e300be1a7479590731ac1017e6768c63061e01ac0378d1301fa0fd470c8c031bde038c1c2854f1be606ac22987c30696154c5d980bd00321af4364813305c2017c847831d042e19a46778341067e34dc04f816d030232f202fc06f00da363c02f8237051e1f221c2cc6319da01bc1fa830f00d6344c70c8c031bde038c0368d8f00be0e146f981ab08a621946e0903f051e3be43e4869c90cb33b4631830f00d601bc68980fd07ea38646018def01c60e146f981ab08a61f0c5d980cd019602f41c9821703be05fc432813305c20dc41a08cdd095619a266ec02700320f542d984f690cb318c676806f07ea0c3c01d806b1a26)) (q (ReplayFast.packedGroup 6 0xcdc19c82db05aa0e0c34b908f087a009c0108f4721c20a0234bd00d1e420de21c1c0bf01a610f40108ed721c20a1a04bc097067e085c1c18ccb20f20d2c34b89d6918f135c46c46978c323bbc4d64383954e025c4638aa7012e0cfc10b8f21070513fe1a88eee870726b47f089d90cb61c6c1c182d5100a263a04bc33f154e085c80686971996448483c834b06d613fc04b8a6313fd025e19f8217154e403434b8ccb06d613fc04b4abb8abe26c61e2856c89ff024c28a9073087a009c7a390110509025e34b8217067e41e4890885d154e403404b84ff0c4240c411785010672183c7ef843d075216d418d89b5131623ec4d58215077e363227fc9b9136226cc4da84dd078a412c74f4097867e332c1a5912110ba10dc27f85b50c3a025c4f689c91c72447204bc61d012e27a44e0862909be193a04bc4dd1fca265c4c68629012d13fe19f861d1d3213fc26e87611fca1e5474f89968d2f1a5c55d4cdf88c6156255dc61d13fe280484e8e8e8d2f0cfc55382171e422aec34b91270c4226e466f84d3135d1a5e55d8697067e2a9c10b8f2113612aee19f82171d9e145489386090c420ccc1a58aba9e23196c36c81829577187421b8e9915763a3c26684d309be156424289be957710dc55d4ecf8d2e18744f689ef0c4e193c461c4d313b51a5e10b853d0d2e230c553833f1e4226dc4ff84dd067e188450090f7206226642808fc291870cfc10b8aa71e4214f47678f111185403606080d5058610f414280211dad3c86163903f05020a1421e805300663b5c06080ed203e3cc42f04f1191a6137446a86270c961e4c71b8f2111820d447884f21867e0b54199834b1e233c144644ecf842e1a5c76789b91376189c8694ecf8c3a3b3c501865b06ea0e0c71b82d50b4e266c4fd85cd21c53b3e26e861d0cb61d842a3879508fa38d41c182d50b6a26321c1c6d90e360cfc734833302d60d2c0c28383012a0adc1424697842e10dc34b89eb067e13fe30e84ff13cd1a5e767869713fd3b3e10b84370d2e0cfc74cc61d13ea13fe3d5878f078a1cf43b5844909fe15c234bc4dd0d2d337e4dd89b30abe0f1438b4abb8c3a27dc1e2865b22461c6c74c47178ada38ec81d46978c3a39e2251c74d094513fe0fe8095050d085e11f833f086e445c3109127042e217427f907920621404840834b0d2e337c38b4aaf8ec21c5234bc69713fe1a5c840834b2242298e4f589b7201a266234bc23f086e1a5a10bd1170c42449c2d98ecf1e422ae45578abb14c60b1c10b4abb9576189c10b82b71e21085e55d82170b6a13845424f218b4e16cc11f843719bf3f8466f89d29d9f445c8948621224e27fc4f58a0109ba3b3c4db82c7042d3b3e500862709ba3c8410bd03f1d9e11e410b903aa25b40fc21e512b8752397c21e5129886e08fc88b8621224e1a5a790c2b71e41449e28a90309e431374790503f88c640fa34bc61d19be169c4fd89e909ba1a5a406c47d101941e61af90790cfe1404691c60f1a454496231843ca2471eac39e8449012a0a240fe8572a22f08fc19f8437222e13fc42e8f831db6187488c8f8113f232461e2813089ff187c31d8f1b1f3619ec19684ff192144861b3911f8c8619fa88cc9f319be27c2560c4cd1582134c26f85150ab212145465117847e0cfc21b8f8322323e6c28a9116a23b11f42a3511b878a30c288bc61d222e27ac50089e1099e445288bc61d1d8a279c4ee84cf222d446621b823f1f063b6c30e902513e6278484e848f078a42d2812c61d1d8a41143b089dd0bee1e5481250a5a14a280288bcec513ce27744fb91158a462052889ce8f1401444674789f6a21f0ed421e510d875e11ac21e4e119c22383c1fb8e08958313742698ac11d8a2afa76dc9f51f0227fa553c51902ee2a9a3dfcedb0f7d332e665867e91bf134c46f510b8b962292884c55f220f39742b7510582ca0c32881c2b30be522962af88a4a203188c81846978c32411434685f70d2d3da60918f68a1ff034c1bc4e9d9d3a150a3bec77d0ed2212a87ec6190c3627d287dc04310f943de1a88fe4a1df186441a50ed8c5638b2790cf210c95439e26b8aa2a1c718cc1a88670a1b7070c06b50d98776212a862c74d0ed942f633f8643133142961a889988dab1b540c1509f9fca266284ec4d313c142663a684a094fb135c2708a7ca11f18ec7ef5073a0e63f7a825d04b0f29420633f860f21a13c461c38f110c9941ee010820ca0f319fc839c6030cd140fe23785f28f671ecc325458787ba161a81ec62b13c940a61e18e72a03b033401a501b8e9a1e7474f4aa78a1a181c8184717955e298c55c8aa7070218ac26b86970e2d403626e8fe4a007280478289e09fcb40ac71a4fe18c3218744eb4fdb835e035a7e8c7610f2a3c2240ec04310393e4e29189e09f0727444ea8f818c363b1279acaa309aa2a02793c1f10552095278dc63b0cfd3be6082812a9d9f17cc15685a70bc13b360d781de9d8b157c8224e8f8c4e193a73ccf0b0ca139be26e84cf13c539b618d8bba9c73136c26e89c89c5b135c3274e25834a3b3a70cc65d218920361e0880c9baf06ac8014dd585363c6a348c0e30d21300607a8c009ba7019484e4dcf834e05c26dcc0ed20f5351e22f909e9a7f06d483c4d3d854a426269cc1011e4d090e14b82428f53116c3d447a788ae1e9a3d0c2990f41) (ReplayFast.packedGroup 6 0x22da0c3c383004e124428b850d02f2188c43784490b8a171c0b58437030e233c56080270c46145c43785c70b8a10dc248850d02d6061c2af87170c4e13b425883bb10191c5e45b871712b92b0621b80270922145c286816b0c3215c2553c4cd1d1d233e2e3896d0c3244240ff890c830f186471e81868e7738ec32541878f1e196c39d86d9030d22de28b8491096241341d4805907a513a624284e888930d7c45b4383804e145c2248382919b40c4462c5c51581230604c8184914b171456085c51a1d11262e28ac10b8a44021c1c02718c634d424885170a1a112487e896b11a605ac1c145718f56026436b873d030d11260138c63089223340138c63086e15c446786190d1a1da42af85af108223122b8c61906ea1de45538fc311aa448446044499a6a009c24885170a1a0c7430c816b086e1a343d587970ed21b5c0c281831c7a045c4528f81096612dc68d8299099a0eec2268e9f1d1e15c42ea908320dd061e22481870776045c25b4e3d8132259269ac5c71a1f009c28b91009a0f13b42594d01822e4132675c5170922339e02d8057096d131e2e284c699a30ae47204ccb8c3e0b5431f861691b3171c80f48bf9cea40ea41fc2d506752036846884a8e2f13341e087168bf70f0c42985fb0ed91d2e11485a48e7327cc4f589f9101a271a24fc5cd0c5e19ba246c1ff1c790cbe1e28fd10e96127a013c0270cba198c2e28739091a4484197885d13a2274c4c78fc313ad123601387390b8a10dc4ea89d913a212344eb85c513a2186c4ea84371a6912362af861b0c923344346876909191ce601385c50b8e10dc41f885d11b222fc39c88d091b3198c6758d0f08de340245bc5a90b8e19940498681199611bc2ed8ce701ad0cbe31d8f1b211e19ec21e88b7076a14341978616917f009c41f843710ba171445f8d070c3a3b6c7c148bf90ba18742e285c7117e25ac31d867b0b96403245fc5c70b8a217445f483f804e171c21b905911b223442e285c7107d128e251876ca097007c78748d9a096236401385c720b210dc68385c5119a02642e2843720e61cec22483bf0b5e270a825d04b11b3236401350598cc610ec675504b804e171421b9059086e009c82585610b7a1dfc839c61d0f1d412e2e2904b0b9a416668389f0a097341c4fb48d98b8a171c21b896512da157c1e288d9078a16b42d7896b12ba137c38b48d98b8e17144b2855f11b241642de5045842a2422812c21507ba361a806c8a51f05161e2b085cd0b0d3f968738aaa9e430b54322830c9513134c26f8a889dbb187485a4ce98c2a0cea46ccedd12d907e631d867a804f009c0fc88d9158233a4890885d086e27544e889d3131e186c7e18f2113ad3f0e31b8f0d8c363c32560c4c7158133a601381f91f86187467488d114c62332674c519068233a48398d0e9f8707e40138fc29fa31dac4254fc390ba10dc7e1873891b30cf483c473992d227cc4fc83c50132157422488d90e713f0e42e84371db6187442e88e51f0727c44fa85610f1e18ec3bf867b0b9616f2790c63b221619ea76dc61d0ec21e5447289f11d9f18a432648bf92ca32444b341f983f227540fc8437117e169c2d989d919a3274c7f08cd0917f07e445f4e9980a6029a45fc437117e27644e889d70c3634d645285cd0b5a274a690c6191fa122fe30c89d913a2157c452868d0b9a1da44e9848d908216bc4de41f983f233a4013848d0c3a10dc46a88bf11a234842d38cd1119d34864688437119a341e1e2861d0f561a34762873d0ed2112412e889299d314641a08ce8891b009c2468d069a130ed469a4d078c3a10dc4b48099107e1eac39e8449077e16d44e34cd18f1e1dfc5534ac1958210f22e0c4d309ba2afa246c61d03f2009c2e084c7087a123468386670a020cdc2d985a70696280c75489fa891b187421b848d0f561e3c39e877f0b4e16d46688aa71d1e137c4e24d078c4221bc56044c7806600842634ac181aa030c5604cd1886e026422483bf0b6a272a246c48d12d92a9e2b085cd0b79123630e848d12c1298e1e288e78abe43022e0c5c1004e239430e843713ea259404c87ab0e7a11241df85b7138517062e088e5878a157c30e90c091b31da42b645c18c3a27dc4ee848d89a63a3a21dc8d91a12348442380931a1e0d040bb80d501a610ec72f850d033e39fc0fb860d0286055c0e7848c8ab70d040bb850d0c0e19a2246c30d06f107e621b8027047e23640fc8f83004e23640fc8847047e443421b848d154e156c74c88d08ab714640bb886f0c0e14320c4c1890cb5123601388d903f23484423823f221a10dc6688aa714c618742ad88e715b614641a08177033e0f1428681170f56123484c455b9d8a41142e088e50ab615842e5851902ee341c56b4e998c3a17048228ec50b96156c46691190a3205dc683c5a50c1a1432553c02714c623640fc823f086e2a9a668cce719a210f401983b5049e0a8415685f30b6e122c28a8f9b06561432668c0d515830b3481f41898db20622553c61d1db620fc76285ad2231298e01388d903f208fc531483f8c3a20fa531c61d086e40945008ac11d1d236601780311a0d20fe4b489f3078a02647d841f99a1207e401984c7876e0ea426341f9887a397c0fc81eb042d1a5e4b483838132334210bc57f0b6a0f4204bc043107d009e19f8093154e085c04b8f9b0a02)))) (q (q (q (ReplayFast.packedGroup 6 0xabc1154e718566178271ec311063511ee262847a94af295c1a68a3c95bb03ac6b14abf9cf2280a4a7c34f07010dfe4b5837f121505d628c849902ea253c502d0310a21253e28c8abf0a1a10f40ba8e5e82e705cc28649218b0a253a48ec92d08fa252248cc64505b2185a382c70515b9245e1a78a049223245c48e834d1241243e48c890f1221215e42b8c2121ca350a6b1ca410be534d64d4824113fd0b6616b82d893df01b406689ee9a37015478e4a418182030c2f0485790ae290216cc2d90069343e233848a92330d441ac891898c70ac41154c0980ca30220c8c51f092214440c8904c95bb29241ac8a1a95b711f42a44ad79b2a359c11a8c4a90b3122c2f94857847208cc616485590aa2164267885695ab223c267889e95a718541844a09869e0d445044a419b06439461d4a1385be0eb2507ca4106b2284a382c351069e283a084c7050f71041e08381090c2d07360e690da959724b449b84d112852afe28c850a946b252410a8ad493df01ac0658377060d25ce3148aca8a3b147433448af89b227823d9c7b309be134c4b947b392f213644b8473982ee1442338cd4b1ad216ec6b145bd8abe16f2337cc29046e3522274ce711ae11286878867088770da42ed867c86af40bc33d432f8a3e12ca0cfc19f1c7a279c21d8357094210ec197819f1c7a13a430c911089d31704873448d8c3243b221dcd0f065e18640cf8e3d132a421426b89dc865f38f487b819f833e10ec30a81771a6a410c29b85191a35067e0cf89eb033e258c274832f0c4e1234481432f8942067c19789ee89d3067c879448d8abe1232265c6270f650b6e2658792833f0b6c0cf834102ee0ce411f833506961464335861b0ec21e3c77187b70efe148480188af202d0b6e25082da88930d9c32184e8833f05dc224819e894305dc224c341066a188c2488c631a6a19dc85542db865e28040cf832f13b213741a08177067208fc30c8ec5086e33b42908814833f0cbc39c8e3d033e2b7455a861d0942185430982db05aa1d843db8a350c662b6c1a081770a32410c2888521093e19bc56b85cb221a1122250c19f0e7238f41978add15a62ad430e87610f6e0d040bb833506963c14563419f833e10ee19783578c2a34d20cfc17706820ce41c1801f066a0d2c39c861b065e0d5c34687490a32280c21d819f0a42045c1e28ef10bf212821abc73913ad0cbe880832f221238f4555861906ae2afa884d1011c7a0cbc4e884dd068205dc4668619210a2652880c32f1c7a43de39c89f48efb1df42df50f58c360d5a687c3411a1d0cbe19789cf21e6186c1ab89daa1e71ce44f64d0f82ee2332197cd0f21e60cba327c4dd0c9d43ce26e834102ee233430d908521062642197cd0f0e72278c73789ff091e0cba687c73913ae0d040bb88cd0c36343a327c61b0c9d43860e980d684771dbc374823a8e73438439c8e3d13cd438639c90e113d513a616a84e91835438628c90e1092242d2870c61b0e72298c4e750d9878a133c54450d38e5e1db285fc4cf22351efe3df8f04a16b049427784b28b7f157c2df50aba1560e0a21dc51902ee10ec2874d358a3205dc1a090430a2234d47885099855a3a0a7a7c78f0abe42fa553c2150b11239623e8e328e731ce447285b71c7a274428f817709222a9c288473991ca16dc7a78e3d13aa05dc28c84910a2210dc2d687389a3714440928d1a9e9f3d3c1e0908d8c36239a7a7c5b711ca186c3468769137a43642b848e58b6e38f4472861d1e9e270a472c61d11ca3d3c4e35083878a2a22840c3b307e5386e30d9108998f0efc70e8e1b0882331a83cc0d309153a3e30c8e8ea0e73b04390504189b64104739506f9e22144282cc2b921e9343e4c78d0f139940ee061853a9c7b146471e503188da10f280fc3bf1ce54036290867e9e9f136c88e419f9e9e067a71cc01f00660f421bfc2b906fd34d60628d349513123c76e4a7d951238e453e900c95873b3c1994a89a03e2a24561501f95422ac426c8a7e95872a542688ac2a01b2aa426a8a869fa3135c4df4f8388da11bc0fc4f818c562642788c46d0a7539e630c8e789db70cd419b80911d9f0b6c16e803483f715940fd4d239a460d7c33f4e7f875210f273ac62105b6159430b45718a3e15c271ec3410fe938ee28f812509da12e2716d0f30ce134d606881c11cfd343e3168e2c958307bc103457189de15c2466c2d506ce0cd2452c7610e2a0e1a34bcfc3133115c609284b8830f009c28b8571030e0cf47cd85c51581061e01386230a2e3364248850d02d6318c0c388cd11a227cc30d86968ae3009c28b84910a1a05ac63181870c4610dc452886f0b8e1714468896921fa15c2680c1171e2122960138517092214340b58c63030e27fc46888a513e6340442e89f91d9e04c43ca83bb0da612dc08b81829a0318643d591130dae1334680818299b3171c81848cd8b8a23320c3c027030e16cc560c5b7154f13bc45b48d586a23c12467c6450ace185a465c0eb0be51c5e28f8cd889d3211c19942278c22183411344498706183c2d2874b108e0abc19b438386720cd4155824e844f089c2d24187804e188c21b84910a2e318c286816b070621bc2e385c5030e43f4469857112d5061e01384910a2e14340bc83830c4621bc22485c518c618640c388d50e2e13a44658e8f09ae232238bc619154e) (ReplayFast.packedGroup 6 0x142a44fc0e11c2601ea447c6110a1a14441db90308f771ddc3dd477f867a0cdc0d78f028adf157c3b5877f226e15ba43ec61b1e9d21b61478bfa90d306bc0be47358de21cd2433c1b31d951ac603086b08fbf0244046827f0fbd21962cc8f9490c706ac25e90e490ab1174866485188a212fc866483b81e601a40e08f5a902f024415480d69027115c1d283e28d7700ec35d4801871a19a23e8c1ab1f311f3628b88648e5740342a146d58e8e1caa32ac5191f3516c66ca82e31bbd130e2e38e668647038403d42db846a3fc2067c825019e0b6c191883b0a46207431584ed228e2082191c0cf05b6227c2668e8e85b720d40678825025e13d475140cf819e348441280cf05b6148c097883485b7226c02190f8819f010c067887d05b6010c43e889f104a01bc03484d7112e1e543ce87470ebe4134409888e85b716dc45c40cf9076033c065853b104a0b6c4118523025e222c70142db819e032c29d8323104604bc24885170a1a0b9c41282db0f9a04bc877816b1a010b6e31884910a2e14340b5811700de01b403584d71c5236c469584c305b61b5403684910a2e1434065806b0046342c0be87d105aa341c1884323904a148c41142e78c1a200442890b5100218ec097860d0b62214428c850d02d6410c412863f229219541738649102e2b5442a83230e1a1c544a7485185ce395a400c2e71cae1954400860d099a342c172480185ce395c32a860d1002226a426d0f1129d20062668d0b111519564128655025e43bc40a47db8c1e18340bb9043068240623e6cd0b0fb5195617387cd102e209406680cb1002226c31d863f06f2452444f8351008621b427a86551bbd200640087cd104a452c32182e70c8222c4306831b109a148406680cb00de01b403588511a26363c1718d1106e2410c72b485180da01ac2628fff1a09200641285230c7618fc31e8851008621b427a8523116601b4035914f1001205e4128867025e18ec434852310c51f3617387cd104a123443148139862454c2a447cd986a1484412860d1b4a204c71a87950f3a1e7c36987470ebe1c6c411838106960d3440b90430f9a15246d5816b030a454428b8821204f11146184dab8c1e1834286866706693446037806b1a2213146ed4da58c8645544114c35986a2092692c17706820cd23d8c45f03c61ec2685c51f204d341e1a584ca986b189474e42eb8a3e049468342e7904620946d28c3522ae148426b86250c961e6c3c987770e02342c692864310261904415862505d60b9c2ff834b0d02172c2c44d0b8c4a19044158643102614842628d0b09ae192c3c987010f361ddc6d5834b06be205c6d7c2d105d136ae34085cb0b1936963129157104a208c26b864b09ae3a1a692c643102619044158d0b842a1f8261ad157104a208c26b80cf019614ec41d8523186a01b40378dab00d634942658df305c60c4c4094c35904a208c41d8523019e032c29d915709ae192403691591b621f0c22f806d00d6342c0348c35104620748a2842f08520c4c6d78da50c8e038c2c08d18a2b318948ac882b0c8a204c16d848f098620840358d2b09da20728acc5850f850b6e26582e305b6225a8abc825106a208c097863b22ab148c41d5153877611e421a4ea3808621b2400cea3100145462d4850aa29f01bc0368523098a12f44598801042a36a2436c86d0a4621f28a6c4ed1b2939ee28f8e7aa29722e4291889aa293210c2918850a28f137474e514580de01b48a1cd8f098a365a8a0c06d00d6184c305830ca27f30b42c28c44a27b418c2c54ff1807a428c7f8513b85a20d3417451398ece1dec83291378b7e07f411f828099cb33942bf48a7877610d2445c2e51116133c45351358b42318a39cc5190e7142d628f90b49a7f03a469f505d8a2e4172385c63f062e1c2a10cc06504311ebe14f87ae9943022c650468f80c61a3a82ac06320a91ec62c287b100bd44ce202803f00f11ef630d87608a8315043de86728bbf19042ef867ca2630f746f8512f80b20f42781c0f71e0544a61599128911313ac444502ba0561932816c5d9205944a60d9912783b6035a881c2a5220514ce2998fdea2470a9c84a436586ca0d8c06b511d811e024c2884dff9bfe13146f85119869e268280ec0c72039445e309860b0615444e231848a94af295c53d51119b1608d4620437f86fe442e1a385190fe93aa62b290e692e7220c4b94e378592358a55fc28705120b0c12a48038a4638ca389c34f1de10986120826086ff0744389837f099a0494826471394fa0dfe2d38abf06fe1c4c1bf81cf0b8a18844018e8f1fc226e44d4834f13f63aa44ff480386821472389c12510050dfe55f819f039e3a3c4dc89ed13520d3c1bf87131c6e3c144f14339811e024419c50e78b8a439a884d0f70be5387e70f8e08901336d44048d4a9b6f37646f5866d1bd932de0e08334996732cc6db8cb704ba356a6a8c5c50be532ce6a8825904be32ca6a8cc9f04b63542710c0bb018e0b3270fce1f0cda3882880c4c7087943de06a90f6864309041905079817e41e211ec2b904793b260688ec8a1ef030c16650f383d6094a876c0c101aa2162807c02f201d439e00f8033042d439607e8134a1b70b1c14450ab8556095269acd3512d542162dd8244a05f147c3fa50179896371c11b8d94a0070d0428e819e9dc70c240a983109d8b)) (q (ReplayFast.packedGroup 6 0x17c5e78beb087e11b45ef50a3826e00f407d91790586008c0148f4722fe4604018801d005e2d448c1869d0d7a461420e8bd30d262f8c23685af17b608ac04583a521462e328c2c44d00c2188430f862307aa2f2c2f385b917ca160468c8bd308d611c42cc8bdb17c62e340d5829d1a65460e09b8031003a188430f86231eb63cac1fa8b8d07aa16e42cc8bcb07f62f4a8c0c0e302ca2ee28bfc61f0c46120424184f6a2f3042c09b80710c42301407d82c716ee00f457482e1027e05a45a98e6d02663984351917900f2038c2f88be0a2f304dc018801d0c42188c1fa83d50be22f342028be09cdb0b8405a80ab035233cc5e182f3171d2ba630f8e6c821704dc011802905920b0c163810b15d2035c09ec6090c0e04f40d7811495d3187c3118481090629f2085c4cd0c42301401180290cbe095c574853d0ab24254238846d089a042c0a59161165a2cf401e8fd4a2c300ec08c8fd517a612fc5a84fd581c63f52085c4cd00e2188460280fb005e05a409f810b04522d6c5dc8b6b17662ed45c1808701c610241d282da95d3187c3118a7d07ea18243038ae9022a052c3c38b3295d33b340bf818d0f222c0c3c3d105023104de00e802f05920b0c09b80810bce1e1c2d78433045605840a48ae8a20b187c3119105099e135c4eb51058c3e45e48b04ae9977e2eec5a48bb3170612fc2c289de901711cc1f94137826e17c457c41378c4618844059105058e0b241618af308f245f409f8ae7004600a401786030c12179c57f8455026e16bc1158311061a34f40b28157086a2bec5728471023212f457e413788f245f409f8ae705c203ec310861f0b7216048bf8af507420f943928e61088a3b5409b869315c62ba425f8afd031a3b342a78afaa2ff04fc01180290cbe180c304861f0c461664188830d1a7a05942388afb0ab229f2882c2c7003a45f409f80310c42180c304861f0c460fd41ea85b915e60fdc2018af515f61664882517d8c3e0c6c578517b82be2bc28bcc4d313d945de85990b1050d45d61e78bca9c3300cc0108e18a2e70f3c58b515180aa45428b8c6210c460f3a82acb17178e44342208bc894df038c7ad913316dd174e14c85d294cf3b9482a8a5180260f8a527c11102f9245e1a88916945328a4527834d14cd28be5288a2f069a29ba69bc46720f214ea60fc0f1112b013c0404885803e00cc1ea48819102134c26e88949103220426b8884914b18644524805900a34da5fac2970d1d2fce048808f05aa39a25f7cbf3183e2fbc12c8bf4983f096c12e8c1e8107031c062808306e145be28a8510907f02440478367107d45b61ac8ef09f37031c06485e08f9f1f3c7a8c091011e3d4219bc091011e0cfc19b4f51867a0cda61bc7991ea2373a5f9cbf3183a097c61b4edb806600c416f4ac38b8e3e6a125c33f1db6092c5614edb806a05ec76d494f850e03ac76b44a1869e12844a751678c42459a8b5c3c513ad0ce630486610cba02440468339050a020a8b4c35f06c21f3a8b2c14d061545561ff8bd4915722ac5a68b4b01c6346208cc1190c3e188c8b489cc9fa7038403c4e3d81c603845d34b479dda0b02464c6030c12187c69e839b1e8a38f2455cb510be22d1a10fcb750be22da2098c1e3046a087a08dc61f0c4629f208cc1dd099a045c30f862322aa046418d89cd13c6127426f9165137d04661709155099a07440ed81170c42187c31189cd13ba278c464849d09be046c08c89bf22ca058429e813115e62d2c09b8e610d4601e40718485179504c6209842502623f4c5a68bd3026e038c4554fd39fa62d4409b8e610d4601e406d900b164104c657a8af915ce114409b86c70e5204c41f3516582d210b45d7515583a214f430f814b029245944f188c9093a137c08d8baf137e2bc48aa842517662ee47e9c45101c63f4a8b4ce6f13b5258e48189e703fe258a8b3c2750411459631189cca2c71c7c3a851618c46273a8afc05b22bb3db41064f539ea6204a8adc40708122f2a8acc28f0439455e2ae90c0a2ab104c5d7515381c644ca56fc61f17322e1c5e48bc7179e16ec2c28adea05718b481542e585ca226a77fc04f1dfd454631086231dfd453e1e78af2a297197c303911c954f18dc5534d23836a06bc6914fe98c460d1c7f44c27984e10046b94f9d803e3e72891c475224532de0dd8cb69b5f08546d751498c423b1c2e48fee982b0184031806718290aee751823905753da624882d502f63da28a3c1c906c23f9c0ec902ca277188c28b8668a26f13ac25c48538cc6199c142473b90a6137c39d4e6b80b212c23a2cc31091e1d12569c25f01ba39aa53cc091055a3c0a523c60d15a5286653c8a4706b22862678c45f19e143e61568254a1e318dc10a913aa1df11941f8501986ca19fa402d0f1100940367d68fff804202027f8c1ff13e93e664ca81ff12b13df60268ac090f316ec43c4ea3807a3a8a7adc03d00f13d3e117822b05f63a9204dc0390135040608081349d9704040b74eb983e23d5a15dceed05753a8e11c80769caf12fc27143eb881e0faa71ac03900f1380e2318e7e9b4b007401883d2942700cc0188a129a57022414682591d7134466c782e31bb5341e0f882a90451340623583af07e5337e00780150f5930d63f990b10afd2fee1d4903095ab171c7be48b98a2a14bc28648b3856208ba458c52d19be) (ReplayFast.packedGroup 6 0x187c163814b02ca0c6c170802704d6005401e80610592095c3c38b9b16a602240f280fd1cda04cc35f8edf0d0e04dc6008ecd03662d8c1218bc2826f0e7c3108623013a0f5c5e683a107462f548868bdc826345545f0410b8c4602d4013813704d6023400a860905920b0c1638257172e0794599810b02fe06340e881c31cd22d6c3c380ff177605340988bad04861b3c7e2413196922d6c5cb86030c120dc47e782e1061a19ac76a806d1e8a1b14816844d1fbe1d5c5df846d0ba62ed2085c027011a005401e82c905860b1c085814d1ede06c45dd844d027a077a085c623016a009c09b826b172e023400a807105920b0c16381690262155c0ef8ecd03662d6c085801f1dad04c65998b4900e205a40f2808900c2095c5dc91810262077c76681a1036a06cc5ad8bbd175a114c14b86ed048504c6030854f177a114c100869d026108065de81ab01fa022435e86ad21ca1a4c14b8295053245145d98bad177e11cc69e4137832a11da098c6210c463d6c89983f5079e2eba013c015007a07f405a866105920b1c2e38287026204dc07180790d3a1af40138b1502ca055c5818b23023244140e8861f06360b840a58201160a3b545834027826e04c405a82570f2211142208245058e0b2409882570f2204dc00a84450b8e19840fe8287016a0ef40ab813104ae1e440bf81370882111405a865f0c46181c59b802716750ef60bf81810c42188c0b2814b04022d745b18b41079e046425f841316bd0806048909b035e0804766424582fe197c3118607175e2ed4013c3a9004d04de09880b50c46095c1de85e90256008402c82450cbe188c30385f1004e04da2f4c17f0f2209121dec3bd0be22cf21dec1310b8e198400a81fd050e02d416482c704ae17c40488b210f2205fc0c08b61213606bc7668bb90403197c30186090c3e181c18d816502960c444588f4482630054310861f0c460fd42f885e70b7216041008b2117ca04c45c68599043f2f4c1fd91748263036c09842018c3e18841fa85b90bce005407183ff04020ffc20283f50c42188c22083cf1792396c5e342018b022c9c58d8599161604c611a8f2b1d86431a00ac131002a11e410084050f8d080600a8131043e099c70c82010c42188c39880e300c22c5c21f9133163a1a7435387430bd21c7c5868089164e0ef4886845505322c9458d847f0d5a0e8429283e28bd311bc21e4201802a04c410f82671c3202d432f86230c0e095c3a58441088a1fbc5e440158262087c1338e190c42188c3988201002904de09b8bca840304c42f887c704022c8200ac131048a036c0988015048b17c459040158262087c1338e19016a095c4558b5708862f2c5cc85e9179e16ec14c803900f21a74375871d048a00543d44b578be22f6a455c65f0c46181c3f7c02702fe1e42013c43d2062034c01385a982fa143210fcb5702622c2401c821f01b60b1c03c86a70e86095c3c8817f0c42188c1648441088a2dcc5b783a90b520f5c5b8805908a22cb423f81810a7a3b345ac45a9882645c2265c45307ab14fc7ea421f8c42188c15b83f5043e10143f7413182622e7413a86210c46132c04e8f8507a9132e0988b9d04ea132c02a83d596de44341ea44cb85923b5a098c5e7026111de028812a82632e7413a8b7107fe22ac1358b6705920b0c23b84cb16e60e943108623079e04c480585af031a06541158b59165a2d9401d80ff00f2374c34f44cb80aa188431184ca88ef09d41358b6716f60a645ce8b7107fe114423c88ab011202341618b6f007e10fc5b985a908ee11b484a44778c0619ec5bc8bc516da34f4433818708ed2f1603081ad1d6d2e7613a8b57856e087a455c275056e038c10f47ef879e2dba3e3c3f522e22f2c1ff90548e971884311873180b60f5a36dc0590255132e1d483d687ab10fc5b943bda06210fc58e420187f62f4c886813788862f6a098c6210c46007c7b641218c42198416485c71e8e3d2404690ba816b04840ab80b4824302d409b82c7059218846028b6b007a04c401180291e8e1134090815903be2eec09ec53d09063f545dc413181a602d4081810516b618846028b6b026e008c014802f058634f4085cb490c0618241858bad04522e0c11a81e31ba902d609e9179029a03ec3108c05026e45e401180291e8e45fc8c08031003a188c05a8b75165a2d0c01d810b07ea107403c8b710d3a1af43498b7908da0f5c5b9843f16dd042e22686210c3e188c1ea8b6f080a04c489940b58c12181c08a82c701f6188409b91790586008c0148f4722fe46040858031003a00bc31190a304020f5405a41318d4e1d0c79684f6816b1134310861f056e179c2dc83bd016a1a747ad8f2b22660ffc5c38599178d02d630f86210b72160422686bd0e6204c436d80b508d616645c5843f170d02d62c086050c061d2c1708133016a06ac0d485d509961fbc1ff87c68fdf187c4e446db8b022f3c5c98d190b322f62098ced30d7a08d47fc8131218e33e41708bc520d62e721dec58116ae2d2c45591330b321a745a28ed3046a431a100c137007a113407d8031003a00bc310862305860adc12b83f5083a01e434e869f0d7a3b4c1eb85e70b5e08ac1008b57169a2d142c288aa840308045c48b870d2610fc5c8846d1715080636d803d00c2188c11a81e304022f7c5e383c5077a1fbc3434bdf8d26))) (q (q (ReplayFast.packedGroup 6 0x2d5c6428451001e31d43f781af036a06cc5f68c71191231f407184c50f4521c6171887096af1fc45ab81b318f92d5e03a800f18ea2d5c11b8b3696af003c63a81a11d262c060708b36943342b412a48bb8d3a01f23d7c41721dd073607087f0801f06c40074189942e31f209cc5990455003e63781b318fa06d464481af18e20344007822b04522f6c2c082e119163b5436287570f5d003e0d98c7d035e31c400780d301a2032c0628b0103e607c463b833b063e07340c488ba801f1fbc0d080d117da003c85390b3045e31cc5b18c7705c208e45928c8b01120a6463c8c6f0be232145ab80e3035e41f4347400f801e01d60d88c6e801f165464585991902117c5f68075001e06d4644407581a208a40f48c7318f601d42d6831a80eb2fb463d8239073631e2007cc81098a322c2c081a105c204e4363872917b20fa403a800f00261a3c14f8299143231f25edc0d11ead2d8e639823916c52f6626283e6979f17c46424bc9810e1a3a5e2cea318e52efe683808918ed2ed617082288f5b1eb43e5c6ad000e1f2a5cec0e30d612e6e07a8c78972f06f40a04a19943231da5c9c4bf02ca321a5bdc2a3216208bc5928c7296e7106c7ff8e4496c7179c63c4b618b022d8464282a918ee0a8c63c82b11916018c14590a90eae175406a80d10cd619b464485510a752d861548c7701120a8c63c82b11916018c14580e508aa1adc35787110d9617442ea85bb0cda320c644850718e241f45afc31f02e12d760d4806305c6221c3918efd0dc2004411148878016003444348e984fe096411c88e896b30a3412c82bc96af113c2288c831a0232025a2c38f1a590aee146825905763cbc78b4b41898a295259fc1ab18de0524367c6cf17d92cf620c8c8496770cc47934b3998f61b0c6394b378be231e259ac06901e2035a598c3ff080232142a68c8695d312ec574429781120a5c3914b2f88a22cae22784551902320c64585931a012ca6147829518f23d3463b4b2788323eb2592c23518f60be463a4b1d875a41c258dc1a9161731ec17c8c6e960f179c64547c785160a34147829318ee31d475c8c8a8ddb0a3c072847508de3224641808b08a2019c37d87c71dea1c8c0d586ec8d9f1bec0338c7901ca08e401e807b0d3a3b4c5838c75051e078c3d4821b19160b8423a846f1912320c69981ab034e1b3c6374b078df631e40728239007a01ec35286ff0d3a1c7c1a9858114ee322c23a846f1912320c40984c5097631bc574c14d190d29de63c823901ca0a4c85982bd04b231da52bc0ef05da2fb437d8239007a1e0a52ac14118dd294e73280c301011f1e40986ed097e1f1a3c1c0e300f51bee1ff83fd0f8e2fb2379c2591ef51bb60a48c6e8ba71fdc63a81e901ca1e0c77a875708be019c1a985812166429c63b82af215231f40d48c6f045a0be463d43538dda1e0215fc5bb051a022483682590de63b7c38886fb0d5e174c1a982be948b412c0404a3b853232c251bc2a1059a18541338a371e4e31d463986110c1a443c069846f08d611b46458c810b4a32247ef858506ee31f433683a312a2291c1888235029e2fb251bc503030d28666838a1785e631ea506cf2706623b546384a0b882a2252464c089201122c68358c70915708cc11b8c7317da219e3fb8eeb19091fde3d487f197da1fbe0b08c7a8f8f321c0b38c7a8f53039414e823707070ffc678424d8a0e320a032c28f00ca1eb42bc86f903c2079c639825718ee09b4834824d065a0e0a109c003001a084a3c3cf4318dd0e7e22887870f063bd41cf83e48f0f11b4049806d03420a4c22885d50cd6141c63881a5034631f463782af0606035c0ec87f6873f0e7c818474b829631ea382d0b318ed1bb61d283a116023ec2367c1b718e11ace209885e8d0f12cc685905e8bd3035c81686b31fbd0ef61de8c5d07fe38721dec3f707f6319a1d1ca1914aa0d3451d4245946e29dc1a68a528403080450b8359148908061a8834f141507d650c8351069e28320e1c70514ad05ce5ba8b6f088a2c2209ec51902e504de09b8cf50886321209bc445021710fc64140b5806607d487383d6802b0054085813702ae05940a58ae515f62b9c08c84bf097a2bd457e806f016904de00a8af102170b1c085813702c62ba209bc2c70c3e042c18d8149169205545998069023212fc25e8bb3177a02d60da80b482170584085812182c62eea085c155166601a408c81490c0618245a4830b097e12f40d98bb3177a02d62388120804f11cc89a85a100660fca00ac2c70c3e042c18d82e1004e09ac0468015016a197c301860905920b0c12b815702ca052c09b853d0396074409e81c31cd208041888f45089a120c2ac847122c22d4c7368bc317c203f40718b9b01122fd2100c53d0c060bcc43382010fc214cc69e4201807a08d45c785f10bce2e345c984551fa9070e32f86090cc2181c434833311620bcc464806f0fc2208c11a8b45171212fc5c7413d8cbe18243308607167e2cc4594813d165621a419988b105e62324597806f046a2ce425f87f0827b07941708ed50d7e1b1476f8ebf0486070a09bc10b0c3e0b1c0a5816502ae0c6c170802704d600541648257026e2cfc5988b29220a079409e817f031a2cac76a8d390d8a0c7c75f81c3966a0bcc7f68b2e827b300476681a103662cac09c8b350d7e3b7c12141378216) (ReplayFast.packedGroup 6 0x1144192417180be322c19d8c750e9631bc0d180b101f60acc1568c7d18ee0c7c121817080bf0cec63a874b18de068c0438065190202c42c2845f00be0e1463c81cd0af21b345f682e30e2231f21c2c05f00ca320419d8c750e9631bc0d180fb05420a9463b8c7d063e0b8c3d086df0d9605c202fc06519020cec63a85850e9631bc07d80230052003c20f805f01b22f640e6835b01ae321463c82e308ce118c63e8c7b1912320c1c78f91186d017e0328c8108be0cec63a874b18de068c043806301623c1c75f838518f222ac2bc805f0f962fb21c2c74b18de0cec63a86cd18f60b8c63e80651902117c0d180b1010e018c7838757083e161400783848d9b01943668c80883f0194640845f067631d42c2874b18de068c04380b101f60b84347835b80ca32043a58c6f01f6008c014800f01b22f6406b8c8508ce118c6448dd719050cee017833b06b607343e48c7886b70cec20f802f06b6163a20fc0651902008c014800f08be11446458c8505623c0a19dc02f06760abc50b822886770cec63e8595083e01946408c8b0d9b117c2c7c74b18de021c0d180fb01621a3a20fc0651902322c22f874b18de068c0438063016203ec17086d118f2073468386af18ee1b2c5af407588ca3212032c6f117da107c2c0807505c21d2c63780b10062008c014870f18ea0b8c63e8c7b00ca02ac0d581a3191231c4238839120d634f463b8c7903ce08dc10e8ed30d3a211a032c74b18de01d43878c7518f60b8c63e86f117da1b3420f858105c2018c0588031003a008c014800f16061c440328c790f0a0e3c642837906e22f6433586411d9e163c2c986171916044c63880870d69019605881cd0d9a107c2c086f117da08dc4648c770e9631bc03a82e318fa0b8403286fd010e0df445846fd839a0194160800d19a61bf2388c2a5055631e463b81cd046e2322387c599083d1bc62108031003a294a366c41f0d9a321422a859319151b36018844d1f5d1b163a58c6f004600a400786c4883f00c420f83f28d8b3d7407c8c7d1e8a0b8c63a45a1887e09322cdc33118ed107e3a58c6f016203ec226847108d611946448c83190a06ac0458bd91dca11946428bd90e9631bc031844d08e232240d580b108d6320c04586ad0d3a00c425e83ef190e104420f8c7f22662fb203ac07508e232243a58c6f089a06ac2328c8517b203ec058846b1906022c3474075806239942cd8e610d461fbc5f6807518ea168463c8419190a0734899886518fd1686017800f0d9a0a8c2d040758fde2fb42cd8e610d461b1475f83f501621bc403a8c79015a1b3203ac419082601d464246e78dce01ea378c23706461b9e003821a8b370fd43a58c6f0e1e31f443f80ab016e06ac0d186cd191231c463c87ef0222044c5f686f118ea08dc59e80b10062003c58183f30b02166c1108c8b0dce1d0c388847f0baa14f471746f1855e1bc243fc74b18de03ec099470f8e9631bc07d81a902651b363a58c6f00c602c4018870f05460a941508c7518fa31dc0d480890d9a1c8c5ec8faf19091b8e37188a08e1f008c014800f1ea91bc63a58c6f005e2c0c0d581a3191231c42828111031208aa2d0cbdf1916168411546d1854600bc5da46cd8dc23e3c450435b85c208b2121c6d10e1e1bc436686e103ce0b8c121821b05720d6a433cbd9179d15e60e685850af2219c639484780fa0fd473246899906160468045a38df633c45f6459d88da320a19dcbd9190a1fbc5808bec864b0bb406b429b804600a400780d917b2035c2348c84831316742d18616816302c4145802f045202c414d8c8b053e062214dc0b1051600bc7ab40b3a1a2211c19d40b18516008c014802f001e31d4147829518f231dc0588f47049d02c663a829518ee0a2c0178255053a322c2378c8308e632041d284751912008c5948c85052a31dc1478c79053631f405980b101f600c400e8029063a3b3c198832518e2373c366843f18fe21fc63981e30d1200f47fd8bec96530a74645800f08d22ca262ec1ab17eb1d2c6374beb80c2114c5ec87230d4244ca5f2c0331a020fbc64184132111233e2dd8c76844f0b5c11388ce97bf115422f845b190a320464180930f092f168538bc48e0b06a40318bd917be0eb434e86a10e3e1af4099800b00262f6c6458027190211443c082970b021c121d6cbd9160644cc63f83ad00f20fd41ff8c810b320fba5efc1a900c62f640018009000a00f40998c730d8e1b0485887290b021e0464085a119162f6e22a829f0e452dee63e81a9029631ba191c237064504de2c08d01026d0f9e01f83a108be0fe42c083e50e521a9c2f88fd318f102e61ff845f017206b40d58c7d18de2dec2c083e696f70ffc22f8b7b07cf2f640a68c87097614fc1f34b7b8b0a31d41818c1081730ffc5ec845f00ce0a6404480b90d5a1adc730869d0e522f7c5ed858518ea42c46088c7305c200f403d8b7b18de131452887d097b7022414c845f00ce2f6435b87290d5a1a741ff8bda97bf019c5ec86b70e521ab434e83ff0b022f6e799878096c70fdc77b4b5785324212595d0b318e9068604482590df101d68998c7e801f2d5c642800f00ea2caa007cb57190a2f640078c75034206c40d781b316c631ba5ecc0e30fe11e8e8448c8280eb1e8c03a4bc987ee3efa5b1cc7d18e241f414d82e317910f9e72583e68f47)) (q (ReplayFast.packedGroup 6 0x43dc1cd8c7a8d5f320458186b321ee17b435746b38bda095c03a844d0fde2fb458185e70be2322c642866904d209cc63b8c7303ca02e42ceca3b191216ec2ce46af872a31ea2d1c3ff0f0501d603a8bce826f06ac0a68c6e80eb179c645807518ea16146408581026e416c641843f1d5a31fa09bc419082604dc63f430f882631fc3f78bed18ba2faa03acbcf0b0242cc63b800f0bce322c14c82a3112201d464087ef17da11345ec80b9191211b464183a50b761fbc5f690b118e600f4151822b03c230440308b0312122c946378c7b061e3d3c2828c7080eb0a8c09c80748b1f3a94115457996162d02079c0f316e514ae079900c863f11441fb8f8883e3320463a831f18e607c43fb8c8a863f0a3c0338bd9089a030c011800f0fee322c23784751906322404583a50df60c7c78386ad0e463afc34e8ef507c62d0425d82e1190e1b9c7f98bec863f06ac63787ef15d22fb418f881283e30adc37686ce83430adc64584751912019c5ec844d03d207c46398c77051a2cfc0d0413997ca04e223dc471070b0e141f9441f97b20abc15482b118fa31dc64581a901122f6a1c2c3a7075e1e8a1bdcc1101f232141adcc7b05c20be417982fb05e231bc3828c7c860708dc0e686a100f90a6e63781a90f0d04ee22f8c8705260734200813b18ee02241268c75115633c2126cc8708021b0c5fe8c7d05f231bc25f81a914cd04ee14981cd027642cc4558c74827710046788b2a82270ac42ca889081f70e9c35940b182ca31ea054c6eb001e0abc0588c770b7602a46408599204631cc8368c79045600ac5f28785190902c635e8d0705c20c0c5068c6e81531c743d34065804600ac00d802d0126320c22b8c810b261064843405f85e231ea011c0651902017c638802308ba115c1268c888047008c014800f0152322407d80b1191611d406b82ed022603ec0548c890536019464087ef0df62fb409d831f8e521a9c03e413b80ca320437d80a919120d6c02f8c7110260932089c0b11916044c63a80a91912008c01487ef22462fb411b8c7881630c7c07d80a91912008c02f8c71027631e47ba8c8506b61d2c637811318ea0a6c0588065190216145ae8c7d00521fbc84a83930df62fb423690f71a8e08d4641872718e61d5c13388cf0ba10c7e07d80a91912008c02f8c71027631e47ba8c8500ca32040898c75053602c43f785a282770194640811318ea02a464480fb004600a43f7900517da1ea464240fb86b6044c63a80a91912017c638874b18de02c407d85071906022c09d831f19160acc63e81a91e7d0c7e09d805f18e202a4644850719060d6c0898c7500ca32043a58c6f016216145ae8f4b18fa16ec1558c76827703541ad80a919121d2c63780fb01562f640e68c8518f21b1415382a10276322c63b86bf0e660c7a1adc06519021d2c6378b9318f5044e08982a918ee022405882a318f207343a58c6f00c60abc63e81a90d6e1cdc1588c8b0152322418fc05f18e2019464085070f4e320a089c05f18e2044c018801d004600a40178b03045208ac2c889188537008c014800f01b22f6406b8467190902a601780a918ea0a6c1578bb5015231d414d82af0e9631bc0d580651902131402f8c71016203ec18f8efd01120cee59d8c76863f00bc19d429b815231d40178c7d05360c7c0e68c7905460cee1ad83258b0208aa18fcc7d00ca320407d874b18de0a6c3e886c1015231d40d584c500c602c477e829718ee0aa4192429b815231d43688c79039a0b843a58c6f035600bc1168b61045102a619d8c7900ca320414d8c8b0b0a0dec3a58c6f0356131402f8c710162003c18f80890152221c63b8b5d05c231f463d838f06620dc21bdc06519021d2c63780fb05420a9463b8c7d05c61b8c3e8431f867631e4433831e85370cec63c874b18de06ac0328c81098a02c407d82a705363b94192c05f18e200bc044832518ed0cee19d87f082e316144558170867707343a58c6f0356019464084c500be31c4058802f046e05c42c28c8b063e022463b82ad064b05ec12a431f8e9631bc05881ab00ca320426280fb1dc905c680a8cdf07d1017e0328c810e9631bc0588087064a31e40e6805f1912117423d405f80be322c0328c8102e21144121c5e5190905c602f8c8b048631f433c832518f205c400781cd0e9631bc0d1808700c602c407d86af0d960c7c1708d3b06f50c7e043833b18ea1d2c63781a3064a31e40e6831f0b02019464080b101f63bf463d86dd097e08dc643816717d9090e1928c79067631d43a58c6f05c6090a192c05f19160cec63a874b18de068c0438065190202c407d80230052003c153829b064a035c07c8c8508a231ec23d868f19120b841718b4518f90c9602f8c8b0e9631bc0d1808700ca320403180b1089a11bc23a84690d6e320c6448c850e520e1218fc05f19161d2c63781a3010e01946408063016231e40e683250d6e1ca418f846f08ea11a46418c89190a0e161d284c50df60f8a18fc06519021d2c637800f00be322c63c8171063e0cec63a82e318fa0e1464484c50052008c06b81cd034602c40438063064a1adc3ac8a410cd614aa1c2c02900463e8c06b43258e9631bc19d8c75063e0b8c63e8c7902e2017c64580651902008c014800f089a117406b8fa319110c7e63c824382e207342c780651902008c014800f089a) (ReplayFast.packedGroup 6 0x31f404480a9190a115401b8c8107fe044c63981e90ba600242c085d50ba219b42dd8c89190641d41cf8b6318fd00263f78bed00be073403a828b0562322c1548c770152321401b8c8107fe044c63982b7001211540448c7b049a195c6a885b8806f00240548c8500ea0354432859918fe416c085400980ea0ac4645805f015232141548c7701120abc63e828b018e07343f78bed07ea044c63981370012054c640400987ea11540e687ef17da00242c08bfd017207a403687ef17da008c01b803f006a31fc1e3820c801304e4004413780be01d414582a918ee02a4642808902a6320409b813a82a71664187847b191104ee63f87ef17da017c63d81cd00ea0ac464582a918ee0abc1fa811318e602a4642845501aa01841ed83a1086a04ec5fe82f905f631bc20f8ef507c61314644867d1ef104ee3f78bed00c216043c081531dea107c63740a980ea0aa463b82b11916017c0e687ef17da02a41fa811318e631ec20c842f084a32046438c7f07ce04ea0d0c4191901044e01e823900f61a9437f8b58815302a479b8c80815302a40898e031905044e03a82a918ee0ac464580a908be0abc63e805f039a1fbc5f6806102260afc63941378fde2fb411c8c73022707a483a40a98fde2fb463f83fb015201d41548c7700be0adc0898bfd11d231ca089c7ef17da31fc1fd803f015201d41588c8b08be0aa463b8089055e31f4145805f022608e46398c7b02ca04ea089c1cd0fde2fb405ccb1b0d6102a603a82b11916117c1548c7701120abc63e828b00be07343f78bed0b02089405c8c831c0631fc01f83a107f602a480340b9991631dc04482b70fde2fb42dd83a5015224ac1fd8c7f20ea31cc13f825911e902a62c0845f039a1fbc5f68061047231cc63d907518fe0fec1f383e5190e3bd40a98723035231ba03ac06d00be07343f78bed00c2003c5818075190a3b9c641808b017232040548457074a08e42f28c7318f6322c85386c3189a0be417882fb052616042c88c7d18de185c0d487231dea0f943cc83f508020fec6448c8718fe2cc432b8600817301d4642806d001e119406b802d0b323e1a054c075190a01b400780a91912119c40b80d718ee179408940a980ea321402f87ef17da02a420085e5190e322c09b8293074a115c04581cd0fde2fb40308023001e1c8c77a80b90f3215e41f440b9852607343f78bed00c2404c34e8581178902a622b808b00ea321402f81cd0fde2fb42f28c8b052602a434586b10b0200f48538c7281531fbc5f681ad18fa02a445d407580be1fbc5f68b030172320422880750b0216542cb859119160a4c09c8009047231cc63d85d30d86313417c85d518fa0bc4637866d0c2e06a464486910a06320a004c1cd0fde2fb42d18037001200fc01e878118fe31cc393857d03d21bfc7ac820a82731fbc5f6869d0e3e0d4a03ac0b91902017c15b87ef17da003c8538c73007a08e42d186a50dfe29dc11581a11121017e63c805f166e321403a8c75054602e62cc813880eb2cdc6428c7900be01bc007838300ea11542278c8b19060a9c04980d680eb31e45838c7900ea02e463b8295166e32145ec87ef17da01840f380890e461b8445082e10706017c0378023001e0a1c641809301ae0a943578c7c850f31e403a80b918ee0a5459b8c8517b21fbc5f68061050e079e1c180b918ee079c63d8c7900be01bc03a800f016e2dec152838f01ae179c16680931916095c64185bb14750e0e05c8c77052a1fbc5f68c7b166e32145ec8c7900be01d4030844d08e211ac2398c891906322c143814b035631ba143c5bb0112323a05cc7ef17da02e463d823518e631e41cd828681732cdc6428bd918f2017c0378075001e31ec1c18f4901721134238846b08e631cc6448c831916022c863829d1d7e1aca1c1cc7b166e32145ec8c7900be01bc03a800f18ee022414a8cf90dc23afc2ce838301ae11342388c890d67052c7bb8c6e870731dc04987f90706320a2cecc7701122f643f78bed00c20a9c1528c8b18fa2dec5ed43838b26044e64585bb0ff502e659b8c8518f2017c037800f1e9221ac23587a280bf17c402f8c810fde2fb40078c850172320c0898c7701223d1463a85e71916422414e838310d608d46394113990201d464286b3022631d42ce8bf48227320403a87ef17da321405c8c831e721c84399805f001e044c3d38c8a8d6702e46418c810fde2fb464283ff00be003c3598c75054622440898f450b5e21e464546b380ea1fbc5f68f390e423b7c0f382950d22179c63d8c8b16f62d5c1528f288d5f0b8c52a459d88a21fbc5f68bd900c231ec1c78c7d16f60b8c14b86e1114102e602f800f01263d1463a8c8519021fbc5f685e719160a741c1823518e602e41638ce1059502e63f78bed0bce322c642829d070608d463985ed16060a1c63b80b91912167433482731d5640c22cec7ef17da0a741c1823518e60a1c63b80b909f63222143c2a121d5017e64080750fde2fb4581844d0d5e198c33386b30d82179c2f88c8b190a167463a87f322ee0a1c2cb85af0b4e1b14641846d191202e463b8a3700be185a362c7ef17da0ffc5ec800f1e723bd43a0847f087e14f463f83cf0a3e077a2cec257089a1fbc5f6829d070608d4639826718ee02e40f3859c87071fbc5f68bd907051b0616386b2850f341c75982868d67))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e004800500ea1a74375874b18de068c638800b000631d401b8c7901b203043f78bed0046003c0068c77000e2ce2006d09b03a641aa003c1e505750016005800318ea001c3a58c6f001203643f78bed00c23b64002803d0d1e31cc170805e800f02240438c77167631c2001c00b18f60e443f78bed001e001c63981e300120364060800b001a000c34e8ed304360b84375803718f20aec63b821d0e9631bc008906b0432068c6384007801a002406c803718f201f41be8b470007003400480d90fde2fb403b80750006001a03ec03718f20034005874b18de002406087ef17da003c0088007034606ac6388c8905da01d434e8ed300fa32043d48c8b1a5a19e417083771d76166a03ec0090e9631bc17681ab1912068c638800d018602f405d802300fa168463f407d80b60e9c01a81e1043a16047ca407580121d2c63782ed0356322406c87ef17da44cc03e8c7f0df610246408cdd190d001e01b8c79001a1d2c637800901b2030c3f78bed00c21ab43918ed918121a74370800700fa08741fa83dd0b020fc464040118e9631bc00480d90fde2fb40448087015e31dc63883970dc9003600487ef17da08dc5cd400b8e9631bc00480d901861fbc5f6806118fa06a40068c7901f232140088c7505c633cc0058c728023003463c801118fa1fbc5f68eb318e600f4004837b0e9631bc07c8c85035203640308f0f1a0e07cc63b8597052e1a841d6400d80221fbc5f6800d047208dc0548c7303d231d2006c00901b21fbc5f6874b18de31f40d4800d1d2631d2006c0110fde2fb4006803d18e6017e0f48009018208a2006c74b18de31f40d487ef17da018400480d91db2004463e874b18de002406080890006003463b805f18e607ac05480750d3a3b4c0588c4d18e902c6171821a8153002406087ef17da08dc1148c7480eb002406c87ef00ee2fb202fc0110e9631bc63e87ef17da08e402f8c7505c61f9202fcbbf002331f40088c7500be021c638808b1906022463b8b03216631ec2c8864505e2142430b405f8e9631bc0d4800901b203043f78bed00c21ab4391869d1dea02c402f807518f231fc054823918e6408c8538c810b020c7a058c2ed001101d63a58c6f03521fbc5f6806100120364356869d018602f405d80231606017c63c8c7b05e20bec0328c7314ae2194640406583d22c7202fc7ef06b62fb2008c2e10e9631bc63e81a90012036406187ef17da01847498cf3046e31cc63c80f9190a002e00586ad0e461a3c34e86e1000a00448998079044631fc1ff85811f2a3202005c00901f232143a58c6f01b21fbc5f68089001631dc099886b1cc231fc3519132806f03d4004c03719020194004847118ba3222004c03719021fbc5f6805f001231d411b806500ea31bc0d48c7d001e01bc83f8c77051e0734058869d0d4a3b4c37f8cf9057a1bcc2c0825718e63aac1f9407580ea321401b8c8100be002463a828f0fde2fb411b8023001e050417080b10d3a3b4c1108581070902c603a8c85006e32043f78bed00be002463a8237039a02a403e8c7f07ea3e82032c075190a019401b8c8100be002463a828f0fde2fb411b81cd016231fc01f84050d62084c04586888163019401b8c8100be002463a828f0fde2fb411b81cd00c20e9c05887230116320c05b8581042602e61fa8e5a816f00dc640808b190611ac7ca40b1806e32040588e65016200dc640846b1906022c1f78581016d02c63f78bed00be002463a83f5060502a601f84050f0501d62f280a9006e320405c80751906322c01b8c8108ca003c03780a9021602c483f8c770b76002463a806500be0a3c3f78bed046e32b467c410b80ea320c04580b7006e320405480b98b0243ba05bc06500be002463a828f0fde2fb411b81cd00c21eb2058cc7d08ca003c0d68c891f721544384853a815300dc0d04075806e02a4640406580ea0194642407580ea322402f800918ea0a3c0e687ef17da08dc3a5829b18fa00dc640806f08aa113c6458c8301263962032c03719020194645845b190602a620c8e5a80cb01d4644805f001231d414781cd0fde2fb411b874b053631f401b8c8100de019472c407580be002463a828f039a1fbc5f682370e960a6c63e8037190201bc007845308c211646428c8b19060acc7734037806e02dc3a58074806f1fbc5f6805f001231d411b828f006e321405481cd0d0a10040588c86815316140544075806e321403a80a98bca322a03ac0750b021fbc5f6805f001231d46378037190a0a3c11b81cd001e33c422f81710802010c46484c5190e31dc644854d08ce14ec83f870880eb017c0048c75051e1fbc5f68237039a018403a8c8b0b0a117c41687ac80eb090c01bc3db00be002463a828f0fde2fb411b81cd001e1ea40f883ff08a2322c01b8c7701220ab406b806b18de02a43e08074815306a405c8c7c806f002463a87ef17da017c11b828f08a207341ff86850b021ea464583db03e200dc63e82b3015202e46378fd7011e31c40d38c89018f19e473840b98566003c58181a3035631c4644808f01ae178c67784fd0cd102a60048c75011211443f78bed07fe017c1478237039a01d60308074806f002463a808908a21fbc5f683ff00be0a3c11b81cd00c200dc03ac6ad117500de0d48bf48013017c0e687ef17da018403a828b05620aa41578c8b18ee) (ReplayFast.packedGroup 6 0x8dc70945d1845642cc151827e8b4700c4010812a8b4301d415783bc8b3b016c2be8f848b370d3477742878c260a1a2b4ca4f0ad205f22cbc6670cca0916447857e840308041224591886217ca2c6c60f0c12185450c410d821a2e5a2bcc20b0a21048e091812700690c0e28b830285f703dc17d42b38c5e0aca0bac02f02e90c3e302830e82a701a40a9456788a22f22137c26f1d19156e0788a448a93036c71a4541858e2b52298c4bb10a911ee324847a88d7171c23545098a2e40d2264c0ed2015085e2e2821682eb00740ba447b8c4e25ca235c34321b511a628c855a88b7082410681eb10a51166074900a88ab103c7d3441f81d23332080c1a30201026e12d809a87d301541d483d287cf06e483f43bd8c1a2b821c7c1ad0cda1ad201bc037077a10041fe83f918b500de01b838f080e100c62f438f9c2a102462c4037806e385a169c2d31bdd0c3e305861301b10afe157822e84271574269830e830b0cec4ff82bf13d6278426b81851402148c1c74185867627fc4f0862b057e27ac26b8213136e3a742908185134e325410989b706960d3485e4185857e27ac10989b7067627fc4f084d70c563a74290864b0f3a1d7c2a487950e8e1b4c8908187133233b481588d1069619fc3068dab0a1605ac28b8185204e27521c7c33b071e27fa1f2d0d314d10f1e2918540872f171c7f4437b8a462012178c63907ba157410a858a843718dc6d74213857e27ac1cb89f30b6a271c23e821314020e5c4f985b313fe0afc4f585b5138e13847c988be84270e5c4f982bf13d6169c4fc821b0b66305c4ff8999121218a410a864d0f361e4c3bb87010e9e0bc44e384e106f61a044f0852107ba084a1bdc34b06be36bc4d342f1872e0bc210dc39713e616d41cb89f30b4e27e44f0863506f6172c4e383dd067627fc74f879b0f261ddc10d858d0a4221148228998872f0e5c1bd89e0872f0afc4f583c713fe27841f28a010a460e5a1f2c3c713fe0f9442e89f91d3e1ef43ca43e593c20f1c4ff82bf13d614841c243c78b5a27e42db8325138d0eb6291916c873f175c60b439794020e3e15f89eb0c4e3a7219dc5b706750e167438896870714dc7ef430f861e30c21bdc2bf13d6135c26a89ff0b6e271a1adc55d10810d4e68f8fbd09650c0e82e8e0320690bf62ae8aa685f711a400242bf905e20cc15f82fb05fa27fc8478f1b225207e217ec2fd057e0bec18189c703ba14544db855913c213642f2867b0d02190c1a5909e85fb133415f82fb10ba27e418189c709e613ac4ff89e113aa406c80f42fb85f627fc18189c7115e0bf219dc9c70b6616b44f989f9064b186c2ae8e5d10810c7e3ab85d0861f43142b6430389e2121415f85590a3627542db89ff0b5e16d44fc8c9113e50bf67478a0085e316d44f942bf85f627fc4f0862b057e1a52176c36d1fcd0afe15f848505da271a15fc2fb13fe0afc178909d13a90bc615f830313c10bb617d88af13fd0afe296853112120bec4ff82ed05e20afc3cf871b0be620bc41982cb1e8e26dc78a896885e32784419882f036a172c17d89ff0a420bf44ea84d30f860bc450042fd8b960bec4ff852106061f0c500867505f90c0e419882f05da06d428d862305f627fc31584d9138e16d42d781db03ba27cc48489f9136e19343ca879f0ece1c6c6098381070e25a415b8cd90be6269c816834f14010bf641788330a6a176c00842fb8b6e271c17d85b313e50bee4f085ad13f20f742ae863510821d943b8858b12120854385899885db0bb450085c513e6186c2e389690cca14844f0863103ba26dc50087ab1de21b5c1a590a5069e269c16a833502d605dc46088d085db14d4417883305da0bc62ed867500210bb60ee82ed069626dc2e289f30c363bba176c5c513e61c244398fe713f21a5c4ff42bf912e278201bc0371c4501961a18064857b021403080db1af50aee1198ad2856715842e6858884cb026437a82648553186c30e8a80854f159c12a429b851209fc19f90f8852f155c52d42959db60eca143c30b061a0abc2c7424d855e08c2121c55d1361086610c867e84530b443c642259b0e0fe46c2422389ae225a110c34f1e0908762ca88b2843718d43a78771109108661ce91230cf9084e31a84c90b15082e0be81bb0a1507ce3ec8d1c83e3025412d880883cf0ecc73241d3855e3f220e6c9c303430f144de4189a15e06241df892683130f14857417184be096c6a0415381de20f209dcf8b0cfd02b6390869f07c602b403c4139869a0d64530413788323e9a099c0610fb9044e05d80c503bd042e1a1800a81b30ecc1f740b78bf21a52058ca09142902be320863b0b7102a60e0870880fb024c236909280eb183430a830a80cb0b1c1ce405f98d631b43368c56806f0ef42028c6080470d1419e817c802314cc893400f899a342a004c34100110036269911a8013410c00487388017171c89d4009996e3c42003c1c10a75001615990968007000c00480f50f8e31e2001c00900062cbc17640038016000c63a8005142e00243f78bed1d6a31cc11c8b9a800b001403a86a50dfe1a7438f874b18de068c638800b000631d401b8c79000e0bf4182800d1902003c639833b001203645ac400f80120bb406080bd0176008c58181e900ca31fc192831e801b0024176874b18de06ac64481a318e22c0c23d85050311)) (q (ReplayFast.packedGroup 6 0x81a10cc361043104e60188868824f049c5088127027228fa093c685069a245c510400d801a1d6475081268677186c8604127824e270c4d5861b0cb61c6c1c388fd05722572093c759024e270c4d5861b067e171c777878f06963a0c2e585e70ade0cea093c00d0eb21b0c09341b98a723c6c0dc87cc824f00343ac863b0c4613bc82e904d1426049c1e9477f8c4639ea3acc75913911da61cb819e8eb303344df45bf848216fa10cc643062608623abc7650ef216fa130c26109651d2e5258a5f069a287a3a3c0c11ca11ce639c87418e82110421f8cba8e8337942228cbe8e7333046fb84431bcd1cde29a867e8a3f0eec28f46c194260f4a327c2d906190aa676d81e6847714dc34042138e0a19f2006c00d137907360ff8c13057208ea006c00d0426270c154868d0ed21d240e685ad0c9d07360e68f408033006436046e380321b8a369c0190da51b4600c86d08d17006434541238032048a1f3c01907cd086600c821880fb006403e401180320042399c0191dcd001600c80048bd300642f4472b80324382125c01904951c9e00c90368e4300648a3471180324062387c01914f10d9600c83648e0b006481647018032448a37fc0190efd0b6600c82d88dfb006476746fb803220f237ac0191e911bce00c90948dbb006483f46d58032422a357c0191a7919be00c8f468a67006480841d58032075224ac01920090b2e00c82ca81af006406b4035803200d2130c0190929003600682610c7614cc21d866f0a6a006440f91268cdf13cc0fc85e50c5b14542ac45f98ee62a9a006c9c913860aa43468749001a26fa2f1c52f224109864de89c3055219bc15489c304c2145486c862c86af07f470d42618552178c13089c306ae17e4316466f94c62a321abc63b0706187c297867f10ba0c8c0dc817d093215a2191c52f1172443c28742618bc6268415483231502073c28c905312e2296432d86f7150a248c0ff82b904c10c8e0e785e313420aa44e18357064617e63468749217e26fa191c51920a629744ba8a93124a07fc15c832311250d5e00c863b0a5e43541ab45e38552084c5408a870ec21e542fc8a7f14fa178a2fcc52f0a2a21745418fc31d3e28742668643040d17b645188cb0149084e1548213138629f41e2868d1dba1d242fc86950bd9193e54890bf1515084e297885d0425192e7fa850e8c5b0f144738a92816f02dc76e45ed952a42fc54745e38d1a20543cb85211d3e217454144b784aa43e4155867c870b433c191c6dd0edd0bee768828485cf18a485b4213939226f44e281cd1386084c4df40a7814e1f9c02884b6859f2a1c1e28a96853b078483b4207803214bc86a82fb019f14bc33d40bd9362431488d404394b617ca00cc04300320c6400c832305ce02f432c406d853a1aba035c3a10f61006600c87e0804b37c46ca85851c01006640e806b0646209402182e700320c4c0678517059e20d4316864b0f3a1d7c1c8872a80330c8c41a8043019e437417388250c5a01b4325879d0ebe010c00c80250a86148433f83930daa1bca036c82509ae208a035c3230032009403585b5041a178c379406b80d613b4456406b808601ac1c88313070901ae103804300da01ac3798393060e0e1619182cf104a0b9c067867f0a420e1444d862d1d39178e02183930bce17b41cc86030cfa033a1c2c38510690b961198aec859f222c1724207803200941038043068600640129001059d028e1ec80a28647077402142238a2e412209dc2351a0501be769869d064501a62e48fe8808701a42f1804302760c5c41a86f5104e207427684f1104a18a4327882080d31f84411806f104a009400c804302761bd4106831700da01a441a822309ae1e7c38d86fd0df619ba37ec38710351bee0368069047208cc619406f808604ec18b85e30c6a20d440e806f00d2121421a83bb0dea209c40681848bc7178c41546f58b6a2072378c3470501178e2d7881c827704ec40e45b1815601e209dcf730087206c021861900da01ac09d830706963bba09dc0430c5a42da066c62b216d010e0218834819716c468b404380da01ac02183bd2282332c4f78e53017b13d440e40978de23582021c81b019a032c2db80bd06f2025c2d6804306a243ea021c04300da21dc83387e8812f16dc04b412f8c7a196205ece530c76187c06580bd003200942d984f3025e148409d81f90bce178c0ef820d1d8e400c1a082888de701b403488568de316146b446ed8a361562375c239186518b6315862d10851636155858c8a3f147c25c46e781de058c44a84b88b7b415c2de46e58b76370a371c08f1fb51b860e683bf13a11b7e05d80808dbb1bdc13046db84b2326a366c04d0d9a020406090a703d23cc236bc33f06651b562da820c8d9b16d436646d38c2e1b4624c8497006907ce3ec81f31926111469344d389a6137449d46cf8366077a366c04d1ed50bee33f82fb0ab11b1644c86db0afd1b0e18b863f0f89014e029820c82f712242f9411582f6126408a46c18122338a35ac4bd02011ace1ff886c8d5f036c67846a5867a0cca34bc90d03fe25b2348c4750be51a2e33e91230cfd0a36044828d0e45128e1e284a31361102e2688e730daa102a344c34711a51a1648b8a4c8c8b03bc7b246399ace371c1198d948c0308dc0c445d5811a09fa1bbd10306ed174e14780e522a6) (ReplayFast.packedGroup 6 0x11ac4138845069a1f744d343458c9220fc448839f068a0b9c4834345873e0d1417389669123224486188f8912320fc448834583fe0d12448d0c312b120fe3248129107e0e7c46890b6907f04a486189948a3f133428f46c595f62ea411c8b768c93348481e90b68a7732dc29d44df86ba271a1a2c6191cba433c0c242d987822242126cedb1a1105d61a290e8816f137c1df80b68253169c2da8649107e209c3628643205e05d486581290e4e09343cd83c905b119264fc86488d8b1b1441f49f983a220fe73c84cd08f62784413883f0fe527ce1e683c9094a190c31082d90aea185a41fc6430c420b5441f84911ed21e6c73a89250ac60f344f5494780a2251a4f7c4eb0fe527ae091822293c316d473c90b70c5618a454584df15491ec63d886ae8c93192453e8e7888f711ec85b49d581aa3a9a4e7c80f1246308a143c611050d271e18980648fe71fcc826905d07521e82362c64906fd041e08386c4937b45bc5fd850c936f38e443f49a7836a14ca348c53b0b3e1a424d0c35d2155266669089ca92eb359c62582391b8d13662908e9483eb13642708fd0824f02c409383dd03e925ce67f8ffb04fd25c6333828889b3276c26c89c092d306ec06b49519aba362c1198dbc929f05a40d88140929310a427b4947915a3f1c06082548f071e0c12a493f8b6a0dfa498c5150a1924ae8888d5c924f179401b47df811a0f843ef49258e4e1b4a3efccb30fbd1e061b7878091ef3cec42948bd917a026447b4923901e30bc1198c3c914f229c3be47578eae433a48cc7610e0643c248bc5d70b5e2162484c637042a44f460948f5a15a12da2efc3630bbd0aae2e380c105860aac3fc48e984660ba2473c1ff113517e62af91390bf1238e1e2915689a702644c044cf89a625244a184cf126d03e607c848a91bf238c46e84cf11c1236e318862f158920ae5548ab707ba2a1a167c8ab059d165e30d8f60849b19942cb857f011e1c9a118c231049a20aa405c80b10d1083e71f820f0cf904f629c813c91a318ac3148ac48b1315742c448b7916e1fca467c49f0b9a44e43db48cb8c36455a464c0d50461231e0d88352911b2324463888c9193381462884011c11231e20383f918a5230e70888c31c0e0ff470248c387f2100c70648c18766397c84048bf81aa43fa45dcab9156e173455e43b98c1a182c1dc48558c2a2152058ca2f01620d645048a42916322c41fe840918c922c663484011c4d22be1e08a24915b253c14048ab87820efc55a48a99452283c1a78351140d228624b83b89137186c883488d98ae0fec70748819102223445484cf1139225e837850c912717142bf4891877e2aaa372c6e50fa5222e2be85b8911334546ee82e31b2521e6444887907f6101470648899c0e31441ff8e04910f2c9c2d2487f8b8a15942bf487998a60fdc62a46eb8dd630b241ecbff107921de6d48da307ee36b243ac02107dd1bae6c783ff1b250f8637583e1185208dc6ad46eb9b121bac6a44873985235dc1ff8d7490db0f3c01b486b879e0b4a160c28f05811f0e4a389350f862542433cd6107fe359240ec3630bd11b96372823710391b966da86e51b910b06070823700ef0b04776807690cb3ff411b8da307f636a23f1cc25185616ec60e45bd8b7a433a169c2d30fc621d462448558c260ee2424cfb9212207e241ec83d1bd1211e0ff83848fc71f8c1fb8c429087035477d483d98960fec6f8456d8c3a1e3c3b583c30ada17f476e440b877e102a251c55d0945178e1df83dd081504a61e6812904450c8e39b86430a2a178c29780cf0c9611bc21e8323006205f241ac643019d20ce248881707521442417c2390f9520ae158867c904f430c30c87610f2a3e0432648258ac2173455348238b8e32ba17fc60f21f20bfc33e48218cce1994672481d988e313c2dd8c389037038c03c47c58f8a273426b89ce902f124450287cc902b304445985f28f5b304411788b321d9163611b87ac865b23ec0ff895a8137036c04d40b583d202d20bac03102e90bfe196858c821b0bfc08642bb851e0aea3e5c0611db11bfe7a886fe8267038409941f1856e07c205ac01f01691a1e2488686866f03a48a4424b866e092a3d1c1af0a6513763e584dd118d1e863d0843d01a6417c3d146d586d60da436a480b806210f23e2c4dd11851eb6147889e82f305e43d645c18686171c3e285408747061c28741f583ea0e8a29ac5c11fc90b7629a8680822b0b7408a438f88c20e3a3fdc4ed20b91fe63e282808fef03a414247f38f4241323f8c75f15b500463ee86430e6e00423f7c62b0c52277a3f4c80b1f7619ea3f2c64306260c223f0c62b13991f761b685db1fcd1e0e060900a89a7134c3c14389871219a23ecc12311111f461e58e3a8f97237c46d47c9a062061a3e3d0791d2d1f167c682848f87410449f47c185463d3a3d8c0c301a6077a39bc64306de1cda3d6c6d10a251ea628a866880eb01d42c747a38f9a11b43d0c4910a2e15e62bc81050a211e7e33385788f3b02fc81d479386de0db43c9479b8c46124430b4799804210f23c9c481090e035a3c6c50b0cbe185a3c3cf6306111e160b2814d06191e0e49784d712610a9e15582a68f030db406b4685892e126421e88690a1d12ce29d81bb0a210f4e140805305090e1e73584b2869b211423a8c16800b076c00242078a2a))) (q (q (ReplayFast.packedGroup 6 0x13dc52ec5b3079d29462dc85f114a1296e4df840114b5115617580591f3d0bae22a8d9314c236541758a71138229ac6c78a5d074e11546c98a611b2a0bac29f8fb51b2d29c60748403081236346168059010129ae5308d9508aa364c1fe82eb0953299c4df42eb94c241741fa8a611b2a11546c9849b01d212a42168413185a363c4008ca505d63f1a400c80114cf12fc50348018a921a8c3a9869d0d7a29642718d910a7e365c0a1850710023412531c1b50dde035c2ef81de94c312b452ecd8d08aa364c07481250e673f1c4d5445588aa36343998d9101d204947e3883388863292399c0e908c6122c8a6883308ab109422a44afa2c6139222ac0e908aa363c2568d95095e01645c190791482343c3998d971b2212ec7d28d29194a296452dc08118592966200827890030404697427b880212fc13ccf530a9109c612b825b04be35f413d8d4284df0df461680e3010e2e0c13888010732362c6c18e25052235f45ce88570afa09ba138c05501d23af46a18fef04f209c46c188571a5635f252bc14d1a09295622083a91b21051625f81451a09294e2228d8c94a315f442b4a3d888a364a51cc441194903a607b8d9301d2329450080f71b26030c2228e7f1b19281e0a18d04940311046c849ab888a32924ccc43f1b2124962f28d989243141c69748df88863642386c63b03f23f2433e43218e1a0c8243cc203040a24921b5c51b226d0b761b582dc90e70924142486d9e4e1f740fb834d108a12dc1078311037e07ac299846a8c9321b400646378c6e18bc51e46198c3216d42d38f0b0c9104ee09d83e08de3171c378484d8c36281a174c90b1fe225aa084c63305d204247454221909a08822fbc5f700c9086e1ac821a909f0b5436b47f38c36270a3cbc873184e10241fe8c228e9703bc726464d808616cc2da864c8ceb0814125464d93322722324c64d1e1218a454d45f783b20c6a2e9d119135516a610282030069137630586130c92445a1dbc4dd11bd0ed66b28c491b2637bc6fe823512410cb62da85c5065a15fc7238ffb0be50cb67758e4f0be5010e04985c50c424434196803300620ea41db83b50b6a15fc2d485b30a4211b488084fb0a7214bc885825719b219bc02186451fce179438487dd214e17dc183814d0fe629f46258df91b8e36542e98de88bef055c0b28223006e29f44e085430eba1e5c32889c880870b7c30b8675008516a62e2857f0bee080c2da832d076a00c488f8681030e179487c85e722161d2c1418f6510a602fc2d4474b8b8a16cc43c831b104e061c2da910d109e0b4c3a5487986861fda427c5c50afe169c5fe85b30b6a443443c8a01109e2712500c8271259213e42782151319213e6cd8d9d088a362c653831b03b23e32196c32d087917de7559101065b40c4237868085772a6454f85cd153908ce1478233199d078e0f182bb0466456210ec32d1365074e10e81d28a3f17dc28f8e7884a3067c1284665940223f2036cd8b1882376c65c806d1bc109ee0e8819f21e5081e81982068247199c3dd8a2d1472287c1ee891506860c6c1a386650b7209ec0918d61109e363c52184c91029213e11a8233188a3fec6e04123945a28e41ee83430636245413d8665109e15942bf8de30ac60efc5138123104109ee139827b17fa15f46e08cbd1b1e378c11b8445188a3bac6f742a985523992526c0c1017e0dc2525c593212128ee2d9800c92471af438f84c508ba2944349413b827628ec5258233124612fc6064a4b984612fc6054a3b901e08e411b8cfa922306cc0da8f1a8fd336a41198d7487670ecc3f4413b947612fc67e813b181d243e487891083a73a0c0e981f8948b34248924a439a0e304413f4a4181823f2a51fccc91aea097c6e84a3b9246355a459c2bf11663a0a51bcfb9212219ea517c3ef1be128a628c8896916b363c22e8d968dcb024c04887ff0dca22d2510d0391e320a1250bcacb142d099646b826512ed287680f8a6c943343bc1f890912211285e49689371422250a132c2b904c9178e23e85e2942b14cc144405d80ba15fa509c34307261fda2b2c5c90aca080c2bf47f78fee1fe2508c3bf1511127e291849e816b171461a80b504551eee7dc8d0107de0ec4285449f8c62127c3dd8586941f135423e8802941b18ac4ee4a098922188c6758ac08c9f01340a8864e80bb01743934a078c3a27424d3c1e9134d28060ff895c8bfb3b742fe833a93ff16ec6a740758c7e187c03a830691c7173434d43e58c36238a1adc3c107ca0d6a2fdc48f09a217ea4fcc5330509136624784d890b727b473789d6902f190c42d43c5878a205a4e3d08d0309269e63190b10be525660ec8178928f386c0c2485b86ce306a2eac0910ba9177629b85dd10b51f063e08bd491a300cc83d489184120d12246c0cd02520d143f08947091a22446908ac907020d2c85b870911a11236535848d14e1251e41380cd1a421f840948323159124264a38abe9123186455747e1830a1f8441fd08d1cf20eec419c4cd20b91f8684690b7078a1f822fbc6191e1a17dc860481787822a0a17fc55d121107de0fb82fe8d67145c41945c18a2e205a1d6c2370d650e3e31883ac801f003c53e429f853e0e3a0bcc2c70b81031606281788fcb0d843f246b388a21aca373c1550dcd0f1e31883c68f830fec5e646498f820c421a2c3450c92) (ReplayFast.packedGroup 6 0xa5a034c085085201540748ed71fde0ea41e8806907d10216028809b194a051402480850146363420a81348147028c0bf81031a5e02ac6cb81a700a2335407f8d951f2e1ae4364816e8147026c6528145009203a476b4085813632940a2804901d23b5c0558d971b2a363c25d814500a233540818d2f01fe05fc0428d8d0146364c06f81d6828b02ac6cb809b194a365421b8b83185a066c0d780e11b26360c8868fc11b1e10040a28199032e17ba0a2c4bb00a23354264848d1b1a12742578530815702ac010903081572fec6c6805119aa040c69780ff013632946ca80e91dae05fc7cb86b90d9205bc05581a30d7634140a48c2c8207051404d8ca5031a026c65284370206364c14181af985a038c0cd4103813632940748463035e05fc08141af835e1404028904d01d2026c6528d9519aa071c76b88a309923e3400e8d8d091a05f424e88dd067e2b0a0e3c09b01730634652409b9b2a024c1388c2d0172363c2008549013609c421b81c7028b141c6cb40b9886e09c40e38d97185a02e40a2427184e20ebc7218271063a28f46c6431d81d2282a138c05104e23634051804084e3363c6ca81491a0a12fc0288cd517020fe41388445063a0104866845f12490c7624e87250ea63a24271427190c6398c29841c7985a036c0cdcd951b22014466a8c2d0076066c2658d928337014466a8c2d007603a4231819b09160fd403c869d0e3e380c6ca8d8d0a6244346c7419b88c630b473f8d9500a2335401d8d8d080e01e434e871f0a62066c6c741959ea601e20c5c48b0a360f3a09ac3a91fd5037e1fe80b91b1d01066c98a531b26280406f83a7026a36546c9805119aa01040c58d970a7e114c7ea8c2d009e10547f5418b81be02e4074818b028b024c0e3854881bf04d46c980df00a2335402084411b220ea48188d931b1e11446ca83fd1b2e14fc7ea847f185a1cfc49181491a0904d66c98a53026a03a42158894826b364c61684451b1a04d42a4869d0882364404981451b1e06546cb81c78a0e026e04d8d2e832b248c52b41458822396a09acd930dd602e4500409b80a233540c080ff0d3a1a7c36486a9013605ba095c463085e0a5a04dc05119aa060407481a7034a365c6c5846d0df61abc04d410581d23e9c687914282071e6476b40a38752013c2138fea810b14c48398f9680b326646c9405180a201646c68103010a363c23281051cca02146c780590146014409a83b120c2168a082c4850269040e3998d92820310fc6c9408580b236340518d95026a14f41fc80850936050c68284bf1cae1d4438f86bd1246204c0808d9712423642042c0851b260f6c09a81431a0a040c2a888b4820701440518d9500b236341fc81350a7a12fc7df87251cc21d4c08084e71a5e12340828898810b01640428d8c80b305146c981c71b1e028c6ca8e47185a100405181451b26391c6168051099232940e38d8f00b236542a4869d0d461af43a98195093604ac08181051a0a34bc25f8100832b028c6ca81350a7a395c5034145838e363c0a28271014636541fe805900a204d429e8155185a0654652854907ae1a8c3a9857d091a299c273427180a203a41d48d91201628e20a2c49b1b1e051461680a31b2a0ff40ca8801194905166c780a31b2a0ff40a281d7885a26fa0e3c1c707d6364a0e3c195194a1104138419581d201447e340a3814606546c980851b1a12b40428d8d00a203a4805912f14aa32920cac5570269028e2788134810b1ccc028cb83026a021465280e900a2028a0c5ca0b1859026e6be809b1b0502160aa81951b1a05fc09a818b038e075c6978a07034602142a885571b2e365435a86bf0d963b2a042cc2d01b601840428d93063a05b4228844f1b1e36442098e5a863b364c616869d088215246c883f51cb61baa0b6c1a30d7a1b243568ed502da0a2c1aa82e1063a0dc46c542eb9b320a4c6c14195826a06546ca84450aae364a0caca07032a12fc6c78135088a110c6c98d910337121472d4195826a066c39281951b1e110c138d10d1b21066e7308101031634ba0cac8510a62364c2a88d96826b06540bf813508aa0fd40cd8ca5086217c46168d8304e21e420cec7c510b5066e0ca819b0269065609a82eb032a168c892419589523294175819508ee04d42548ca5033701446dc819d1706066a23bc10308ed12a625488df1b1906566c8813508aa0fd40748d05085e10642188d951b1e30b425f819504f226aa0cac4a91b1a110c0ca8ca489531154212813487c711d406b4135895236346c984550286341409a845107c504d62548d8d02b2365422a8135097e0f8e2098d8e826b12a46c6805905d60f8c6c78135034634bc0c58ef887c712a46c6841308a904d60ac8d951b2611541fa800100261a740aa881b1859004e38f86bd07c6004c09a44a99b2612a46cb845302b2365429f81431a0a12f40d5852902aa1d5461686a122a512a60aa80e905d611540ac83bb1b2a364c21a84a908e2296c72988810b46298c7dd473381d21cca4d5cfc7194912a60ca89aa88ab05646ca82eb14fa11546c68e53095229c46c98a5b887e364423686ee8953365c6ca84551b1a05540a18c2d1a0a101c25e89be88ab03a402c84551b1e29846ca84a91b2e12ec52d44a994c20bac6ca8a7d08aa363c5388d9307fa12a2538ce5314d7119c3774a6185d6)) (q (ReplayFast.packedGroup 6 0x20e4002409783ba04a408281cb03b6169c2e2860b0c8615fc2da88151d5a0c6c3a580970bce1c1442b87fe812f0c6c00785a713f601e404b8235121504162e285570aa2155409a82070b8a04d40e881dd0252169c4fd85550aa2155c24184850396076c3108105023a39241818fe1140617c42f2811f137104d68928e030257158c2bf411f8c423fd466c832b064e285c15a82110d1a1d843ba871505663c544c3411d83a2043e2aa855109060e8c3428930820b20e406b406d9822070c1da80791256376c1ff806c820737246b48239189d0406496897711ae297c04c82b9161e0992074c55501d103fe2a980e98a9618b206fc9fb12860f7449640dd8f8624a2069c235012d031e7cc88f881731a5c4fb40ad85d22daa055c3050b1d028e2e381770a32336446687db0c1200541c184691a4a1b546968ee8813b172c3ab409b842a003a043c957123e128448d4085813a0a1202fc88d00be387c1fd8e290cda38aa03ecc4f046e372203cd13f189d016602c80791555016603e85b700b101f602c8a7f0b5a0c9455640798b660162034c23f12b1016602c8ab080cf0b1c2e3834306c20d3442286430fba06d443689f880b342dc3158aa080a316b4459404988263ab2022c90103fe2582020c6290c6d003e02c8d8d001e01142078d9300d236442208ca508b20e9c02a8041185a0fd40288cd50076038c03c869f1d8205fc20f8d2f01fe047c24d804880b3011400780691b2210fc20c8d92808b019c6c9800f00b2399401080451b1a01a46c880e91706110c0438ca480cf01a46c880450a8901660228d8d001e01a46c88465020101160288cd5008230b401d800f074e0fac7328d93089a11c46cb804507aa3652022c00f074e399442f8ead01be053400784711b2e010461683eb1b26038c6cc844d0b02014466a803b00c201a46c8808b1a0a06ac02c80451b060a4c14f8ca10f961a3c6c5866b10ae0b844218e9b0afa016c13681ec80b3010461680e31b3201a46c8808b1afa1f4c14c831f1eed01166cc800f08e2365c0208c2d01c6160403080691b22022c0748045053e362a022c0d301aa0e4c7ec87fd04d209ac42e8a211e4222fa020c00f063a01647238d8d00d23644007841b19fe20ca007c001029230b40078d8f080201046ca400f80a2335401d804502fe003c0348d911b1e0e9413c80ad194a3b040c68d2f01fe0472022c00f0002363c0348d9100a233540228d93029230b4375803b01c60652022c00f000201a46c88d8f00a233540748149185a05346ca8a590802329440984c90e4a36343a9849d09ca3e34246400f800206c46c7806900a203a400780411b2a12ec6cb806703be01146c984670b3e41347298881076e0d9403e813f102e0864523879e80fb06c40288cd501d205040db801d1a5e060476b8ca4808b003c02240679b1e01046ca84bb1b2e003c2a88d93008b01a46c8843f1b1a110422c8ca480830534000400f800205340228c2d1b1e01446ca84010976365c007801d129e07440e78041148e01f2020c01b000206c4042809b194a364c02a80a31b19003e6c78d950976365c0228c2d015607446c78d95080200040d8800f1a3e0004087805119aa00ec0d880691b22363c1d280670116291c0428ca5011a063404d8d2f1b2603fc07180a300f2363434e83ab0d06078401a400f9b2a003c7298a71008202e451440ab839e00040d880690156347c0db85190a2102ae00081b1008a363c6ca84bb1b2e0744616840100a2335401d80691b220e94033808b027e01f45238085194a02340c68d2f01fe026c6c9843501c60eac03c829d0069026e2cf836d0929021600081b100d236446c783a508ae03a4020854908ce167c34e86fb0cf21c743e9843880fb363c6ca84bb1b2e00040d8807d194a01042cf8519223a1f7424a407d9b1e365425d8d9700d2063469f851080930cdc1eb40458292000200bc475018d004e19890aa8003014466a8d0501fa01a46c88d8f08ae03a40008d93002e36342218ca5002630b43eb809b1b2e036c02284bf010901160228fbf0e4a1ca473086a70b624392009c05119aa03f40348d9108ae0124141841f02c605fc6978d9503460fe425f8f9700261ae200bcd050002364c6c780e9002e32940558c2d084e036c6cb81ab00fa03747fd8d8281b71544687407d815630b40b18d95097e014466a80fd00d2364422b808b00f902ae0348d91015609ec6ca40ab81b6014466a80fd00d2364422b808b01d2108c2ab8d0f020a365c0d5807d80fa3b9200bcd050002364c5c18fa9099100060288cd501fa01a46c88d8f074a019c04580e9088210fc6528d8d00aa11647f7841f02fe066469781a30156038c0728c2d1b06058c13582751b2a35f46a184bf0002079400b40ab8346014466a80fd01561afc365816e8157068c23c805119aa03f40348d911b1e115c033808b21ca1a4c25f8d971b2a06d40b18c2d0dd600ec03c826f02da1a72051c0691331021e6dc8fa71dae34a428e4085885e365203ec5f10bca0baa02ccd8d00b201a6042812b010a364c051808514ae114404280df00d236340558c2d22a61a7435e86a101c6018407486931b2e141c03e8d2f0516021c0d1872281bf014466a80fd14ad02ae0b180848147363c20e8e5a81371a4c26286c70e523efa034c069194a010404284630846) (ReplayFast.packedGroup 6 0x22c044826f0f2a1dec13d882d0b86061213dc5a7105109e62d38adc84df09bc13bc0110ca109d646684fd224109ce30d865a84e313cc011426f906e16cc41841c5838a1caa0f1c58503c509b6792828884d7113c23f426986361ce2132c663115a198c3c18abe848b339c10642339dde1eac53987f114bd086611590a710fd08462ae88e6840f2ccc334404f8972013c13041ed836a0f8a029c1e900a5076e30f863b076506566ba8d7107ee35da0a2ce3118060afc35241398af6076a022c04513b9008e18c8022825f0a24026845a804707b42d9802313ba240418a89911ca62794097896102720612097c343058e171c0c285cd0bf1008e2db85b303da008c47e890503ba0d6c0ca4023828a16dc2d981ed0cb218340978e53062a07740ca8523040e082401182110aba08cc26a8219042a3e6444d423391ce257210ccdb11a923ee45fc8664842326544e1821507ba13546d48fb91b61008e0118124840f148c1a182c70b8e061424f88cf138505162db85b303da04bc7298315139626744fb83dd042a0bfc0a2896c8047199c116822f005e034401181dd112d07ee1a1839d04ce1a920fac3ef07e200cc46441ed83ba04bc0f685b313e107b6097819503da07d426a85b7138907d609781ed1ca627f430d9115032907b609789de824b0afc608839c82471abc34540cd8c362412008c011024a033400081d11a422b3c0918ac88023049441381d1091a000485c8010824b1f140c281fb024a048c0f681f5216e16ac3f741fb83f602dc27084d7137e12340fe85b5030a386c4ee41fb83f6147c0f641fb8fa207d20f6ca0d216d079638280d70cfa0a942f941e1980e31220efc84905a5076e2e3820883af3e0c21e40e98aa603a2042c347010907565fe8a42834f182c0d341cb88da061a0e3c62b0e75070e2db8a3a81b703dc06d411d8c5204720d8c03d105d06be04887de834f181414341a38a2a26f20cdc42d12e501be01e806f0465066651a8a30832f15f4805846a831b2ff47188540828b019415f800e816f06344e0819513da051405b8058828b04d44f48145032a27b441f8184832b04d42d689e8831b04d42d789e882fb17340c2416f8696213a09ac16f032a05f44c981850ac206344f388410eca1dc409a8902831b16cc0b7417d82de16cc0c2856102de279c0be805913621db43a6818d032b16dc4e0418d80b240a44ed417d8d8605ba0bbc36f0cdd05be17389ec82db219c61041458b4e279a09ccc1320c6209209ac2f113b5048e1ab848c823f0cfc1618872821f195c61d410589a62382067c0cf021e20d2067c105019e043e08290d50bb20012067c1b303ba14bc28a80cf0c1a142c45c818706e203540c381d11015041686a852f0a2a19fc340860d0bb2176c28588b903aa061c40541018abe165a07fc5d90e0a14e438840d38b7e061205acd071d6a0a0204bc5b3127d021e67f873880db15f442a85a8803306142e68a02800314540ee8019016a17942f885510aae122424180010b6a19142be85a70b6607f404380971d563f8c069806d107a055c25c8fe108f627ec50b868d01fe1d2450e8a6481ff04743b087150ee63c544c489870b0e2602036c5f100d9034e16e868106ce3ac41b4831b104e1b9406b40978c42171400c8fb3010f00643108cd9012e021a05ac00103a23cea04bd125221604e408740878c420f6400c862119b215440e5864a803300042da86450afa169c2d985c5003217cc0438a4b00f226fc44190b71391021e2d98001010e188466c85c5003217cc2da86450afa176c13e83d91496025c05a831b0e6e190c0ed8079103e17a205ac0010afa1ce204bc04306463f72043c0010b8a00642f985b50c8a15f42d980871d56217c0ed81cb00f21c143f58861100e21ec15c88a4810f171400c85f3000216d4322857d0b6607f449f8e991d56217c0368079924e0594169406d927e16d430c8100803300042da86450afa169c2d985c5186a1fd41398fd921ee00642ac8165029a0c1c1f8882705a6272200cc54f000215f42da86450b4e16cc29787bb006e18644e440018b66041400c862d03ba041400085c50b6a17cc04b81cb0b4e058c2a98165029a13ac09489fb00da3a0450c8a17054601e4069800e80db169c09487f50b8a16d42f9862119b20b0c13b8377016a0c1c091806d11124434756874080db209c03689fa8003006404b810503ba072c0ed80ff0c5a13c40b18165029a13ac000401d987236d411c8d4a8003169c84885cb0b8a18840948ea913f6047400e8cd918c60ddc0438001060e1fd410a8122803b3f3475481290b4e318c42b8a168033025c0ee81cb03b607442d3854f0a96047c7cd8475002e006406b82b1025227ec00e91010fea0d242e58521023a04d4282832903f605b47f0869b140500762d38f9b0e0200642e2862104fe336422c8ed70afe00740be888e823f04a42d389fb03ba04142e285b50be6152c2a78521012e072c0ed81d10c423ee43d4852d0dea047c7408fd91c420d241519101026a1414194814503f605b682e83c90fb1051608e8fe1140605b40a282bb0d3505161ee81451176123c26887d4828b37d40b0814482db04744718acc828b22c4715413599d245ba08fc1cb03b61714161866f0dc6006c01690cb07a2091208ec62f0c6a2b4204bc52f0252025c33f867b1fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x172431083430cd2019c163801310a605e412782788027442c2e480130b4e01b408380ff08d6184422c857e80db0d0c885810b00da0aac26f81ae820f004c40c820504061b442d380ff80ce01b474d85c9058e005c289903f1ce1004e00088d90b66169c03685c92216042c033839101ee036c0cb91130aca004c4d085130c8e13dc3088499065a041c4a7406d8b6a019418985b32216256468380650216019c1638819000229f427b85f7032e052c0e4816102ae169c2b2864701fe236452090ef2226095408a806d091a0f8404d406d8c4201b443c40ff8aca169c885895900ce0b1c156870f0bc2424487c8217039619d42bb88a080cf0d0c40c80670416000c33e80ff0b6617da105c35f0415093e16388f70a81082e885810b06c616d42e48a13035f42ac76889b683270e5c021406780ce04aa0c8cfe10ec1063e18d82b2825716cc0c987dd0002190c02185c50c4216d453e85a7049e04ac10581af04f6030c14e8577214e3aac30b87e5056206442f3867b0a06063a158c0c3224a063a0c8c643053a16d42d3857d0b8a082c51b81910be50a76321824f025600043ee80430b6a29f42d3820b035e171414e4217843200dc1f088fc835f00ac864822b0fca38840d7420b8b6a082c00d86de84171714127827b0186190c39082b0825716d432186210c2a184c105832d1efa06f42ec80bb0255082e3218613049e171410b827b0186082c16582b1a202063a105c5b50c8600042d38a37056215f416288fd0c4218540218a7d0fba163c80b82ef1fce06460c8820a858b190c493883d05de19f2158c5c5049e184c3218217053b09ec061812a842f010c00d802d2192085a13dc7dd0c86035c2f4834d21ed093e1b78233836a447a0decf65112a224a0c9c001008616d427b418f8b4e010c2e280010b6a16cc51b84f714fa063c24581e50a7219fc1b781bd104e0c6c68b89fb1bfe0ac20c7c0430b6a00042d98a7d09ee169c51b812b0afa063c0c8820b032619f2105c9271391064e1a580431fc200041194191808627820c7ca7d1ebe3bac0c787ef0d29063e53e84f71392331c4eb412b817e030402185b5000216cc53e84f70b4e3aa4094822b049e026c0958f5f166a32cc4c0897d142225da095ca7d09ee048c1f0409b91fa24dc4a1891d01be102a046c3c90255010e2da809b141217142d3804314322314046831510fe044686589ea811b010c46285c50b4e28642d98111079a0f244458129011a063c0c981910fcd064e2d385c51432222c0948001139227ec4b580b713c60f7426a8a3e811b27ec445802b012200a404680bb10f61ffc408889d058a39341ee880f17dd063e25587f5013618842ba84a50c2e0f241e68043118a1bf41a4818f0a21044604d80430b8a179c4628e211d9219f41528517092244ec28883270692064c1b8871713e60cba04dc5c50c82010c2da8a190c86209c31d860d0002231428b85110a1206dc29086770f5a0c6c4fd809b001e066408880df07ba085450f41119762344c6888a1f053a2392021c491063a15d41e585c50efe0f243108517227621bc088820b0b8a44b41c580428417142433b827a82230f242e085170f360e0c0888e7f04150c762e2877f0c42145c248822310de15e426387a0862b124c7bf430592ca257c87a896084ef411c13b41b189b615b2083c621020d022604481b0853f022414f4133811204ca181c0890d610b6e04482da85ff022435b42f181121ab2175c0890df1026604c8bba85cf11d433c800685c3379c2be8d6485bb16146e042c5a03a08aa159c09b13f50ac62c082bf01350a765188a2d09aa287a14cc565215506861e081a0850f13bc01140a981522172129c65705a508ee0b0864883e333fc097418d8bca07e20a2c3f50bca036c0fc413d8916343c8474137810e0b4a092c657001d019e26f8066821f043c61f40f581ea097412f8b9481eb2d9c12d8b68814b20240f8825d1aa5026608c8b32805f18444434003819e190c31d80f50c821f3c1be86250c1e052c0ab8161073605940e781d90392413438286810a4214dc06b828b005e0cd4092866309f617cc23c813701b610942da809904ae063400187e10a6a39dc05b40038c76190c32089fb1336234c0528f8d0006242c10a813d030234c209ec089182a329c6558ca317e232340d480e11dc2117c6544003800604f410a8cd70886336a09ec94d099e128c49b40a5921606741f04099841202941a289fb05d2266c1438215027a341c17488d3041225ac04c8d351931049630783350d0214dc32186410c0618342618511087a00cc092402f8c8618ec07a81d9039219043e787050d0214dc06b815702ca41340e7839b019e180c306850709fa1fd42618209014a0d144fd82e9005e0514143899b042a04f64b58d49192e02641db402f841600bc092c22d04a60ad207ac6430f9e18341ce80f5024a0b14021823b0d02144c2ec86e2824b19043218125001e0e7407a863b053204f403280a504120d144fd82e9042a22f464d423b8a6e1bca09ec0f50c861f3c306813d0e0a08ec16542998c8618ec4cd86430fc2265214bc2151335026e516809b12850a1e26788bd193d09f62ef85dd01ad09ee0e481d90a2e432c31180cf04f602bc2e28705073217cc687868084f703fc33e426f88ce25a2045c8d3013225aa044c1851832) (ReplayFast.packedGroup 6 0x2b8c57582e902ee169415188911e3d05de57c80e31cb6454457b815b887e2bca075c0e300a21884311809f164210148b9409f81c6188430f85e70b72188c04f8b7501d616648a88b8d179608d40c440eb81c601443108623043d027e07580e300a2187c31183ff080a10240bb87ed17aa056c04f417781c6187c311865d22a22f342f6815b83a213da094c2570252056c13b80ac82b70a84850412981c6188431183cf0252038c0acc6210c3e188c0aac277059d04a65b7825d1731038e071815b054a0a8c09481498c06182479e40e3873603f40718af081fb0524210843302aa2d245d98bbb097e0262071c1cf07260e6c1fa865f0c42182433086230cba038c5b59167041230140fd8899162a095c43482070f2206045ad40e383ba0e4c1cd83f50cbe180c30486610c3e188c32e816f1776252420e842f02b205345d78bb31772081c5a4830b0742114407180fd05b634640078581182105be30f86230339056e00a8e80826b1ca417f40ad8c42187c10480ac8253005430f831b0c4208245b5811f84ee0ba2034c88d1caa230a004c491001101463ac85ad138a1d642d98185026a04a42e6811f00a2270c034887c826b06140ad88fd0ee604d409488251319056e3ac85b30f7a270a09ac1290c5e047c3ac85b313861fcc2ae815b030a408409a87a5047e05ba0adc17d0251014608f875900a204fe1a38654826b174c3d241298252272a08fc7590b66047a094ca3b0eb104262ae835905a218bc10a821b02121c0c38382290eee13042c540518eb216cc02889c50b8e047e4ae89c3042223f2028c5ad0eb1003602c800d07ea3cd4551811f144a24cc13b8ab5022601442d68ab3146e08541ee8125824a36a2006c277156a16dc006411f80b209dc55a85ad062e16dc0898a371566070c55183dd1e6a213423e8e331bde14840c6411589e210d2089c0cf0226190c4134113822618ec4eb863b13c602dc32089fb023e04544fa411f8b6a178c4e4411d93f604562ae80bc822718ec0ce41118c2a293c76d8a04820f0d7c6918f5103b2084c1af833d000503fe2d985b7001a03fc06d80230b5a3ee418c8ea102c621aa07fc5ad01fe16cc2db8f1b0722008c0b181f90bca077c00640ff9e36008c1c681f90c3e16cc21483cf095639f2052c809014a1b6c65a40c585f60a22050c35f0dfe348c387409b82ce193a02ec2772216026c00080130b4e16cc02e80a10c8616d451b89fb016e27244f1847d07ba13542a387c717a102864fd8bfd0636051c007409b8136004c2d985a708f627ec501862f137226a400c84a0813701742be8577040608142da85a700021724310833f01362fcc16a86d3018a028417b824b0dae0ee413390ef01bf292c2f940a18002017419f809b05aa03142e485a70b6a025c009857d014103160e5853b030d02863e38e371f1a1ce204dc05d0b6a191402e80130afa080c04b82050b92028408f809b06f207040c380c4813716cc18d85b50b4e00043e3826920b60b4c32640799fce05dc2f9405da216169c2d9812913f6000409a85b3025216d44e485b30252278c23e805d01be026c7f385e70baa179432185b50b4e28dc2d9812913f600041ee84d51c4637bc27b89f302ce01e204dc5b30252280c00085b30252169c4fd81350b6604a42da80ff0136272207fc1290b66278a04dc5b30b4e04a44fd84d50a463a143ad875d0e5a29a41dd8565112606442b1811080bb000400985b30b6a04a41a5805d013603fc5398a7b0f1629b423e83c681ff000400985b30b6a04a41a5805d0136169c4fd8381026a278c38c875f09aa2b6a04dca5f152a2a7c3df89be80bb026c06f83670c86172402e808d01fe1e84333809b00ba037c0098001020e044c1e689f304c1041e04d857501be190c02e82d70f3503fe1e685c90c421fd413288ad094e42b204dc0df0fba0d9c32185a70b9201742b28893043218443098785096212d4333890880bb037c2d385b3025227ec2da80010b923aa404d8a7d09ee3b1402e864306ce0dbc51b81150532041c67f80ff04fe3004012411581be01741b783670c86169c7548ec50b6a00042d984f714fa04a404d84b70336041e1f08c0115ad01762da834b0026000409485b30b4e026c53e84f71d523b1402e85c902b603fc08381130f6101762d985a7025227ec08e85b501be004c00085c9112601741878cff07c22b5c15b85f1022a04fc15d415b89922b7480540df8b66004c18d85c90002169c2da87ad02b61d2c0ad81290b6a16cc2d38001001e06640bc80df068e40bc04d40df8b6a000409485b30b4e056c007819902f224740098ead0f8e037c6f74179801e27ec10a8a51143e11f40f0415b8b4e159411685b300260c6c094800f13f6051e14b890a80bb172400085b50aca03fc08385f1056e224c2d385d1012e12342d9801302f201741a5814702290176305861300b9041e083827e828f16d444985630c16184c04b848d0b66169c00085f1028e1f2421e89d500bb01741844147861e123415d86110e7204fc0ad8167096a29f466388ba827f00dc0af84f7104244ea02ec60b0c261844310878709ba3b8c0a3813f061e00dc43d805c82f3025c24685b30b4e04744fd4115940638b44dc410785120cfc2f98a4104a903fe2f3829a80db1fe487c801f1dae09b2033c64519fe11aa009c5b52216)) (q (ReplayFast.packedGroup 6 0x12142438063002a180c330865d00ee16bc859809f0502452c04c80d1038219f403d409984f6167a03dc01100c2121403184670cbe181c1158033224a12ca03bc5e500c3001400883f5002a188433086230cba17cc2d78f7118c620548598281003e00cc0378aeb16ea2da45b88d5916ce2dac030845105f20bcc5a18b6d03520a3435083d714dd01be310861f023d001600880150c42198430f865d000a16bc20c85f300de3dc48598aeb0502047a037c0150cba004420c85f30b5e018c00b814900c606d40028011083211c400a86030cba45f419c81dd03b20794348400580221064002403180220fd400a8031174216345c3403180220fd408e858d004f2e2c21f8b8c800b004400a8413083a16bc32e85f30062018c23886210c3e188c09680271a0200b446881290132133c00a8e3d00220fd4023812900f61a9c3a1865d0be614f4002806f04d62f2a037c01107ea005471e812900f61a7476986210c3e047421f8b8d16ea2d44147858d10e201bc03b825720560ba2002cb4f1716437c0028bc081332f345f0843f17b900c60318471002a19740df80990be604b4013802d0062050406f82e70291037e002814881331064008c0df0132014400884070231037e071809900a200440318551002a197406f40e38236026206fc5f301f6456a008c09900a2188430f862322e22bcc00888aa8133038c57d80630c46187c06f8af500a245c457983f701322be2071c06301c6056406f8fb71799037e03180150cba0f7c2a680de826309dc45540e380a2018c29086210c3e188c1e780e3023210141fd88ab17a615346d982d8823301443108623079e038c031861f031a02662a684f680c7188431181190262014404c8063079e038e3e0840708022f1a031c0e3013204c4028811900c6188430f8623079e04d42038f37170e004411b890a826b188431183cf179a3cdc3008b8e81c702640988051002a18843118ba9079e038a04cc165013104c6031842f00c612140b780630bca2f9c0988bd508ba04d45e181ad002a2ea4148811901c20fd4030806317d216bc14f81430b0a00fc5c783032166027c0c041358262018c24283f5013204640308015029617940b78be717522f545f4846101c20a4c0b98b53098a06ac09a8fbe82e7197c30382f502d306dc286414b80c6050c242816e828710945e641318832018a04cc0630232052c3108623029a2eec098814d17762ef40a18099097610645d9407781c201da0a5cbbd1692046403186050c06182430f86230c0e052c0b984cd14fa05a41fa87b5162a152434e86bd0d6a2d6c7fb81870f1905ce03181190296187c3118bbb085e13da0a5c6210c4612141e780510c06182430f8baf07f60b3c5d98f37061a209a098c3cf00a2101c5d7411995fa05dc573813115f612f408c817315c904c657e817715ce06ac031813107ea105c2118af515e6131422e8fbf0e4a3984872917b15c904c630f86230aae13da031c06302f2005432e85f30cbe181c09883f50322018471e814b16a22d545a98453083a10a45a68b4b22a61a74353871f0e86159c23f843f0a4a2d3c22282f108de2c14286828b0f45052e0a6817902962eea0c8c06302f20642098c06302f2005432e85f3149604c40c8cae7029a2bea098c051026205345a883ff169906365e38bcb07fe2bca08ec015174e039621f8ba4817b164c2dc4063802a19742f985cb023a07f403182770c3e1884563865f0c0e2b342de84370a15018e00a865d0be6188408e88d1025a082412b8f7102f2187c311806317c62bf45d58bd7172208dc1d682770b06065c05e893680c7018c0d584c501c904b62398faa81cb00545e98ba315ea2e240728453051e08dc175411d82f2005432e85f30c42198430f818d023a04a42ca90b3004e0a0408f8b79098a2dc208ec12d0c3e188c0c8819704ee047449b41978c42187c13b894c8323005432e85f30b9618842eb85af0b2a0144482861f0c46064449b85fb12a5064630186090c46209c188834b1d5e24e40e38954831b005432e85f30c42187c311818d0bae16bc2ca8051025224f44a1892f128225141e186271019063630f818d04ee250a0c6c0150c3e18842dc806302f219742f98661025242cc0138281030210a40c68aeb16ea2de45b48b6716e22dbc71e81ab08a60a3477a8566831b18840224181802a1b120bcc4cd0c46197c2ac861f0339039600a8e3d01ca2bba0bbc14b15e105ce0ab8af0825304a40b98aeb046e2d920b9c23905c904a600a8aef16d208d45bf409f802a1884330865d03d2027a07ac01501ea2c445848259161903ae07b86fa81c700545778407174101ae5798af515d601ac576404782522bcc0238aea813f0f4c104405b80b61884311915c802b179c07186210c3e16e404f80eb01c6188430286030c3e188c2f88015041205dc2d2817315d60ba43d98afb02ca2bc20b9c6210412038c30f80f1183e33fc04080211cca05cc87b889105d105de0718621002a17c4151859902ee03c42ad82cd11220c4c05641778c42027c07180510c462be457a83f7229d027e2f880e301d6188430f8623002a082404f83cf02e60c1417440eb8c42095c10480ea825300fc01e8b6e81d704a407180510be203ac7fd8cff162e2c842018163164503ae12b81290be203ac07186210c3e179c2dc86050c06) (ReplayFast.packedGroup 6 0x4e0c285c700ba079c04e85f28007000c2e380e9008d000e0a5800300ce042c00982c70b8e0f3c01784f7008100be00190790686171c0098819058e16e42f2802f0e120e7c13e835f015e177405a80ed01ea16941538284805f042c009800302aa079c0c2884b0eda1cbc2f28479079e019c02882c7005e01944ac81d901b605941898fa714fa341c02f840d10ca068a017c5e50006004c2dc83430b8e0b1c07b87f91a1e3e9c889802f00d62682017cd071d36144c3068497005d01062f980bd006d000e00181848033039c09740038082236424084870006073c00c4003868620641b280030cf9006616383430b8e010446c84870ff208fc2d7801303ce21f400c81de8083028400981e70b960d0c2e385af03be0b1c89c8773103206cc0e781d900da1c141ae8041028e1622050c1d900ca171c16385af0142172c00981e7068605ac23981cf0ff208fc0b28161114d05ae16385c7039e0d0c03687f9020e3d9a050c343058e171c2408487039e1fdc036824901423d9a004c05d21fa06140f3878f0ed6157c004811790820142004c05d21fa002432d86d909da413482e81170d6605ac0c181928013073c02e90fd00121da40f4819b035206ec0df838f135d07a60f481c08013002402e90fd039e07040db81e9833202dc0da86310a461c4a004c2d50011079e13b89f4829709dc0a5414784ee051a0c7c277031d022e13b808a820b09dc082401984ee00620efc27713f5074613b891c839709dc69a41c984ee20aa0e3c27722d5070e13b8838838309dc4f141bf84ee29220ddc27714e506de13b89b8836b09dc4d441af84ee266a0d6c27713ad06a613b8a1a834b09dc51341a384ee255a0cdc27714f5066613b8a02832f09dc48d419584ee25aa0c9c27711a5064613b890a831b09dc48f418784ee24520c0c277126d05e619f8275004d026e366809a82ef0fdc6b040d78f0208cc06b417583661abc50a406f88e201ba092c3f50c760f7426a8a37024905ce268805082df283c028415b807a08320a5c17f0295056623e805082971a242e3809882930efc0284143877e22ba0a0c3c100a104d66b684011ae104b66b6825f198904a60ca81291ade0fe46b9412987fa100c6b64037806e10d4028412190ee04846d083f91b4d04861fe84031b3d047606b86dd2131046e33189708233064c49f4005800a093208ac0050d8103f600282948157001405540fb800a39f207ac005055103960028a4481c700142c740df800a05d206cc00511e9034600288c0815b001406c409f800a1ea204cc00521d1024e002838880f700141ec4077800a15a2037c00503cd01ae002822680c700147634061800a0e5202dc00510dd01560028fa4808f0014733403d800a07ba01dc2d300a100e62db805080630f0c0284027800a336200bc1ff0479005630d82731c820cec2b986990bfe23a2003c3cf0312372a002c005000e005401380510062001400b8bb900722ecc1fc8e47175d00e600280170a562ee200bc05100620ff42018bb3002e2eba00ac0150cba1642018c00502c204840024007800e009e0b08004802f001431086231dfd001e2f2800502c62ee45dd8017000e2eca00bc00501f610845d7801188060142003c00517720ff407e8050800b180c00280070022179433e4011802201ec002400780c6004400284852296121c2338017002a197c31086030cc2187c32e86070382001c3c9881d0dba09dc288912500660c6c1e980ac800b197c30380170a22018c00a865d0be611d404980270bb619e429c80d70a66005400b8061000a187c0a481d922fa0c6c5dc8b9f175a2d6c0078bb3162a0a440d2823708a20af2013c02700c6005432e85f308ea1bba013c011000a005c30381a30229005e031850700c2001400880390076005c0238027086a00c412b827702ca02b2013c011004e018c0dd86030079005e00880270076018c0dd8603002e00f62338487090a17941f3867d0b3d005e0318011000a10d40a680150cba17cc23a8f2303d6180c03085af0c12187c00b8f6721f20c44083826880771884311915f00c204a41dd8027047e004400a865d084a17cc2e58277007500e60138061047e004400a86210c46197401c83bb084a17cc2e582770076457c094403b8c42187c4a9877d129900e6008800500c22bdc1fa8af3007204a40358aff0bca10fc57c40399e4601da013c099004e2bdc01c85e500b6056c57c4039802a198432e8aeb050201ba013c0270cc200442d780630cba026400b801500b60a0401c806f16d100e603181bb0cc21824199803900aa027a01cc03b007200f45848d0d1659015600a86610cba0a0400883f50b1a03d402a8dba813f0184094801107ea2e145be829116ca00f412c889e804f004400280610b5e018c04c8017013e10d406880df004e2e1a06fc0610c06182430f823712163b8c41340d1802a2e9c0728ba0813f018c0dd80110132023c24384850e0a167a04cc0630376023c008800500c216bc1fa80150c3e19742f98425090e09bc15a809904ee0bb41b18adf22fa0c6c01f80ad173e003c12b858c8133004400a865d0be612142cf806280ef110c571406180220184242848700c6119c00a86030cc2187c32e8077013209dc48b82311c62007c0f482811e3a03d44b5409980c2004403dc48514d6018a03bc01100c2))) (q (q (ReplayFast.packedGroup 6 0x6402185b31fce172c015821d20ca1d943bc899f01a6256a021c1cf001500ae01689b48033002c067819e8027002c067819f0009002e015806900a2004c0028019001600b406781df0b720c6c0218113087608bc0c78a3709ee29f4898402b80d601a4028802b002600b406785b3116602dc4ca89f1042a04944ee406b80d201441e089c680d3002c01685b50b6e01960ef805583ce047c037402b808e00ac02885b70321011e0c885b3120900ae06780b700560d6c480402b805a241a00cc013020e0012009c00b005a04ac023801906c216e4011814d00250066015805501f6011c005812b005a0d242dc912105aa0d9c023800b02561f74321802d0032195c40b80b30a0a038a02ac185005a002c09580471fce0d9c0158c17069201440328055069601ac036821d00d217d41c08965134a0c8438a406d8412014432186c3062e0f3c6b28a3702ee357a035c00b02563f9c60b834b0c36386c034ceef043901960ef832503cd011e005812b008d00ae005812b0056011e2db8039830a011c0f3402b8cce198c005812b0fba190c01680cf00a228dc01582090b72195c224820f00723f9c60b867b0a2e0e0c27c85ed079e038c03480bb00d617c4032809280d717cc078825280d3033c1668858807317940058643005600b409585b9146e014436183cf02c6094a015c02d001604ac00cc6431d2216e2009c7dd005a195c03a400b805a002c30786430c76001401781df00061b5c718808e801701a4002800b070600b421d802b067e01742e381230fee004c017817501d6054c2db88d10e62212402882530c91004e2e38069000a0cfc013800b070600ac09187f7047e041c21d805d005a19f433f85e503da34fc00c828903fa2344398801307e6027401c400b80d2001419f800a80d30174016806903be079c2dc806b0ff6071c465406b8776232a034c5b70d8601741e783171ca600b451b8051019e0e0c034801b0176122c040825280d316dc361805d079e0c5c729802d146e0144035806901da0a0c129406980d60e0c2db806d005a28dc07b806b017e01a42db86c300ba0f3c18b8e5300a205e43ee85c7005a094c03c815100ea19e4325843d0066234414d406d862e394c361802d0b6e28dc02e8667104616dc02881790fba171c1e7806900d607c412980ed018901ae32183830fba035a034c2c90c860e0c3c082330cdd011e08f8e1a8057017419f8822805303f41f6400580d616dc035891100d618ec015802303a6196401680051092011c2d980771d061794036807f00521924034870480ff42d445b40698412014467f807f029e045403481290242031c17181f280db01ac01580771d06179402385b30412008c0e9802d109201b424c84970922435c0148649006a01fc382407780d618ec0158023008e16cc32c802d000a21241c180cf0106293409e81e50cc601dc248823a80ef1444343823a805701ac0158e8300ee021c07f8a4c810f033c016806b000a16cc1e786571092014409e813680ef13bc035402b80d613bc03585b3005a00141e7884900a2179432b808704a5001631d800503ad00a603585b3079e18ec01680cf0056006c01480bb05be034409e805101020282023c0470b6e01aa023c077019e171c036806b0c760e0c09e80f9148203b442980470bca1c3203bc07700d618ec01680a90b6e02bc048407780d618ec2d9802d072e124428b81b900ee223c28681110f3502be07e904e812301ac2d983cf00a202a40488645013902a62e3806b11b217cc161870c812301ac2d983cf00a201b40488cff0143094c01b40918a8201ac13f82c30bce1c32036c06b0c760e0c2d9802d012203640fb84b7092e12440ed801f00da3a0c78d8539023a0f5c2f285b700a203bc04ec253124d01b6035863b01b2033c10784b7048e03fc38682e720d629342e3849703ae143c33385190bce01b2049c857014a23b447788f306b623c2035c02d019e01ac2e285b50f5a024c035805d0b6a01440218113041e00b40ef80cf013a0efc0a381cb1afe15f46a0409d8226077c0c081a5042a28dc0e484f714fa36a2049c02d03be01ac02e804303fa3aa411685b50226083c0678147039629f427b8d80811f0c6c0a3800e80d700b40ef90fd00d6047c001808f035e06d448c81b6811f000c0cb81870b360632037c55d113500b6384802d0b5e0d841af864110ba01bc23380f5011d01be2d6806f0bae169c08f81e70e1200b41af8185219e1db439e8641041e08242d78051019e02dc1e0847d088e27fc6bc408f80de1904384802d06be083c2d685d70b4e061408f820922d202a42ef85af06c22174067883b0bd6037c047809302220394338408f80a2145c27d83cf02aa13dc09a87e2805b169c016806f8b5a00bc384402d805a16b40e1406b928e079a02fcd4d193a096c6ab4041825a3732016c5af008216b4104802d023e175c384885d019e014402f80650be6198c3a586e70262357a032ca411075017e2d6811f041200b442e80cf01b601442d68d6502da07442cc885680830824320870910ba16b42d7811f06360144177804102ca05840378796808316bc06d885c805b16bc054885d00a200b42d385370cde16b40f3811f030a0f04080402d8192033c05d848b005a39942d3808f0b82006c2d6878909ee1922017c0030696017487e8eef036d) (ReplayFast.packedGroup 6 0x3122033c23900cd015e000807d0b5a0b0c0b1800100fa13bc03381e1001e08ac019888500ad019e000807d09de019a03ec0010b5a37e403f808300fa3122041c07f00360fbc0618ffe80ff37bc6fc804f189201043a58de680fb010c7568de680f7148c6fd407789de0002035c4f3000100ae4e6802b00d601dc0118059135a0dec4c74077800a2762035c0cf13b200ac4c78023135a2734035861b11fe004c4e981cd0212257c03b89a280d701ac000402b800200ac38580588057008c00089cd001200ac4d6863f062e001432c807b0a861d8c38d8381069601f416a916480fb008c4d689d90442268a03dc0050a46276203ccd5f0776308403c804b0f5e3592003c007000101e66b08d5f00be3082036c62f0c62277a033c3cf0312379a02dc3ed0075008e00085b7000216cc000806d00b60f3c13880b70632001401189cd13b205642918de71a6e37aa011c0010b5a00140368271016e008c266807900cd0186318806080f3000401184cd0bf901b602d81a10dc101ae2d989d080cf27744f889f711b60186291806c80b70a1c000405787de00ea02acead21de37640258ddc808f31046ef804f0086376c7568dd880732974000401b800216b41f840138b5a0002004c5b70001000e2d980018012006c0008005033200e402380130a2e12440538003038202dc045815902de1f1c58f40478b6a006a01cc0790037002401c4019989637a402f8df08007000c009810b0071000e2d38002801705044654003800601540ef837d002600640058eab0b6a3c041f7801b1d32064402b84ad02be0574007803b00f617c42f2807d008e0b0416e4057800a015400590c9003216d42e28057201e1c9c75583ef00b601840de8e4f1ac501862be803680b7001402a8001002600642da801b0b8a016c83c859f20be1f32005c055002616d400585c5011a0fbc00c80050002077c77981c1005a018401580b680c302dc04581591632200c0cc4019802601542e2800103be00642da806b011a0fbc28b904d0322019c030816706261eb44e7802d0381019e00982230776145c24880a701162c4c033407b97ee3114016810480d7004c02a857d0445016e28b805a80ab077c009810b00a9004e00280131fc201aa009cfe1002501e62da800a80ef145401340739bb2017c6ed4071805e3112037cde71892017c6f7406d805a1d12035c199016e07040ce911480d3052476e4067816e022c0ac844a8027004c0ee81b6802700240ca87610e2a004a028c3f700a101961fe805080bf0fec028405d87fe0142027c40100a1012e2028050808f01cc0284043880e0142020c3f900a100be2048050805b0f74028402b89aa014200bc017057d006e2d981188033001404b4017855e02aa006c0e1011100260028009036a003487e81e7030a157c3c7876b002e01ec4f789b10359005e00690fd0332000c3b087b7036e0d3c05b8f05038100360048001000602dc0da8199001a06da009cf150321003611081c0801700141bf4009800a01740f3818521fa1e3c3b585c7067e027c0048abb0359001e72384311caa012c0b18023000e0dac2b887c6800f391c00580070b5a03cc2f884311dd6395400f8163004608b467f80510b6600340098019002e058431c401780a216cc26880171359006601183dd00321fa426889ad0572257a00cc3dd204a3e646ab401380a2004c1ee801909a223ac0c480408033062470b4013929623cc49a83c309a213a2006c5ad001a241c2d988ff07ca24f2006c5b30016001c2d685f11c8e10c47758163004600344d68013002f25ec55981ff05720f146aa400d800a16cc00580070b5a17c472384311dd6395400f8163004608b467f8051002e006c0158215003200344b3402b82863e646b8401b877e368a00bc0050b66002c00385ad0be203cc2188eeb1caa007c0b18023045a005c00c897f00a2391c5158215044a0ae410e83bf1a89006630e8a33130a2b6453a835119a1005e00580070b5a10c472a801f02c6008c11680510786277c03880191e821dbc37489af002e25ba00cc21502c2003a009caa312f20734511400d878613a2003c00b0b6600142d685e50be210c472a8eeb19fe019c00f801b0096046c2e8802702c6013c72380f3001a0dcc003400d80a202c409388a919ee0802003ccff000e05844a840078312001c7058d6b1b3638140f18cc2801718fc18b81630cb10016005800d000a004c015837d0682028a006c02f0b6e01442d9800b005a00341cb83cf062e0514729884902c60b4a006c047005e16cc06780190d86003200cc043008e00bc00c86c312bd006601580190572211c0c24043808e00bc36188fe8033011c017804300321b0c4d14047805e002c02385c7027d011e01785b700a2033c01585b3016e136c0d8861d005a011c4b289f106ea33443a7834b1e3613644ee402f805e001402f812b005a019202fc00b072e06b402e81e7005a0f940ef402f8016033c1a08769022600642e3805d005e079c33e81850b96179c2b78fe10f1d00ae01581b70016033c001819f000a1f741a681c3038900ae01580438b8e002c1a38098805716dc2d9800b005a033c00987dd0032010c0158069043a082412889b320ca1d943b787790dee267c4ad8185048216fc1c28d4b04c60adc179809502e221242c2805e80d3010c2d989b30026)) (q (ReplayFast.packedGroup 6 0x27c4006861b09fe05f4044400d82fa004c4cb400182ae0002003c09700030014003806b0026000c00780f7000e01bc007848b000e01bc00f800f0be217943d7801700ee1334231803900f2003442b8103216600740088019188a311c00085bb0f4e1cd4836401980be08e46e04011988608e46df400d800e01bc00f801700ee003c01c807908ce11342f885e50f5e11e40c4890d01ba310c6f58dbf1bc637b42e7800d005a149c49d400f8022001c037801f002e01dc049803f0032006c0248a4b015a3ee403c810d0602003c0018021046a01646214021800e01dc03781891b6e243200dc00700de007c01d807700710066003806f003e01dc00c801b07e200e401d401b80220354057807480330044003806f003e01dc04982d5015a0c34185803b1c723b1200bc003000e01dc03780110126414446890b907de026c01d814d0022024c2f881390412069c07b8017013200f40ad8019060e02bc07580850045006611590b3010a029a00bc0110b42429c1de40118026001c037801f0036005c0028003004203344868025004e00a400881890ec2357c3db8963018e028446a8900802300143b4808d0156006400840298006015c00340278006095c2e38397079e0624621817f0d56018c65d40258036000c01240218036000c0108025804e0822010c003000e015c00b801b003e000c01088570be2001c04a803b004a0274013c519014500967dc905b19da00a2010c22f045a035452080331f3a016a00fc163000d006e00380770006006c0098017003e008447c80b71202021c1bd80668043003c00384cd000a008401589950062265c05b899100c22672010c21513be02dc4fe837b0111007e00b80a7045d006e037800680330154620401780d6001a008c0731881001e00480250036007c00885f1002643bc0258021002e00b40018007041200641e78f9d008608b409d8906802f007c00885f100f6183400990ef0096000c00382090032346c00b4021803e00442f8807b0c1a004c877804b1be201040108003000e082400bc01712010086008801321de37cc6f8807b0c1a012c25e8d130aaa05a200dc5510023004c001803f001200bc012801f006a0044013804b0036027c06380a106a200840c483cf1bb237a4054806507e2378a013c009004a00fc004801f005e00d4008804b003601b400180c701420d44013867320b21edc4b289670ece157408b40359eca4324755900f009a00dc01a40119ace01940088d611d5a357a013c5210c5900863768521100a23e200fc04b0012004c00f8007007e009c01080f1183e01940088044804f000c023809f004e0092023cf65009a00dc1064027800e171c2f9862d08ea33fc7b3827e803f004c00f809f005e00fc8778019000617c42e385e500f600940bd860d0906062c1e78f9d004e091404688570165007e00f804b0162341c00180090026171c02981f519fe205437884c90031007e025801f03a9010667f8019016a013a00cc0410031006e0048047003601ec0488020808f006c02385f1007d011e009801b0022019401780f1183e011604088751bc5006e00d801f812201ea00dc09f13fa027c4868045008e0354060809f121a000c004801b00f6024c1168bfd1f3a007c040804112e9011e023822f0097024c03d4047813e2434022c00f042a027c03d8093133900960228025000e00fc02380650022378c05c801a808f1d2c022c025013e000c009807b005e183401f90ef008200e483c8f9d1b4a145c1c3859f2256142a00bc045013e215c859801703aa0294023896f06a2260a012c0130012008401285e5149600fc6f8802f00a21d2c6f44021801217c401f802f01e2307c0408de900420144517402580120174017803f21de00642f5807b0126012c04f87ad148200e483c80250a2e0d4c04580cb122501760048003000e00fc2f985c70272359c0ac89628097405c5fe8974805f00bc02e804900e237c2017c04b002200bc621404b9bd2012c62540598292056402c40b980ca378c2388deb0a7e02da02ec06500ba312a027cd1b007d010e28b88c68083010462280431bc50106020804f188502d60178065188900de01980c31cca000c07b80ef1f3a00da059c0ab008d02c60098c108047008c3674001821e0002057c02313a902ae011890e80eb01d400040a9804622fa053c0230e8d028e82980008143008c10e409f9ca6000204ec02321ed02666658000812f0c5c00040958ca60002049c63f0001024631e8000811f008c4d6408d80460dca045c02306f1022601189b4810f008c47d4083804626ca03fc023137501f6011898a80f71964000406f89ea000202bc077079d011601189ae807f00042db803f00de37ba01fc023000201f472d8057001e0114277807f01aa030c22684711eca37ec624859d1bce00fc03d81331b8a3c4c39c407b80fa06ac03d406f8002011403f80c31eca31240fe807d09de0f6c02f806f05c2414203fc0010b660004022807d09de41444688e6502c600ea03dc14d1a29015e00080450b5a04e44d34045800216cc0008d6500fa13cc02b8963008a240403e84cd176e01ec2908e3280f737ec2918067800a2432022c0010046359402b8067189201f4279896303c2011411c800f1b8a0a8c16680050f3a01ec05c406782c601f202bcd6500fa015c6e2806702c6) (q (ReplayFast.packedGroup 2 0x1400189d1001e2772002c001000a001c00489d90062271a003c007000215ac00680110012004c005835121c618cc3dc877505fa274c01880148017002c4cb4011800a01fc001801100260222008c0010106021c047817d000e01f417e87730ece090a007c48f02e601a2000c07700024132006c01302fa) (ReplayFast.packedGroup 0 0x40018009000a23fc482890102e6420a002c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30200 : (runProg 6 (evenMask 217) (s30200,get4 s30200 0) p30200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h102 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4186 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,(R (R (R Z5414 u26 26) u90 90) u117 117),Z887,Z887⟩,⟨Z1827,Z6741,Z1827,Z1827⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7765 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4556 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,Z5666,Z1124,Z1124⟩,⟨(R u120 Z2062 120),Z6894,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z6029,Z1381,Z1381⟩,⟨(R u109 Z2330 109),Z7211,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3572⟩,⟨⟨Z657,(R Z5283 u107 107),Z657,Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6409 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7574,Z2613,Z2613⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z5453,Z942,Z942⟩,⟨(R u116 Z1854 116),(R Z6796 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7814,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4650,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5754 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z6959,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3353⟩,⟨⟨(R u76 Z467 76),(R Z5126 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6082,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z7268,Z2401,Z2401⟩,Z3644⟩,⟨⟨Z705,(R (R Z5328 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7607,Z2658,Z2658⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5511,Z1032,Z1032⟩,⟨(R u38 Z1928 38),(R Z6839 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4937 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R (R Z5798 u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2200,(R Z6996 u28 28),Z2200,Z2200⟩,Z3425⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1536 126),Z6170,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7489,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u71 Z751 71),(R (R Z5356 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1724 38),Z6578,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7690 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4424,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5597,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6865,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z340 7),(R Z5027 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5868,Z1341,Z1341⟩,⟨Z2259,Z7121,Z2259,Z2259⟩,Z3501⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1586,Z6274,Z1586,Z1586⟩,⟨(R u57 Z2518 57),(R Z7524 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3763⟩,⟨⟨Z811,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z811,Z811⟩,⟨Z1782,Z6674,Z1782,Z1782⟩,⟨(R Z2877 u117 117),(R Z7740 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4216,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5422 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z6747,Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z7772,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R Z5673 u107 107),Z1128,Z1128⟩,⟨(R u120 Z2076 120),Z6898,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨(R u109 Z2339 109),Z7223,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3579⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5312,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1633,Z6422,Z1633,Z1633⟩,⟨(R Z2635 u52 52),Z7584,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4291 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z5472,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1858 116),Z6802,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3020 57),Z7827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4668,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5759 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,Z6964,Z2171,Z2171⟩,Z3373⟩,⟨⟨Z484,(R Z5133 u84 84),Z484,Z484⟩,⟨Z1479,Z6102,Z1479,Z1479⟩,⟨(R Z2423 u45 45),Z7283,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),(R (R Z5338 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6518,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),Z7614,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z5519,Z1051,Z1051⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z6843 u28 28),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3071⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5806 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2210,Z7018,Z2210,Z2210⟩,Z3441⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5176 u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1547 u90 90),(R Z6194 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7497,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5361 u26 26) u90 90),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1746,Z6606,Z1746,Z1746⟩,⟨(R u126 Z2816 126),(R Z7696 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4466,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1104,(R Z5618 u107 107),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z6877,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5061 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1363 u28 28),Z5966,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,Z7145,Z2279,Z2279⟩,Z3515⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1594,Z6358,Z1594,Z1594⟩,⟨(R Z2556 u117 117),(R Z7530 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3778⟩,⟨⟨(R u65 Z840 65),(R (R Z5398 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6698,Z1791,Z1791⟩,⟨(R u120 Z2914 120),(R Z7744 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5431,Z917,Z917⟩,⟨Z1846,(R Z6754 u28 28),Z1846,Z1846⟩,⟨(R u121 Z2961 121),Z7787,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4588,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5688,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6909,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z5089 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z6058,Z1393,Z1393⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7248 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3613⟩,⟨⟨Z683,(R (R (R Z5318 u26 26) u90 90) u107 107),Z683,Z683⟩,⟨(R u80 Z1638 80),Z6438,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2643 116),(R Z7591 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R u116 Z1863 116),Z6813,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z309 7),Z4702,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6974,Z2183,Z2183⟩,Z3385⟩,⟨⟨Z512,(R Z5150 u84 84),Z512,Z512⟩,⟨Z1487,Z6122,Z1487,Z1487⟩,⟨(R u109 Z2431 109),Z7324,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3661⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5345 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1700 65),(R Z6541 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2700 116),Z7627,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4366,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z5558 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),Z6848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5816 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z7088,Z2244,Z2244⟩,Z3447⟩,⟨⟨(R u76 Z581 76),(R Z5186 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1560,Z6214,Z1560,Z1560⟩,⟨(R u80 Z2489 80),Z7508,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3725⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5376 u26 26) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1760 u102 102),Z6633,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2848 u56 56),Z7714,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4062⟩⟩,⟨⟨⟨Z141,Z4486,Z141,Z141⟩,⟨Z1112,Z5632,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z6885,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z5067 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R Z5990 u28 28),Z1369,Z1369⟩,⟨(R u76 Z2286 76),Z7154,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3524⟩,⟨⟨(R Z625 u45 45),Z5248,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1600,Z6374,Z1600,Z1600⟩,⟨(R Z2585 u54 54),Z7542,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R (R Z5403 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),Z6718,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7750 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4260 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5438,Z935,Z935⟩,⟨(R u116 Z1850 116),Z6760,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7800,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4608 u107 107) u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1145 7),Z5700,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6947,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3339⟩,⟨⟨Z447,(R Z5102 u84 84),Z447,Z447⟩,⟨(R u76 Z1439 76),Z6073,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7254 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3618⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1646 80),Z6462,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2649 116),(R Z7596 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4308 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5501,Z982,Z982⟩,⟨(R Z1897 u45 45),(R Z6819 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z317 7),Z4730,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R Z5784 u117 117),Z1193,Z1193⟩,⟨Z2188,(R Z6992 u28 28),Z2188,Z2188⟩,Z3412⟩,⟨⟨(R Z518 u12 12),(R Z5156 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1498 u125 125),Z6142,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2443 109),(R Z7357 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3674⟩,⟨⟨(R u71 Z745 71),(R (R Z5350 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z6550 u28 28),Z1706,Z1706⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7644 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4394,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5588,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u128 128)⟩,⟨⟨Z334,(R Z5012 u107 107),Z334,Z334⟩,⟨(R u121 Z1277 121),Z5856,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z7100,Z2250,Z2250⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5193 u26 26) u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1566,Z6238,Z1566,Z1566⟩,⟨(R Z2501 u128 128),Z7517,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3757⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5381 u26 26) u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1764 u102 102),Z6650,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2859 120),(R Z7733 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4096⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4500 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1118,Z5646,Z1118,Z1118⟩,⟨Z2030,Z6890,Z2030,Z2030⟩,Z3257⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,Z6010,Z1375,Z1375⟩,⟨(R u109 Z2322 109),Z7167,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩,⟨⟨(R u109 Z641 109),(R Z5268 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1604,Z6390,Z1604,Z1604⟩,⟨(R u116 Z2598 116),Z7560,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3801⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6731,Z1820,Z1820⟩,⟨(R u57 Z2940 57),(R Z7759 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4196,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5417 u26 26) u90 90),Z897,Z897⟩,⟨Z1829,Z6743,Z1829,Z1829⟩,⟨(R u121 Z2949 121),(R Z7767 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z194,Z4562,Z194,Z194⟩,⟨Z1125,Z5667,Z1125,Z1125⟩,⟨(R u120 Z2064 120),Z6895,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6030,Z1384,Z1384⟩,⟨(R u109 Z2332 109),Z7216,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3574⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5284 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2629,(R Z7578 u28 28),Z2629,Z2629⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z5464 u107 107),Z943,Z943⟩,⟨Z1855,Z6799,Z1855,Z1855⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7823,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4654,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5755 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u46 46),Z6960,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3355⟩,⟨⟨(R u76 Z470 76),(R Z5128 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6086,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,Z7274,Z2407,Z2407⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5330 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6506,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z7608,Z2659,Z2659⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4334 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5512 u107 107),Z1044,Z1044⟩,⟨(R u38 Z1931 38),(R Z6840 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4939 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5800 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z7001,Z2204,Z2204⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5163 u84 84) u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1541 126),Z6178,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z7491 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3696⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5357 u26 26) u90 90),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1726,Z6586,Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7691 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5613 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6866,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),Z5040,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5954,Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z7124,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3503⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5201 u26 26) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1588,Z6278,Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z7525 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3764⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6678,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7741 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4220 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z5425,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u52 52),Z6750,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2955 121),Z7775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5675 u107 107),Z1129,Z1129⟩,⟨(R Z2078 u102 102),Z6900,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3322⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z6050,Z1390,Z1390⟩,⟨(R (R u109 Z2342 109) u125 125),Z7224,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3589⟩,⟨⟨(R u80 Z679 80),(R (R Z5314 u26 26) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1634,Z6426,Z1634,Z1634⟩,⟨(R Z2637 u52 52),(R Z7588 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4294 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5475 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1859,Z6805,Z1859,Z1859⟩,⟨(R u57 Z3021 57),Z7829,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4670,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z6970,Z2173,Z2173⟩,Z3375⟩,⟨⟨(R Z491 u90 90),(R (R Z5134 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,Z6106,Z1481,Z1481⟩,⟨(R Z2427 u45 45),Z7287,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3653⟩,⟨⟨(R u7 Z723 7),(R (R Z5340 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2695 116),Z7615,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z5530,Z1054,Z1054⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6844 u28 28),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z327 71),(R (R Z4945 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),(R Z5810 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2212,Z7027,Z2212,Z2212⟩,Z3443⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5178 u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1553,Z6202,Z1553,Z1553⟩,⟨(R u80 Z2484 80),(R Z7502 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3712⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5362 u26 26) u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1752,Z6610,Z1752,Z1752⟩,⟨Z2825,Z7697,Z2825,Z2825⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5619 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6878,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211⟩,⟨⟨(R u71 Z363 71),(R Z5063 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5974,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z7147,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517⟩,⟨⟨Z599,(R (R Z5206 u26 26) u90 90),Z599,Z599⟩,⟨Z1595,(R Z6362 u28 28),Z1595,Z1595⟩,⟨Z2560,Z7531,Z2560,Z2560⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z6706,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4254 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,Z5433,Z922,Z922⟩,⟨(R u116 Z1847 116),Z6756,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2962 121),Z7791,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5689 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨(R u65 Z431 65),(R Z5097 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),(R Z6061 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7250 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3614⟩,⟨⟨Z684,(R (R Z5320 u26 26) u90 90),Z684,Z684⟩,⟨(R u80 Z1640 80),Z6446,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2645 116),(R Z7592 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5494,Z971,Z971⟩,⟨(R u116 Z1864 116),Z6814,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z312 7),Z4706,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1175 71),Z5774,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6978,Z2185,Z2185⟩,Z3386⟩,⟨⟨(R Z514 u12 12),(R Z5151 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u125 125),(R Z6130 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2435,Z7326,Z2435,Z2435⟩,Z3663⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5346 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1701 65),(R Z6542 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7629,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4368,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),Z5576,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z6849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z331 71),(R (R Z4950 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5841,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2245,Z7090,Z2245,Z2245⟩,Z3452⟩,⟨⟨(R u76 Z582 76),(R (R Z5188 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1563,Z6218,Z1563,Z1563⟩,⟨(R u80 Z2493 80),(R Z7512 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3729⟩,⟨⟨(R u80 Z798 80),(R (R Z5377 u26 26) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1761 u102 102),Z6634,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2849 u56 56),Z7715,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4064⟩⟩,⟨⟨⟨Z157,Z4488,Z157,Z157⟩,⟨Z1113,Z5636,Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z6887,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z5068 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z5998,Z1372,Z1372⟩,⟨(R u76 Z2287 76),Z7155,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3525⟩,⟨⟨(R u109 Z629 109),(R Z5249 u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1601,Z6378,Z1601,Z1601⟩,⟨(R (R Z2586 u52 52) u54 54),Z7547,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),Z6719,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7751 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4262 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z5441,Z938,Z938⟩,⟨Z1851,Z6761,Z1851,Z1851⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7804,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z268,(R Z4614 u107 107),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5701,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6949 u28 28),Z2136,Z2136⟩,Z3341⟩,⟨⟨Z458,(R Z5113 u84 84),Z458,Z458⟩,⟨(R (R Z1442 u84 84) u90 90),Z6074,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z7265,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨Z695,(R (R Z5325 u26 26) u90 90),Z695,Z695⟩,⟨(R u80 Z1649 80),Z6478,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2651,Z7597,Z2651,Z2651⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4310 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5502,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u109 Z1908 109),(R Z6829 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z318 71),(R Z4907 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R Z5785 u117 117),Z1203,Z1203⟩,⟨Z2194,(R Z6993 u28 28),Z2194,Z2194⟩,Z3413⟩,⟨⟨Z519,(R (R Z5158 u84 84) u107 107),Z519,Z519⟩,⟨(R Z1499 u125 125),Z6146,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2452 u107 107),Z7370,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3675⟩,⟨⟨(R u71 Z746 71),(R (R Z5351 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z6554 u28 28),Z1712,Z1712⟩,⟨Z2735,(R Z7646 u28 28),Z2735,Z2735⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5589 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5014,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5858 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z7101,Z2253,Z2253⟩,Z3489⟩,⟨⟨(R u76 Z586 76),(R (R Z5195 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1574,(R Z6254 u28 28),Z1574,Z1574⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3759⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,⟨(R u120 Z2860 120),(R Z7734 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4114⟩⟩,⟨⟨⟨Z164,Z4508,Z164,Z164⟩,⟨Z1119,Z5652,Z1119,Z1119⟩,⟨Z2035,(R Z6891 u28 28),Z2035,Z2035⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z387,(R (R (R Z5075 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨Z1376,Z6014,Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z7202,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3546⟩,⟨⟨(R u109 Z644 109),Z5272,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1605,Z6398,Z1605,Z1605⟩,⟨(R u116 Z2599 116),Z7561,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3803⟩,⟨⟨Z859,(R (R Z5410 u26 26) u90 90),Z859,Z859⟩,⟨Z1822,Z6735,Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7760 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5419,Z909,Z909⟩,⟨Z1831,Z6744,Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z7769,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z5668 u117 117),Z1126,Z1126⟩,⟨(R u120 Z2073 120),Z6896,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z6034,Z1385,Z1385⟩,⟨(R u109 Z2334 109),(R Z7217 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3575⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5298,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6414,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2632,Z7580,Z2632,Z2632⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4286 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z5467,Z956,Z956⟩,⟨(R u116 Z1856 116),Z6800,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3018,Z7824,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),(R Z4660 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5756 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,(R Z6961 u28 28),Z2164,Z2164⟩,Z3357⟩,⟨⟨(R u76 Z479 76),(R Z5131 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1475,Z6090,Z1475,Z1475⟩,⟨Z2408,Z7275,Z2408,Z2408⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R (R Z5334 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z7609,Z2665,Z2665⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4336 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5515,Z1046,Z1046⟩,⟨(R u38 Z1937 38),(R Z6841 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4940 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R Z5802 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2207,Z7009,Z2207,Z2207⟩,Z3428⟩,⟨⟨(R u76 Z574 76),(R (R Z5164 u84 84) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1542 126),Z6182,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7493,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u80 Z787 80),(R (R Z5358 u26 26) u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u38 Z1729 38),Z6598,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7692 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4442,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5615,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6868,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z344 7),Z5045,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,Z5958,Z1361,Z1361⟩,⟨(R Z2266 u12 12),(R Z7130 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3505⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5202 u26 26) u90 90),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1589,Z6350,Z1589,Z1589⟩,⟨(R u121 Z2542 121),(R Z7526 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6686,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7742 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5426,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),Z6751,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2956 121),Z7777,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z6054,Z1391,Z1391⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7228 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3591⟩,⟨⟨(R u80 Z680 80),(R (R Z5315 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1635 80),Z6430,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2638 u52 52),(R Z7589 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4295 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5479 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1860 116),(R Z6808 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3022 57),Z7843,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4674,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5769,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z6972 u28 28),Z2177,Z2177⟩,Z3382⟩,⟨⟨Z493,(R Z5136 u84 84),Z493,Z493⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨(R u109 Z2429 109),(R Z7310 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3654⟩,⟨⟨(R u7 Z725 7),(R (R Z5342 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z6534 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7623,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z5531,Z1070,Z1070⟩,⟨Z1977,(R Z6845 u28 28),Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4946 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R Z5812 u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,Z7046,Z2242,Z2242⟩,Z3445⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5181 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1554,Z6206,Z1554,Z1554⟩,⟨Z2485,Z7505,Z2485,Z2485⟩,Z3713⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1758,Z6614,Z1758,Z1758⟩,⟨Z2836,Z7705,Z2836,Z2836⟩,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5623 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z6880,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨(R u71 Z364 71),(R (R Z5064 u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),Z5978,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2283 76),Z7149,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519⟩,⟨⟨Z620,(R (R Z5207 u26 26) u90 90),Z620,Z620⟩,⟨Z1597,Z6366,Z1597,Z1597⟩,⟨(R (R Z2581 u52 52) u54 54),Z7539,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3782⟩,⟨⟨(R u65 Z845 65),(R (R Z5401 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7747 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4256 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z5434 u107 107),Z926,Z926⟩,⟨Z1848,Z6757,Z1848,Z1848⟩,⟨(R u121 Z2963 121),Z7798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R Z4596 u107 107),Z247,Z247⟩,⟨(R u7 Z1141 7),Z5691,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6912,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3331⟩,⟨⟨Z436,(R Z5100 u84 84),Z436,Z436⟩,⟨Z1427,(R Z6062 u28 28),Z1427,Z1427⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7252 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3615⟩,⟨⟨(R u80 Z689 80),(R (R Z5321 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1643,Z6450,Z1643,Z1643⟩,⟨(R u116 Z2646 116),(R Z7593 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4306 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5497,Z973,Z973⟩,⟨Z1866,Z6815,Z1866,Z1866⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z314 7),(R Z4716 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,Z5777,Z1177,Z1177⟩,⟨Z2186,(R Z6982 u28 28),Z2186,Z2186⟩,Z3388⟩,⟨⟨(R Z515 u12 12),(R Z5152 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u125 125),Z6134,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2437,(R Z7333 u28 28),Z2437,Z2437⟩,Z3668⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5347 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1703 65),(R Z6546 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7633 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4382,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),Z5580,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),Z6851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z4951 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5845,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z7097 u28 28),Z2247,Z2247⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5189 u84 84) u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1564,Z6222,Z1564,Z1564⟩,⟨(R u80 Z2495 80),Z7514,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3753⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1762,Z6638,Z1762,Z1762⟩,⟨(R Z2850 u56 56),Z7723,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4084⟩⟩,⟨⟨⟨Z160,Z4490,Z160,Z160⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6888,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3254⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5069 u84 84) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,Z6002,Z1373,Z1373⟩,⟨(R u76 Z2288 76),Z7158,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3531⟩,⟨⟨(R u109 Z632 109),Z5251,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1602,Z6382,Z1602,Z1602⟩,⟨(R u116 Z2589 116),Z7548,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩,⟨⟨(R u65 Z853 65),(R (R Z5406 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,⟨(R u57 Z2937 57),(R Z7753 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4266 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5444,Z940,Z940⟩,⟨(R u116 Z1852 116),Z6794,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7808,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,(R Z4616 u107 107),Z290,Z290⟩,⟨(R u7 Z1148 7),(R Z5703 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6952,Z2151,Z2151⟩,Z3351⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5114 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z7266,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620⟩,⟨⟨Z696,(R (R Z5326 u26 26) u90 90),Z696,Z696⟩,⟨(R Z1654 u128 128),Z6490,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2655,Z7600,Z2655,Z2655⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5508,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6832,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z319 71),(R Z4919 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),Z5788,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2196,(R Z6994 u28 28),Z2196,Z2196⟩,Z3422⟩,⟨⟨(R u76 Z520 76),(R (R Z5159 u84 84) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1530 126),Z6150,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z7379,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u71 Z748 71),(R (R Z5353 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1718 38),(R Z6558 u28 28),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7688 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨Z87,Z4404,Z87,Z87⟩,⟨Z1082,Z5591,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5862,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z7102,Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u76 Z587 76),(R (R Z5196 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1580,Z6262,Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R Z7522 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3760⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1773,Z6658,Z1773,Z1773⟩,⟨Z2868,(R Z7736 u28 28),Z2868,Z2868⟩,Z4116⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4510,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1121,(R Z5663 u107 107),Z1121,Z1121⟩,⟨(R u38 Z2041 38),Z6892,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z6018,Z1378,Z1378⟩,⟨(R u109 Z2325 109),Z7204,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3547⟩,⟨⟨Z646,Z5275,Z646,Z646⟩,⟨Z1606,Z6402,Z1606,Z1606⟩,⟨(R u116 Z2602 116),(R Z7568 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨Z864,(R (R Z5411 u26 26) u90 90),Z864,Z864⟩,⟨Z1823,(R Z6738 u28 28),Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R Z7762 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5421,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z6745,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z7771,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4570,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z5670,Z1127,Z1127⟩,⟨(R u120 Z2075 120),Z6897,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z6038,Z1388,Z1388⟩,⟨(R u109 Z2336 109),Z7222,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3577⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5308 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6418,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z7581,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4290 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5471,Z958,Z958⟩,⟨Z1857,Z6801,Z1857,Z1857⟩,⟨(R u57 Z3019 57),Z7826,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4666,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5757 u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2167,Z6962,Z2167,Z2167⟩,Z3359⟩,⟨⟨(R u76 Z481 76),(R Z5132 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1476,Z6098,Z1476,Z1476⟩,⟨Z2411,Z7278,Z2411,Z2411⟩,Z3649⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6514,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7613,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1050,Z5516,Z1050,Z1050⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6842 u28 28),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z325 71),(R (R Z4942 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),(R Z5805 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2209,Z7012,Z2209,Z2209⟩,Z3430⟩,⟨⟨(R u76 Z575 76),(R Z5173 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1546 126),Z6190,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7494,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3708⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1741,Z6602,Z1741,Z1741⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7693 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4462,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5616,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6874,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z361 71),(R Z5052 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1362 u28 28),Z5962,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2267 u12 12),(R Z7132 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3506⟩,⟨⟨(R u76 Z592 76),(R (R Z5203 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1592,Z6354,Z1592,Z1592⟩,⟨(R u121 Z2548 121),(R Z7527 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨(R u1 Z823 1),(R (R Z5397 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z6690,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4246,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5429,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1845,Z6753,Z1845,Z1845⟩,⟨(R u121 Z2957 121),Z7778,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4586,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5678 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6905,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324⟩,⟨⟨(R u65 Z428 65),(R Z5088 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z6057,Z1392,Z1392⟩,⟨(R (R u109 Z2345 109) u125 125),Z7244,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3611⟩,⟨⟨(R u80 Z681 80),(R (R Z5317 u26 26) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1637,Z6434,Z1637,Z1637⟩,⟨(R u116 Z2642 116),(R Z7590 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5480 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1861 116),Z6811,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3029 57),Z7845,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4688,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5770 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6973,Z2180,Z2180⟩,Z3384⟩,⟨⟨Z509,(R (R Z5148 u84 84) u107 107),Z509,Z509⟩,⟨Z1485,Z6118,Z1485,Z1485⟩,⟨(R u109 Z2430 109),(R Z7322 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3658⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1698 65),(R Z6538 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7624,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),Z5550,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z4947 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5813 u107 107) u117 117),Z1235,Z1235⟩,⟨Z2243,Z7049,Z2243,Z2243⟩,Z3446⟩,⟨⟨(R u76 Z580 76),(R Z5185 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1557,Z6210,Z1557,Z1557⟩,⟨(R u80 Z2487 80),Z7507,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3716⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5375 u26 26) u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1759 u102 102),Z6626,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2843,Z7708,Z2843,Z2843⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5624 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6884,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5066 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1368,Z5986,Z1368,Z1368⟩,⟨(R u76 Z2284 76),Z7153,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3522⟩,⟨⟨(R Z621 u45 45),(R Z5213 u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1598,Z6370,Z1598,Z1598⟩,⟨(R (R Z2582 u52 52) u54 54),Z7541,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3783⟩,⟨⟨(R u65 Z847 65),(R (R Z5402 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z6717,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2920 120),(R Z7749 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4258 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5437,Z932,Z932⟩,⟨Z1849,Z6759,Z1849,Z1849⟩,⟨(R (R u121 Z2964 121) u125 125),Z7799,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z261,(R Z4602 u107 107),Z261,Z261⟩,⟨(R u7 Z1143 7),Z5696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6946,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3333⟩,⟨⟨Z440,(R Z5101 u84 84),Z440,Z440⟩,⟨(R u76 Z1430 76),Z6070,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7253 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3616⟩,⟨⟨(R u80 Z692 80),(R (R Z5322 u26 26) u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1644 80),(R Z6454 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2648 116),(R Z7594 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3860⟩⟩,⟨⟨⟨Z35,(R (R Z4307 u26 26) u90 90),Z35,Z35⟩,⟨Z976,Z5498,Z976,Z976⟩,⟨Z1871,Z6818,Z1871,Z1871⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),(R Z4720 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5781,Z1182,Z1182⟩,⟨Z2187,Z6988,Z2187,Z2187⟩,Z3390⟩,⟨⟨(R Z517 u12 12),(R Z5155 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1497 u125 125),Z6138,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2441 109),(R Z7355 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3670⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z6549 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7639,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4386 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z5586,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z333 71),Z5000,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5855,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z7099,Z2248,Z2248⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5192 u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1565,Z6230,Z1565,Z1565⟩,⟨(R u80 Z2498 80),Z7515,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3756⟩,⟨⟨(R u80 Z800 80),(R (R Z5380 u26 26) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1763 u102 102),Z6642,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2856 120),Z7727,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4494,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1116,Z5642,Z1116,Z1116⟩,⟨Z2024,Z6889,Z2024,Z2024⟩,Z3256⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1374,Z6006,Z1374,Z1374⟩,⟨(R Z2289 u107 107),Z7163,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3534⟩,⟨⟨(R u109 Z635 109),Z5256,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1603,Z6386,Z1603,Z1603⟩,⟨(R u116 Z2590 116),Z7557,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),(R (R Z5407 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z6721 u28 28),Z1819,Z1819⟩,⟨(R u57 Z2939 57),(R Z7754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4268 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5452,Z941,Z941⟩,⟨Z1853,Z6795,Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,(R Z4618 u107 107),Z294,Z294⟩,⟨(R u7 Z1149 7),Z5707,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u46 46),Z6955,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3352⟩,⟨⟨(R Z462 u12 12),(R Z5125 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,Z6081,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z7267,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642⟩,⟨⟨Z703,(R (R Z5327 u26 26) u90 90),Z703,Z703⟩,⟨Z1659,(R Z6494 u28 28),Z1659,Z1659⟩,⟨Z2656,Z7605,Z2656,Z2656⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5509,Z1023,Z1023⟩,⟨(R u38 Z1925 38),Z6835,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4921 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R Z5796 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,(R Z6995 u28 28),Z2198,Z2198⟩,Z3424⟩,⟨⟨(R u76 Z522 76),(R (R Z5160 u84 84) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1535 126),Z6154,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z7388,Z2459,Z2459⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1723 38),(R Z6566 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7689 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1088,Z5596,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z338 7),(R Z5022 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R Z5864 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z7103,Z2256,Z2256⟩,Z3500⟩,⟨⟨(R u76 Z588 76),(R (R Z5198 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1583,Z6266,Z1583,Z1583⟩,⟨(R u57 Z2512 57),(R Z7523 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3762⟩,⟨⟨(R u80 Z808 80),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1779,Z6670,Z1779,Z1779⟩,⟨Z2869,(R Z7737 u28 28),Z2869,Z2869⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4554 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1123,Z5665,Z1123,Z1123⟩,⟨(R Z2055 u56 56),Z6893,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z6026,Z1379,Z1379⟩,⟨(R u109 Z2326 109),(R Z7205 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3550⟩,⟨⟨Z652,(R Z5279 u107 107),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6406,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7570,Z2611,Z2611⟩,Z3806⟩,⟨⟨Z877,(R (R (R Z5413 u26 26) u90 90) u117 117),Z877,Z877⟩,⟨Z1825,Z6740,Z1825,Z1825⟩,⟨(R u57 Z2946 57),(R Z7763 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4184 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30200 ok30200)
