import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s24266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864790091347263540) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 138001058578458) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 855785095410728998) (lf 44535120453701) (lf 44535120453701)) (lf 3277083)) (node (node (lf 1155211) (lf 1008906378532306998) (lf 1155211) (lf 1155211)) (node (lf 837765199679471754) (lf 138002265882694) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843418185) (lf 1071961172301512766) (lf 62127843418185) (lf 62127843418185)) (lf 98963563118603)) (node (node (lf 5570207763) (lf 105559962107968) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 101164197281800) (lf 3959857203) (lf 3959857203)) (lf 53332690018385) (lf 819738699897421848)) (node (node (lf 12416393353) (lf 7517028452) (lf 12416393353) (lf 12416393353)) (node (lf 1126004372998078618) (lf 828753600833699860) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2056371) (lf 8264952087519248678956))) (node (node (node (lf 1204363) (lf 954862084565925940) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 1130517866685792292) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 792726998811541546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3211569)) (node (node (lf 7526974222789667537028) (lf 864793389076840506) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 630578719320277000) (lf 792728653582860428) (lf 792728653582860428)) (lf 6107586627) (lf 102262098051083)) (node (node (lf 46731190542357) (lf 116554944118856) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557179428) (lf 909801897425715208) (lf 3557179428) (lf 3557179428)) (lf 15235301538) (lf 837753100688637976)) (node (node (lf 837755303000948874) (lf 1130517864806744072) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 864796144299262110) (lf 999880487445512212) (lf 864796144299262110) (lf 864796144299262110)) (lf 7986733119) (lf 7822284272944942678060))) (node (node (node (lf 4630814725) (lf 7822257256844736544822) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1130511270018580522) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323595) (lf 96762929397808) (lf 130306155323595) (lf 130306155323595)) (lf 3244363)) (node (node (lf 1302673) (lf 954865382295502906) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 828744803935240200) (lf 11879702699) (lf 11879702699)) (lf 117112082825364) (lf 1008922871206674443)) (node (node (lf 117108525670533) (lf 112157702963276) (lf 117108525670533) (lf 117108525670533)) (node (lf 828762948696850582) (lf 6272640659568023879692) (lf 828762948696850582) (lf 828762948696850582)) (lf 58830449360938) (lf 7822338305145354944536)) (node (node (lf 6375596055) (lf 137998105247756) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 936831191771381782) (lf 4765294659) (lf 4765294659)) (lf 3285391) (lf 954857685714108460))) (node (node (node (lf 1122439) (lf 954863182198407222) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 16845832262) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 12348751942) (lf 7449747535) (lf 7449747535)) (lf 3219847)) (node (node (lf 5435957261) (lf 954868679756546112) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8781397851398063046664) (lf 62125695672337) (lf 62125695672337)) (lf 52232909840411) (lf 6715317487938654404632)) (node (node (lf 12282175639) (lf 116555749556308) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 7453340366678639755276) (lf 12416622745) (lf 12416622745)) (lf 16040706222) (lf 774704903854850076)) (node (node (lf 15100780697) (lf 1130494776001740822) (lf 15100780697) (lf 15100780697)) (node (lf 55531042086981) (lf 792723699068698660) (lf 55531042086981) (lf 55531042086981)) (lf 3211535) (lf 7084369478396991160372)))) (node (node (node (node (lf 286731) (lf 954862082686779444) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 1130514567479771162) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 936849888703545382) (lf 44535120453641) (lf 44535120453641)) (lf 3162407)) (node (node (lf 1155085) (lf 100063075057718) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 138004682096710) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 936856480538820676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 100064618692662)) (node (node (lf 10134659219) (lf 1008911876493148224) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 855758700689211400) (lf 3959840803) (lf 3959840803)) (lf 6510280784) (lf 819738701776470040)) (node (node (lf 50029725442067) (lf 1130484879457419272) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 765693306419363860) (lf 35738356244535) (lf 35738356244535)) (lf 137454121795762) (lf 7822239236948668891180))) (node (node (node (lf 1597587) (lf 98963563429940) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 138001058676774) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 8781505956480817807402) (lf 927853687049044106) (lf 927853687049044106)) (lf 3350935)) (node (node (lf 139271) (lf 864793390150582330) (lf 139271) (lf 139271)) (node (lf 1062946280693858444) (lf 6124985639985762959368) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14295916691) (lf 105560230330379)) (node (node (lf 83417800140907063963435012) (lf 123152013983816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918116) (lf 5534689831825006821388) (lf 101167217918116) (lf 101167217918116)) (lf 6778552356) (lf 8265006119719660945432)) (node (node (lf 1946370060) (lf 1130485979237498892) (lf 1946370060) (lf 1946370060)) (node (lf 4362584112) (lf 738672806958759958) (lf 4362584112) (lf 4362584112)) (lf 7919616062) (lf 864785693971841068))) (node (node (node (lf 13221568645) (lf 837769593094619190) (lf 13221568645) (lf 13221568645)) (node (lf 1515687) (lf 138000118513706) (lf 1515687) (lf 1515687)) (node (lf 114912724033677) (lf 882809992917844030) (lf 114912724033677) (lf 114912724033677)) (lf 3342673)) (node (node (lf 1433739) (lf 102261427224634) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 7674521149379438624776) (lf 11745452199) (lf 11745452199)) (lf 14899888278) (lf 7114276875)) (node (node (lf 7822122132367603810436) (lf 112157703045196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 828755799320117260) (lf 12416639157) (lf 12416639157)) (lf 62129856929895) (lf 954846690597830680)) (node (node (lf 1564831) (lf 1130494775867523092) (lf 1564831) (lf 1564831)) (node (lf 5570617411) (lf 828753601236353050) (lf 5570617411) (lf 5570617411)) (lf 3178761) (lf 94564711612460))) (node (node (node (lf 9739988966106397196292) (lf 100063074910262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58826892337187) (lf 138003608961118) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 111063023157322) (lf 6375989319) (lf 6375989319)) (lf 774704900767711243)) (node (node (lf 9731940489) (lf 105560633049152) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 7674611221371986198536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 51683154018330) (lf 774702705636900888)) (node (node (lf 1253401) (lf 123152148201562) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 76971720097804) (lf 1515673) (lf 1515673)) (lf 7584202800) (lf 819740900128636956)) (node (node (lf 12953264273) (lf 1130507970141470742) (lf 12953264273) (lf 12953264273)) (node (lf 117111747289283) (lf 855774093852000292) (lf 117111747289283) (lf 117111747289283)) (lf 3326223) (lf 819754094939258932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98963563282484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1130494776941264932) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 855775194571587622) (lf 48933166948361) (lf 48933166948361)) (lf 3309863)) (node (node (lf 81000834017453136196747268) (lf 100062404050998) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741830492172) (lf 1130534361910591562) (lf 24741830492172) (lf 24741830492172)) (node (lf 123159329751244) (lf 1071971067906097222) (lf 123159329751244) (lf 123159329751244)) (lf 864793387331960843)) (node (node (lf 12013723795) (lf 105560633278528) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 7674728314962298044424) (lf 12148170915) (lf 12148170915)) (lf 17248821457) (lf 7084387477402337886232)) (node (node (lf 85232590831888008332066826) (lf 1130494775062216712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592287) (lf 792714904183635988) (lf 4362592287) (lf 4362592287)) (lf 2105529) (lf 819749697698054188))) (node (node (node (lf 1409359877) (lf 1008905280094470196) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1130514568285077542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 101166881488944) (lf 113263322349706) (lf 113263322349706)) (lf 3162439)) (node (node (lf 385035) (lf 102261292859450) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 666607516339306504) (lf 4228259887) (lf 4228259887)) (lf 48933972254741) (lf 9060515912)) (node (node (lf 99516339626131) (lf 7114358856) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 675616915825278988) (lf 34638307581975) (lf 34638307581975)) (lf 61029808136231) (lf 864774698855563288)) (node (node (lf 86322065875085) (lf 1130496974353940492) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575609) (lf 792716003695263766) (lf 12953575609) (lf 12953575609)) (lf 17248821441) (lf 94564711465004))) (node (node (node (lf 11074183301) (lf 7822284278442500816950) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 1130507971886301232) (lf 1450149) (lf 1450149)) (node (lf 936861435992506508) (lf 1071961177267748926) (lf 936861435992506508) (lf 936861435992506508)) (lf 3342681)) (node (node (lf 1695879) (lf 1008908577958264890) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 693629114103578632) (lf 16040452263) (lf 16040452263)) (lf 14899888278) (lf 123152416636939)) (node (node (lf 7822230220957885309060) (lf 116555346821204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 8781415867995595816972) (lf 12953526455) (lf 12953526455)) (lf 7584211023) (lf 1008889886126374936)) (node (node (lf 14966579355) (lf 1130507970007253012) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 792718201510559770) (lf 14161633475) (lf 14161633475)) (lf 3293449) (lf 1008900881242652716))) (node (node (node (lf 9740205143287027277830) (lf 918834386655871030) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 1130517868430622782) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 130854232637528) (lf 14966989007) (lf 14966989007)) (lf 837764092583575563)) (node (node (lf 1187977) (lf 918839884616663104) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 7453277314084833198088) (lf 12953460911) (lf 12953460911)) (lf 6510338127) (lf 7084360455804573614104)) (node (node (lf 48929945329673) (lf 7517012058) (lf 48929945329673) (lf 48929945329673)) (node (lf 34088820293674) (lf 8191264172823892541452) (lf 34088820293674) (lf 34088820293674)) (lf 974931) (lf 85768618442780)) (node (node (lf 1008893188419813520) (lf 1130517865746268182) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 112163408068740) (lf 936838887815823396) (lf 112163408068740) (lf 112163408068740)) (lf 3162391) (lf 837768492777685044)))) (node (node (node (node (lf 1597573) (lf 8265096207105371308084) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1130507971080994852) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 91265371258918) (lf 58829979623499) (lf 58829979623499)) (lf 3244331)) (node (node (lf 112710479093893) (lf 100063075156022) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 138004682096728) (lf 130303739125901) (lf 130303739125901)) (lf 123159329751184) (lf 102261695397895)) (node (node (lf 1220629) (lf 112156897542216) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 74772696842248) (lf 12282388627) (lf 12282388627)) (lf 7181475939) (lf 837753099614896152)) (node (node (lf 102814874558611) (lf 1130507969201946632) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 101165002588180) (lf 106115691405495) (lf 106115691405495)) (lf 2056429) (lf 8264979109117012951084))) (node (node (node (lf 2483134469) (lf 98963563528244) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 1130534359494672422) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 7453340386469849055280) (lf 42336231399437) (lf 42336231399437)) (lf 3293511)) (node (node (lf 647215) (lf 8265060181606887161914) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8191020976244990836744) (lf 7449468971) (lf 7449468971)) (lf 48384216432660) (lf 1008918473160097803)) (node (node (lf 117108525703317) (lf 7517061192) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841239) (lf 7453178237092054122508) (lf 105015642841239) (lf 105015642841239)) (lf 58830516477995) (lf 83569595187224)) (node (node (lf 2080595991) (lf 1130511268005314572) (lf 2080595991) (lf 2080595991)) (node (lf 17248559289) (lf 882787996242837526) (lf 17248559289) (lf 17248559289)) (lf 3219847) (lf 918828888023990316))) (node (node (node (lf 73735) (lf 864791190858891318) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 138000521166896) (lf 12416589961) (lf 12416589961)) (node (lf 1695823) (lf 107764488273988) (lf 1695823) (lf 1695823)) (lf 3244399)) (node (node (lf 7600842271574581133446) (lf 102261695758394) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 828753600028393480) (lf 35737416622125) (lf 35737416622125)) (lf 53332287234073) (lf 7517011975)) (node (node (lf 10256632912558071889926) (lf 1008922871877861460) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526453) (lf 909828289194442764) (lf 12953526453) (lf 12953526453)) (lf 110620845065368920025317422) (lf 83570400722968)) (node (node (lf 12953313437) (lf 1130525562193559572) (lf 12953313437) (lf 12953313437)) (node (lf 55530505150531) (lf 101165405241370) (lf 55530505150531) (lf 55530505150531)) (lf 3244301) (lf 94565114363948))) (node (node (node (lf 106507) (lf 954863183272247350) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1130517868833275972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 936853181466984510) (lf 16040845519) (lf 16040845519)) (lf 94567328989228)) (node (node (lf 14027202705) (lf 954868681233039424) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 882806691161735176) (lf 12953460881) (lf 12953460881)) (lf 15101321423) (lf 810731502655930392)) (node (node (lf 10268893321) (lf 123152416669792) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 6493929535256949604372) (lf 105015911276699) (lf 105015911276699)) (lf 679987) (lf 85769021341724)) (node (node (lf 1008911880117485712) (lf 1130493676758532122) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12027628456416746422278) (lf 7453250308979743342630) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3293463) (lf 7822284277342989189172))))) (node (node (node (node (node (lf 155653) (lf 864790091615698996) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 1130507970409906202) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 882806693175001126) (lf 48933166964805) (lf 48933166964805)) (lf 3293467)) (node (node (lf 1269899) (lf 100062269751350) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 138002668585030) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 936856480001867844) (lf 62128917192781) (lf 62128917192781)) (lf 837769590141796363)) (node (node (lf 1812127763) (lf 105560230543424) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 999900281473581064) (lf 3557187619) (lf 3557187619)) (lf 53332622901328) (lf 7822239225953552613400)) (node (node (lf 828746454143238280) (lf 7517061220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998013082) (lf 7453232284685629177876) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1859795) (lf 810742497772208172))) (node (node (node (lf 1335435) (lf 98962758123572) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 1130534359360454692) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385855918090) (lf 936849888971980842) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3244337)) (node (node (lf 7527046280383705464964) (lf 8265006138411358617658) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 7453115184498247565320) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6107586579) (lf 105562176553024)) (node (node (lf 29138736029701) (lf 116555078336584) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557179412) (lf 8781559980984648679432) (lf 3557179412) (lf 3557179412)) (lf 6778798148) (lf 837753101091291160)) (node (node (lf 837756402512576650) (lf 137997836812296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144030826654) (lf 1071938082557181972) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449862207) (lf 864785692495446060))) (node (node (node (lf 9463472261) (lf 837769592289312822) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 138000118366250) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 909823887658270768) (lf 114912724082829) (lf 114912724082829)) (lf 3293515)) (node (node (lf 1433745) (lf 954865383100809274) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 7231799291609604079624) (lf 11879702695) (lf 11879702695)) (lf 14295793812) (lf 116555346771979)) (node (node (lf 117110136348821) (lf 1008918473428697164) (lf 117110136348821) (lf 117110136348821)) (node (lf 855785096552431766) (lf 828753600296828940) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480301) (lf 8265060162915189489688)) (node (node (lf 6375858207) (lf 1130525561656688652) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 999881586957287446) (lf 5033730115) (lf 5033730115)) (lf 3293443) (lf 954857685848326188))) (node (node (node (lf 1237127) (lf 100061598515254) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 138002266783818) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 122058139484230) (lf 5302214727) (lf 5302214727)) (lf 774702707851493400)) (node (node (lf 3288473609) (lf 105559156654144) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 6494019600652427411464) (lf 62126769446929) (lf 62126769446929)) (lf 50033349713947) (lf 774702703623634968)) (node (node (lf 12282159251) (lf 116555346919508) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 8781505939988143390732) (lf 12953526425) (lf 12953526425)) (lf 16040706222) (lf 6715425576528734748700)) (node (node (lf 12953297041) (lf 1130496975025029142) (lf 12953297041) (lf 12953297041)) (node (lf 55531042021381) (lf 101166076182564) (lf 55531042021381) (lf 55531042021381)) (lf 3244303) (lf 819754093060210740)))) (node (node (node (node (lf 286739) (lf 98962757976116) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1130517866014703642) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 101166210547750) (lf 48933166964745) (lf 48933166964745)) (lf 3211559)) (node (node (lf 80999653353768227677749252) (lf 1008906378800791606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1130517869235929162) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 999906875724726340) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 100062672109579)) (node (node (lf 10403094675) (lf 1008911876761583680) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 7674701293364533772296) (lf 3959840787) (lf 3959840787)) (lf 141302345490641) (lf 819738701910687768)) (node (node (lf 50031738724379) (lf 1130485978969063432) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 8781415872393642328084) (lf 4362592315) (lf 4362592315)) (lf 974951) (lf 819749696221659180))) (node (node (node (lf 1597603) (lf 1008905279289163828) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1130507971215212582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 936842186350706730) (lf 927853687049044106) (lf 927853687049044106)) (lf 3178821)) (node (node (lf 253969) (lf 864793390553235514) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 6272559592575707807752) (lf 1433647) (lf 1433647)) (lf 1728707) (lf 105562445267008)) (node (node (lf 83418980732527781374738436) (lf 123152416637000) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101167217918100) (lf 7453151215494289850380) (lf 101167217918100) (lf 101167217918100)) (lf 61029808365607) (lf 864774698050256920)) (node (node (lf 1946320908) (lf 1130488178260787212) (lf 1946320908) (lf 1946320908)) (node (lf 532542) (lf 828753600967917590) (lf 532542) (lf 532542)) (lf 7382745150) (lf 954857684640268332))) (node (node (node (lf 10000375941) (lf 837769593363054646) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 1130525563669954602) (lf 1368201) (lf 1368201)) (node (lf 130306155323533) (lf 104465953243198) (lf 130306155323533) (lf 130306155323533)) (lf 3178841)) (node (node (lf 1695883) (lf 102261695660090) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 675614716802023432) (lf 12819226795) (lf 12819226795)) (lf 14899888278) (lf 9329000538)) (node (node (lf 7822230220957885309074) (lf 112157300408396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 7010528436916257636364) (lf 101717107974297) (lf 101717107974297)) (lf 7584211051) (lf 954846691403137048)) (node (node (lf 1826975) (lf 1130496974890811412) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 7674611231267590848538) (lf 13624713411) (lf 13624713411)) (lf 3211529) (lf 94564845830188))) (node (node (node (lf 79791760533807327459983364) (lf 7822338321638029361206) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 138004682702958) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 114361558040656) (lf 7449731143) (lf 7449731143)) (lf 864776894657298443)) (node (node (lf 1187981) (lf 7822338327135587500096) (lf 1187981) (lf 1187981)) (node (lf 91882494649641645491191824) (lf 765686709349597192) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 50033282596890) (lf 774702705905336344)) (node (node (lf 13745439023113) (lf 123152819290202) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 999876089399001100) (lf 1531963) (lf 1531963)) (lf 62129789599792) (lf 837755298638151708)) (node (node (lf 15101075609) (lf 1130511268676403222) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289221) (lf 855774095059959844) (lf 117111747289221) (lf 117111747289221)) (lf 3178773) (lf 819754095341912116)))) (node (node (node (node (lf 1106053) (lf 7822338320538517733428) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1130496975964553252) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 882796792335859750) (lf 48933703852041) (lf 48933703852041)) (lf 3326247)) (node (node (lf 95118293082253) (lf 100062672486454) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1130525566220091472) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 122052099637318) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 102263641817146)) (node (node (lf 12013756563) (lf 105560230641728) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 882780299661443080) (lf 12148170899) (lf 12148170899)) (lf 140752589668560) (lf 837753098406936600)) (node (node (lf 85232590957989897477251082) (lf 1130496974085505032) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 8781442893991406600212) (lf 4228341815) (lf 4228341815)) (lf 2097336) (lf 837764093523214380))) (node (node (node (lf 2483101701) (lf 98962892423220) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 1130517866820010022) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 936849889374634032) (lf 1679437) (lf 1679437)) (lf 3211591)) (node (node (lf 253959) (lf 102261427077178) (lf 253959) (lf 253959)) (node (lf 7449485359) (lf 7453151213295266594824) (lf 7449485359) (lf 7449485359)) (lf 48384216547396) (lf 9060532296)) (node (node (lf 117108525670547) (lf 7517012040) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 6272586616372495335436) (lf 101717107957911) (lf 101717107957911)) (lf 531485236082262086) (lf 918817891968155672)) (node (node (lf 10537312397) (lf 1130500272888872972) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 101165136658454) (lf 12953575601) (lf 12953575601)) (lf 3162371) (lf 94564845682732))) (node (node (node (lf 13221666949) (lf 864791190053584950) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 138000521019440) (lf 12416491657) (lf 12416491657)) (node (lf 1062963875027697804) (lf 107764488126532) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3293535)) (node (node (lf 1433759) (lf 1008908578226700346) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 738665110377365512) (lf 16040583343) (lf 16040583343)) (lf 53332287332425) (lf 123152819290123)) (node (node (lf 1237015) (lf 116555749474388) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 792710504929165324) (lf 12416639129) (lf 12416639129)) (lf 7449960551) (lf 1008889886260592664)) (node (node (lf 12819095703) (lf 137998641971220) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 882806692369694746) (lf 15235375299) (lf 15235375299)) (lf 3326217) (lf 1008900881645305900))) (node (node (node (lf 10268844169) (lf 918834387058524214) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 1130525565012131902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 882809985267433534) (lf 16040730831) (lf 16040730831)) (lf 94562832187399)) (node (node (lf 14026940553) (lf 8265096213702441074752) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 792708307113869320) (lf 12953460909) (lf 12953460909)) (lf 6376087631) (lf 810731500642664472)) (node (node (lf 10268893333) (lf 7114375258) (lf 10268893333) (lf 10268893333)) (node (lf 34088820293658) (lf 8781559983183671934988) (lf 34088820293658) (lf 34088820293658)) (lf 974899) (lf 85768752807964)) (node (node (lf 1008911880251736216) (lf 137998776336406) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 116561454579844) (lf 936838888352776228) (lf 116561454579844) (lf 116561454579844)) (lf 3211543) (lf 8264979113515059462196)))) (node (node (node (node (lf 1204359) (lf 954862083760619572) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1130511269615927332) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 909818390100131878) (lf 58829979639883) (lf 58829979639883)) (lf 3260715)) (node (node (lf 112711552835717) (lf 100063075188790) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1130534363252768862) (lf 97318390243469) (lf 97318390243469)) (lf 123159329734800) (lf 102263641948218)) (node (node (lf 29138736029715) (lf 112157031759944) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824099) (lf 999873890375745544) (lf 12550824099) (lf 12550824099)) (lf 6778806339) (lf 8264979098121896673304)) (node (node (lf 6862900449933387776138) (lf 1130511267736879112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 882786896731209748) (lf 105015911309471) (lf 105015911309471)) (lf 2105581) (lf 837764095536480300))) (node (node (node (lf 4630618117) (lf 98963563561012) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 1130500274902138922) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 855780692129726512) (lf 44535388872717) (lf 44535388872717)) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 918836585410691130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8781316786604770230280) (lf 4228243495) (lf 4228243495)) (lf 117112149942421) (lf 112157300195339)) (node (node (lf 117108257235077) (lf 954875277229064268) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 8191048000041778364428) (lf 105015642742935) (lf 105015642742935)) (lf 60480320979018) (lf 83569729404952)) (node (node (lf 4228112411) (lf 137998105100300) (lf 4228112411) (lf 4228112411)) (node (lf 17248559281) (lf 936831191234428950) (lf 17248559281) (lf 17248559281)) (lf 3227907) (lf 918828889500385324))) (node (node (node (lf 188423) (lf 864791191127326774) (lf 188423) (lf 188423)) (node (lf 1515697) (lf 1130525564072607792) (lf 1515697) (lf 1515697)) (node (lf 5436465227) (lf 999906881764573252) (lf 5436465227) (lf 5436465227)) (lf 3285391)) (node (node (lf 1187857) (lf 102262098411578) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 747672309632122888) (lf 62126769446959) (lf 62126769446959)) (lf 12691792317210304249880) (lf 7517011979)) (node (node (lf 10256632915856673923078) (lf 1008922872280514644) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953526453) (lf 936849886958714892) (lf 12953526453) (lf 12953526453)) (lf 1958094) (lf 83569998086168)) (node (node (lf 15100797085) (lf 1130534358286712852) (lf 15100797085) (lf 15100797085)) (node (lf 46734412161093) (lf 828753601907441700) (lf 46734412161093) (lf 46734412161093)) (lf 3293453) (lf 94565517017132))) (node (node (node (lf 221195) (lf 954863183406465078) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 138001863344196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978771065200842) (lf 104459510792254) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 864790088797028363)) (node (node (lf 1204243) (lf 954868681635692608) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 101164197134344) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101321375) (lf 810731503327019032)) (node (node (lf 12416393367) (lf 123152819322976) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 828744804740546580) (lf 105015911211163) (lf 105015911211163)) (lf 64877763379250) (lf 85769423994908)) (node (node (lf 1335331) (lf 1130494776270176282) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 765703202024013862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3326231) (lf 864790090541957172))))) (node (node (node (node (node (lf 286725) (lf 864790092018352180) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 1130511268944838682) (lf 6644129827) (lf 6644129827)) (node (lf 40136939708425) (lf 101166210400294) (lf 40136939708425) (lf 40136939708425)) (lf 3178789)) (node (node (lf 1400971) (lf 100062403969078) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 16845045830) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 107758045675588) (lf 62128917192777) (lf 62128917192777)) (lf 864791188308672523)) (node (node (lf 3422773267) (lf 105560633196608) (lf 3422773267) (lf 3422773267)) (node (lf 3557187603) (lf 1071957875511640072) (lf 3557187603) (lf 3557187603)) (lf 6510329944) (lf 819738701105381400)) (node (node (lf 1269787) (lf 7517061222) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 6494019607249497178132) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859763) (lf 810742498040643628))) (node (node (node (lf 1597579) (lf 98962892341300) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1130496976098770982) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385788735498) (lf 101166478983210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3309873)) (node (node (lf 7527046286980976582794) (lf 864793389747929146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 630578720528236552) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1745107) (lf 105559156588551)) (node (node (lf 46732801155093) (lf 116555749425224) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140413874196) (lf 936823495189987336) (lf 29140413874196) (lf 29140413874196)) (lf 6778798116) (lf 864774696171208728)) (node (node (lf 1286173) (lf 1130525561388253192) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 909808494495481876) (lf 860289795624386718) (lf 860289795624386718)) (lf 7919747166) (lf 864785693166534700))) (node (node (node (lf 10000343173) (lf 8264979114614571089974) (lf 10000343173) (lf 10000343173)) (node (lf 1450151) (lf 1130514568553513002) (lf 1450151) (lf 1450151)) (node (lf 112713566560397) (lf 936845485422542896) (lf 112713566560397) (lf 112713566560397)) (lf 3178833)) (node (node (lf 1695889) (lf 1008908577555562554) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 675614715594063880) (lf 12819243183) (lf 12819243183)) (lf 14967005335) (lf 116555749425159)) (node (node (lf 117110136283269) (lf 112157031956556) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 747674508655378444) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906472108) (lf 918817893578801176)) (node (node (lf 1302683) (lf 1130534357749841932) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 1071939182068957206) (lf 5570601027) (lf 5570601027)) (lf 3318163) (lf 954857686116761644))) (node (node (node (lf 1368199) (lf 100062269603894) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 138002669437008) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 130854232637510) (lf 6375989323) (lf 6375989323)) (lf 83571943997464)) (node (node (lf 5435957257) (lf 105559827742784) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 765686708141637640) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 51683154083914) (lf 7822194189957278826520)) (node (node (lf 12282224791) (lf 116555749572692) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 909804095509413900) (lf 1581241) (lf 1581241)) (lf 62129856716849) (lf 7822230220953321111580)) (node (node (lf 15100780689) (lf 1130500273559961622) (lf 15100780689) (lf 15100780689)) (node (lf 97926090784102505085681668) (lf 936849888569327652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3260687) (lf 7822239241346715402292)))) (node (node (node (node (lf 548883) (lf 98962892193844) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1130525562596212762) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 999900283486847014) (lf 48933703852101) (lf 48933703852101)) (lf 3227943)) (node (node (lf 81000833945388945089052676) (lf 1008906378935009334) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299309604) (lf 138002265997386) (lf 26391299309604) (lf 26391299309604)) (node (lf 101553901350691461298487312) (lf 114355115524166) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 100063074762759)) (node (node (lf 14161191059) (lf 105559962189888) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 855758701897170952) (lf 12282405043) (lf 12282405043)) (lf 15101321425) (lf 819738702179123224)) (node (node (lf 50031738740763) (lf 1130488177992351752) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592311) (lf 828759098391920660) (lf 4362592311) (lf 4362592311)) (lf 974903) (lf 819749696892747820))) (node (node (node (lf 7158066364012550996100) (lf 1008905279423381556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1130511269750145062) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532298) (lf 93464394514474) (lf 113263389532298) (lf 113263389532298)) (lf 3195205)) (node (node (lf 385041) (lf 102260621770810) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 6493920521460625080328) (lf 3288719403) (lf 3288719403)) (lf 1728659) (lf 105560632983563)) (node (node (lf 99516071190675) (lf 123152819290184) (lf 99516071190675) (lf 99516071190675)) (node (lf 101167217803412) (lf 666609716570521612) (lf 101167217803412) (lf 101167217803412)) (lf 65428391780423) (lf 864774698184474648)) (node (node (lf 10537361557) (lf 1130493675819008012) (lf 10537361557) (lf 10537361557)) (node (lf 532528) (lf 765694405930991638) (lf 532528) (lf 532528)) (lf 2105569) (lf 94564040376364))) (node (node (node (lf 11074117765) (lf 864791188845625398) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 1130534359763107882) (lf 12416589989) (lf 12416589989)) (node (lf 130305886822541) (lf 936853188446388286) (lf 130305886822541) (lf 130305886822541)) (lf 3227993)) (node (node (lf 1302663) (lf 102262098313274) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8781325793804024987656) (lf 16040452267) (lf 16040452267)) (lf 1720470) (lf 7516930059)) (node (node (lf 7822230218758660702340) (lf 112157703094348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 7453250294686092181516) (lf 12416639157) (lf 12416639157)) (lf 7584211047) (lf 83569729552408)) (node (node (lf 10671579287) (lf 1130500273425743892) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 765696604954247194) (lf 14161584323) (lf 14161584323)) (lf 3227913) (lf 94565114265644))) (node (node (node (lf 9740205138888510980100) (lf 918834385582129206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 138001460543550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1071971072872398928) (lf 7449862223) (lf 7449862223)) (lf 85769423388683)) (node (node (lf 11879456909) (lf 918839883140268096) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 8781415865796572561416) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1826911) (lf 774702706307989528)) (node (node (lf 48929945346069) (lf 6845923418) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115755) (lf 1071933684510670860) (lf 34638576115755) (lf 34638576115755)) (lf 7583957040) (lf 864776896402423836)) (node (node (lf 15101075601) (lf 137998776188950) (lf 15101075601) (lf 15101075601)) (node (lf 116561924366530) (lf 8781505953182282924068) (lf 116561924366530) (lf 116561924366530)) (lf 3195157) (lf 819754095744565300)))) (node (node (node (node (lf 1204357) (lf 8265060178308352278580) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1130500274499485732) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 909818389160575014) (lf 1663051) (lf 1663051)) (lf 3162411)) (node (node (lf 112710479126669) (lf 100063075139638) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 1130534362313244752) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791199888) (lf 130849266401350) (lf 114912791199888) (lf 114912791199888)) (lf 102263910252602)) (node (node (lf 14161240211) (lf 105560633327680) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 909801896486158344) (lf 12550856883) (lf 12550856883)) (lf 1859683) (lf 7527109335172172431384)) (node (node (lf 85232590957989897410068490) (lf 1130500272620437512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 101165002440724) (lf 4228341791) (lf 4228341791)) (lf 2056379) (lf 7527109346167288709164))) (node (node (node (lf 4630585349) (lf 98963563511860) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 137999850078246) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 101166881636400) (lf 44535388921925) (lf 44535388921925)) (lf 3227975)) (node (node (lf 385055) (lf 102261695512634) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 7674512142180183867400) (lf 3154468903) (lf 3154468903)) (lf 48384216547348) (lf 9060565064)) (node (node (lf 117110136283283) (lf 7114375240) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 828747003226963980) (lf 105015777091751) (lf 105015777091751)) (lf 531485236082262054) (lf 954846689523990552)) (node (node (lf 86321998758028) (lf 138001058463756) (lf 86321998758028) (lf 86321998758028)) (node (lf 17248559295) (lf 936849887629803542) (lf 17248559295) (lf 17248559295)) (lf 3187075) (lf 94565114118188))) (node (node (node (lf 13221798021) (lf 8265006136212335362102) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 1130514568956166192) (lf 1515685) (lf 1515685)) (node (lf 1062962225558880396) (lf 909834889216999492) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3318163)) (node (node (lf 1695903) (lf 1008908578629353530) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 6272640657369000624136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 53332287332377) (lf 6845923339)) (node (node (lf 84022336846697872777953286) (lf 1008922871475208276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515703) (lf 7674638245168773726220) (lf 1515703) (lf 1515703)) (lf 7449960527) (lf 1008889886931681304)) (node (node (lf 14966579351) (lf 1130514567077117972) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064244931) (lf 101165405093914) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 3178765) (lf 94565114347564))) (node (node (node (lf 684626317392527492) (lf 954863182601158710) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 1130534361105285182) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 7674728344649111994430) (lf 14966972619) (lf 14966972619)) (lf 94567328956460)) (node (node (lf 1450129) (lf 954868680830386240) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 8781442887394336833544) (lf 11879686289) (lf 11879686289)) (lf 6376087583) (lf 7822230218754297856024)) (node (node (lf 84122774184073) (lf 7517028442) (lf 84122774184073) (lf 84122774184073)) (node (lf 34088820228122) (lf 1071933684510818316) (lf 34088820228122) (lf 34088820228122)) (lf 811091) (lf 85769021243420)) (node (node (lf 1008911880251736208) (lf 1130525562327777302) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 954875284410613892) (lf 828755801064947750) (lf 954875284410613892) (lf 954875284410613892)) (lf 3227927) (lf 837768493851426868)))) (node (node (node (node (lf 1335431) (lf 954862083894837300) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 137999715713060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 936839987864404006) (lf 58829979607107) (lf 58829979607107)) (lf 3309867)) (node (node (lf 112711552966797) (lf 864793387868880954) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 5460866824533992112136) (lf 130304007577741) (lf 130304007577741)) (lf 1728595) (lf 102261695397899)) (node (node (lf 29139004465171) (lf 112157300195400) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 1071931485487415304) (lf 12550824083) (lf 12550824083)) (lf 6778806307) (lf 837753100285984792)) (node (node (lf 711654513434574986) (lf 137997836664840) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144299327662) (lf 936830091722801172) (lf 864796144299327662) (lf 864796144299327662)) (lf 17181917420) (lf 837764095804915756))) (node (node (node (lf 2483200005) (lf 837769591081353270) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 138001058709546) (lf 11208532105) (lf 11208532105)) (node (lf 43985633099788) (lf 882802289893998640) (lf 43985633099788) (lf 43985633099788)) (lf 3162443)) (node (node (lf 1187979) (lf 918836585679126586) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 6272568599774962565128) (lf 7449468967) (lf 7449468967)) (lf 14295908548) (lf 112157702848523)) (node (node (lf 117110136316053) (lf 1008918473160212556) (lf 117110136316053) (lf 117110136316053)) (node (lf 855785096552530086) (lf 8781343810401557757964) (lf 855785096552530086) (lf 855785096552530086)) (lf 60480320978986) (lf 83569997840408)) (node (node (lf 6375596059) (lf 1130514566540247052) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 82469278236694) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 3252619) (lf 954857685043019820))) (node (node (node (lf 319495) (lf 864791191529979958) (lf 319495) (lf 319495)) (node (lf 1450121) (lf 1130534360165761072) (lf 1450121) (lf 1450121)) (node (lf 5436465223) (lf 111063023042630) (lf 5436465223) (lf 5436465223)) (lf 3252619)) (node (node (lf 1140957193) (lf 102262098444346) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 7453232278088559411208) (lf 35737416605713) (lf 35737416605713)) (lf 1549287205720621080) (lf 7114375179)) (node (node (lf 10256632915856606773254) (lf 116555078467668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416622745) (lf 101164465717260) (lf 12416622745) (lf 12416622745)) (lf 1958062) (lf 83570400739352)) (node (node (lf 15100797081) (lf 1130488178931875862) (lf 15100797081) (lf 15100797081)) (node (lf 55530505183301) (lf 747687702794911780) (lf 55530505183301) (lf 55530505183301)) (lf 3326221) (lf 94565517049900))) (node (node (node (lf 352267) (lf 954863183674900534) (lf 352267) (lf 352267)) (node (lf 837765199746654346) (lf 1130525565414785092) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712209) (lf 1071961172301365310) (lf 1712209) (lf 1712209)) (lf 98965106786356)) (node (node (lf 1543675923) (lf 1008911876090445888) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 909828288926007304) (lf 1466419) (lf 1466419)) (lf 123160269275294) (lf 6863008534118911098904)) (node (node (lf 10268876937) (lf 123152819372128) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 7453160227091591118868) (lf 102816351084699) (lf 102816351084699)) (lf 2056419) (lf 810742495758942252)) (node (node (lf 2617548835) (lf 1130496975293464602) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 828759099599880230) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3195163) (lf 8265006135112823734324))))) (node (node (node (node (node (lf 548869) (lf 918833285130944564) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 137999044624410) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 909828290939273254) (lf 48933703852103) (lf 48933703852103)) (lf 3195173)) (node (node (lf 1663115) (lf 100062672404534) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 138003608223814) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 999906875724578884) (lf 53331750363153) (lf 53331750363153)) (lf 100064618414134)) (node (node (lf 5570256915) (lf 1008911876358930496) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 7231979435594699227144) (lf 3959873587) (lf 3959873587)) (lf 6510329936) (lf 8264961083723387158552)) (node (node (lf 32437673631771) (lf 1130480481410842632) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 765693305211404308) (lf 1564735) (lf 1564735)) (lf 1728691) (lf 819749695013699628))) (node (node (node (lf 1335443) (lf 98963160776756) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 1130500274633703462) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113263389532354) (lf 7453340383171314171946) (lf 113263389532354) (lf 113263389532354)) (lf 3309887)) (node (node (lf 139275) (lf 864793389882146874) (lf 139275) (lf 139275)) (node (lf 1062944631225090188) (lf 8781280757807751200776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14295916739) (lf 1008911876090232843)) (node (node (lf 46732801187861) (lf 7516930120) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557064724) (lf 1071931485487562760) (lf 3557064724) (lf 3557064724)) (lf 55531914428452) (lf 864774697379168280)) (node (node (lf 15944730714125) (lf 1130534357481406472) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1071938082557329428) (lf 1581121) (lf 1581121)) (lf 7919747134) (lf 864785693569187884))) (node (node (node (lf 11074084997) (lf 837769592960401462) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 1130517867088445482) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323589) (lf 1071953475720118320) (lf 130306155323589) (lf 130306155323589)) (lf 3244369)) (node (node (lf 1302667) (lf 102261293006906) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 7453160220494521352200) (lf 16040468655) (lf 16040468655)) (lf 1818834) (lf 123151745499147)) (node (node (lf 6641530511650192507012) (lf 112157300392012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 7453232280287582666764) (lf 106115288719541) (lf 106115288719541)) (lf 1957999) (lf 918817894384107544)) (node (node (lf 1302679) (lf 1130488178797658132) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 738675005982015514) (lf 5033746499) (lf 5033746499)) (lf 3350935) (lf 954857686519414828))) (node (node (node (lf 1122313) (lf 100062672257078) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 16845832280) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 936859785516154954) (lf 7449731147) (lf 7449731147)) (lf 83572212432920)) (node (node (lf 5436219409) (lf 105560230395968) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678124) (lf 7453250292487068925960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 51683154083866) (lf 774702705502683160)) (node (node (lf 6715326495144419672198) (lf 116555749605460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 936825693676290060) (lf 12953526425) (lf 12953526425)) (lf 7584202832) (lf 7822239228152575868956)) (node (node (lf 15101075613) (lf 138001058545686) (lf 15101075613) (lf 15101075613)) (node (lf 97926681079912863791333380) (lf 101166076330020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3293455) (lf 819754094268170292)))) (node (node (node (node (lf 548899) (lf 98963160629300) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1130534358689366042) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1071957877524906022) (lf 44535120437257) (lf 44535120437257)) (lf 3260711)) (node (node (lf 81000834017446539126980612) (lf 1008906379203444790) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26391299309580) (lf 1130525565817438282) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553901350691461298454544) (lf 999913472794427462) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 100063074762763)) (node (node (lf 10403111059) (lf 105560230625344) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 882780298453483528) (lf 12550840499) (lf 12550840499)) (lf 17248821471) (lf 819738702581776408)) (node (node (lf 85231410240267290920763402) (lf 1130493675550572552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592303) (lf 7453277320681902964756) (lf 4362592303) (lf 4362592303)) (lf 7986798647) (lf 819749697295401004))) (node (node (node (lf 872488965) (lf 1008905279691817012) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 137999849930790) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112163810721930) (lf 1071950177185234986) (lf 112163810721930) (lf 112163810721930)) (lf 3342661)) (node (node (lf 253963) (lf 1008908577555415098) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 828743704423596040) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 116557292929096)) (node (node (lf 117108257235091) (lf 6845923400) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 675616914617319436) (lf 1499191) (lf 1499191)) (lf 65428391780391) (lf 864774698452910104)) (node (node (lf 10537361549) (lf 1130494775330652172) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 792716002487304214) (lf 106115691389105) (lf 106115691389105)) (lf 2105537) (lf 1008900880974020652))) (node (node (node (lf 13221601413) (lf 7527136373262611120182) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 138001058758704) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027697860) (lf 104465953390654) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3277145)) (node (node (lf 1433735) (lf 1008908577824047162) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 828747002958528520) (lf 12819226791) (lf 12819226791)) (lf 1818774) (lf 9329049690)) (node (node (lf 7822230220957683957892) (lf 116555078385748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 8191120057635816423436) (lf 12953526455) (lf 12953526455)) (lf 62129856897071) (lf 83569997987864)) (node (node (lf 12819095707) (lf 138001058529300) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8191120065332397817882) (lf 15235326147) (lf 15235326147)) (lf 3260681) (lf 94565516918828))) (node (node (node (lf 9740205143286557491204) (lf 918834386387435574) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 1130514569895690302) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 122058139484248) (lf 14027448523) (lf 14027448523)) (lf 810742494416699403)) (node (node (lf 14026940557) (lf 918839883811356736) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 792708305905909768) (lf 11879702701) (lf 11879702701)) (lf 6510338139) (lf 6715425574329711493144)) (node (node (lf 48929945346057) (lf 7114358874) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 7674755338759085572108) (lf 34638576050203) (lf 34638576050203)) (lf 974947) (lf 954848888547246108)) (node (node (lf 864778000343957648) (lf 1130514567211335702) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 954875284410613892) (lf 882795692824231972) (lf 954875284410613892) (lf 954875284410613892)) (lf 3227925) (lf 7084387492795500675124)))) (node (node (node (node (lf 1335429) (lf 918833287546896436) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 138001058660388) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 936839987327451174) (lf 50032947060803) (lf 50032947060803)) (lf 3195179)) (node (node (lf 112711552868493) (lf 100062672502838) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 138003608223832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 1071971067906162768) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1008908580441292858)) (node (node (lf 7748434236364146507923) (lf 1008918473160097864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 936823494653034504) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 7822257240352062128152)) (node (node (lf 102815008792731) (lf 138001058430984) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 936849887495585812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2105595) (lf 837764094731173932))) (node (node (node (lf 1409392645) (lf 98963160875060) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 1130525563401519142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 855780690921766960) (lf 44535388921869) (lf 44535388921869)) (lf 3260743)) (node (node (lf 647199) (lf 102262098165818) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 666607517547266056) (lf 4228243499) (lf 4228243499)) (lf 46734747664404) (lf 9060614216)) (node (node (lf 99516339658901) (lf 7517028424) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091735) (lf 7010456379322219577356) (lf 105015777091735) (lf 105015777091735)) (lf 61030076604459) (lf 1008889885857742872)) (node (node (lf 1302559) (lf 1130507969470382092) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 101165136805910) (lf 12953526449) (lf 12953526449)) (lf 3195139) (lf 94565516771372))) (node (node (node (lf 1105927) (lf 864791190724673590) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 1130517867491098672) (lf 1351817) (lf 1351817)) (node (lf 1062963875027648652) (lf 936856486981271620) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3342687)) (node (node (lf 1695919) (lf 102262098395194) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 6494001586253917896712) (lf 1450033) (lf 1450033)) (lf 48933972287513) (lf 7114358795)) (node (node (lf 10256524826167014998022) (lf 1008922871609426004) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416639129) (lf 855785093665898508) (lf 12416639129) (lf 12416639129)) (lf 7449927759) (lf 83569729634328)) (node (node (lf 14966841503) (lf 1130517865612050452) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 909828290133966874) (lf 1613893) (lf 1613893)) (lf 3195149) (lf 94565517000748))) (node (node (node (lf 1138699) (lf 8265096208204882935862) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 138001863196740) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 8781532989073698357310) (lf 16040714443) (lf 16040714443)) (lf 94565113888779)) (node (node (lf 1712273) (lf 954868680964603968) (lf 1712273) (lf 1712273)) (node (lf 106114751766673) (lf 855785093397463048) (lf 106114751766673) (lf 106114751766673)) (lf 12913153249393756454942) (lf 8264952076524132401176)) (node (node (lf 101715094462613) (lf 7517061210) (lf 101715094462613) (lf 101715094462613)) (node (lf 32438948806682) (lf 6272568606372032331796) (lf 32438948806682) (lf 32438948806682)) (lf 811059) (lf 85769423896604)) (node (node (lf 1008911880251703440) (lf 1130534358420930582) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 116561924366468) (lf 765703200816054310) (lf 116561924366468) (lf 116561924366468)) (lf 3277079) (lf 864790089333997620)))) (node (node (node (node (lf 1597575) (lf 954862084163272756) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1130514568150859812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 792726997603581994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3178801)) (node (node (lf 6346382602072256233604) (lf 7822284280641524072506) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 5534653800828964536328) (lf 130303739076749) (lf 130303739076749)) (lf 6107603027) (lf 102263910383674)) (node (node (lf 29139004497941) (lf 116554273030216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7674755336560062316552) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 837753100420202520)) (node (node (lf 837756402579759242) (lf 1130514566271811592) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 864796144299327646) (lf 81369766608916) (lf 864796144299327646) (lf 864796144299327646)) (lf 7986864191) (lf 864785691287486508))) (node (node (node (lf 4630683653) (lf 7527109351664846848054) (lf 4630683653) (lf 4630683653)) (node (lf 1368229) (lf 1130507971483648042) (lf 1368229) (lf 1368229)) (node (lf 114912724082885) (lf 936845484885590064) (lf 114912724082885) (lf 114912724082885)) (lf 3195211)) (node (node (lf 1187975) (lf 8265096210403906191418) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 6493929528659879837704) (lf 7449600047) (lf 7449600047)) (lf 14295908500) (lf 1008922871206674439)) (node (node (lf 99516339626117) (lf 112156897656908) (lf 99516339626117) (lf 99516339626117)) (node (lf 855785096552530070) (lf 7453223273088327909388) (lf 855785096552530070) (lf 855785096552530070)) (lf 60480320782378) (lf 83570400493592)) (node (node (lf 4228112407) (lf 1130517865075179532) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 909809594007109654) (lf 1597507) (lf 1597507)) (lf 3260675) (lf 8265096202707324796972))) (node (node (node (lf 581639) (lf 918834384642572342) (lf 581639) (lf 581639)) (node (lf 1515657) (lf 138001461477438) (lf 1515657) (lf 1515657)) (node (lf 6376005711) (lf 114361557975110) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 3288473613) (lf 918839882200711232) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 747672310840082440) (lf 62126769446957) (lf 62126769446957)) (lf 1549291054346862616) (lf 7517061131)) (node (node (lf 100615985504407) (lf 116555346903124) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515701) (lf 1071957875780075532) (lf 1515701) (lf 1515701)) (lf 16040706222) (lf 83570400772120)) (node (node (lf 15101075615) (lf 1130493676490096662) (lf 15101075615) (lf 15101075615)) (node (lf 55531042054213) (lf 765702101304426532) (lf 55531042054213) (lf 55531042054213)) (lf 3162383) (lf 6863008549512073887796))) (node (node (node (lf 614411) (lf 954863184077553718) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 1130534361507938372) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 936853182003937342) (lf 53331750395977) (lf 53331750395977)) (lf 98963160465419)) (node (node (lf 1812111379) (lf 105559827890240) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 936849886690279432) (lf 3691421747) (lf 3691421747)) (lf 1843297) (lf 7084369463003828371480)) (node (node (lf 12416393365) (lf 7114375268) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 8781325800401094754324) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056403) (lf 7822230229749414133804)) (node (node (lf 2885984291) (lf 1130500273828397082) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 792724798580326438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3244315) (lf 864790091213045812))))))
set_option maxRecDepth 524288 in
private def p24266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc1d083a5069e0cec52783a7036e02ac15c807d00ca26d4143867505ca187c31085b50b7218542eb8d73194603dc6b280d91a7206b423781a50116001401b826f0a6e27526b9c1b71af615944f881b9047e282c5108d39034a35ca6bdc7db0aa61f726bcc0af1aee045c6a282cf00ca16540e48d3307420e9419d8a4f136a0e9c1438d5908b21184236867501b203dc0f684fd152519d633c85530ce9356603e828701be35626bbc1171a8a345c6a84d7580d2000c0aa42eb81ce11841754d7381be00e404582e51ae3175c33086209ad335a405d4d6f8cba17d26b6c5f51ad719742f14d698bca359e6638154822f08fc08b42eb817615942f382eb0c4b17143124d659ac628340e089dc9ac706e40de89f49ac3001c1fd4d598566343402d805f13d9353e03d807d13f9330607380e31341045e16780811a96019405785990b2a16042bf82a31a9e07241d083a5074e0cd419d80eb01b2355468181171ab228f44f38a4f14020ae40dc807b08b202042bf857d00b6343407380e314ca265c021846f0146330422483d49ab7356c6ae82851abf27fc0dc89e49abb27f40dc89e29ab7277c0dc89f89ab3293c6ac8a169a0702040d98d029ab30a1451e4d578cbe17c26a9c0690176341e68385c89aa3092451e4d4f859e165411981c90749286e50d898f080a28726a5c595041a0a02693c595075e0cd41ce42f7865e0e9c66840af815e34ec52e40af85ee02bc2cc82d705460b2c6998a6a9a430abc02e8595017634342f183a70b7a0e74306832f04550bde0e482f699fb348430442f785ee05a46a58d55141e354c1978d4f134e0164057829b14ba0a5c52682ad1a4e16d42f886090ec228e419d89f719fa06e40aa4d2785ee05a46a98d4b015e0a6c52e8d4f134e038c02c8297149a0ab414185950b02172430f80691aa20b9401883a713b60e840bf82cf06810bde6a9832f1a9602bc14d8a5d1a9e269c0718059052e293415682f70b2a349c1d081ef059e06cc51c89db0ec200c430485b50b9201a4535816b066e27da6aac1af1a71354e2ca8d270739354602c816902e601a401889da9a9f094c5354cd185ca33441154d4d8cbe18226a5c0af1a9334ec6a24d478cc217f26a2c5990b2a0a9415480850596350a17bc0af0b32165405e80c101860e8417b80eb054a0aa46a1c2070501350632f86309a7f18d41fc4d3d8bfa19842f04d3b8392165416283b3074102be0578a6a9a73165469bc083033d33fe2c0806300ca0d0467f40af815e34ca69ac5b50b9201a2699c595039234c61d883a09a5f02ec2f185bd0bea055a059c1cf19f102be2ca80af016534ae0848166815f030c0648d17149a02bc1628a5d050a288c14389c5009a027c1678a39065e0cdc4fb81af036634aa696c5f70cb6183a695ca0f020606e402e89db04a6269c0b5803101c634a60aa80690be2348632f85c899eb19842f640af8b2a349c1ce8cf50392349c0578d171a422932693c3b114d5348669089f69a2f16540428d169a4b110c2164d219a4233f607d810319f9348e6518a94997f021c65f4d2180b616541ce83a1065e0aac167815d1472347e2fc8201045634762e286109a37146429d4d198c2202ec2e285e69a1f16546874d17859609f268acca3153502be0578a0f037227dc5358d138b2a0cdc059c3b1073902be0db80af01561654041819f035a06940d789db138a00dc04585d70b7218840db80b50156165405983a1074e0ecc1728a5c9a23020c6874761840208aa059c1b7016a02cc2ca80c901ae0b3c16282cb1a2228e452e8a4d1536080427e8761073a0cbc115860f0b8217dc6898a0f034603ec087810b13ee276c0ac816d1531344e0dc8cf513ed1d860db80b5015e02ac1d38d1305ca283c30f85b50c2a079c136818d030e1d82689c59503ce067a688c595038206f44fb8a0f1a1f043c0d14d0d85ca342e05d8d098c3e341e32f85de9a0b039c172861f0b6a177c05d845d1511340e025809e9a0311a45444cff8b2a033406783a499fb33e45074cfb8b16169a67cc59519ef020c0d14cf5866e29aa1cfc57f09990e761cf80d3073933ce0b0834099e3025422b4cef85ae0ea2676c5af06a2164a675c58b0b5133a6104802c99c712946714ce7893e139a672c58d0b510d8609b836099c7050c25f4361861e0d841954ce1894a04e425f4cdf8b5e0d942c94cdd859609e2020c4e50a4614942b883c5008214d40fe849a89470b2413d449b893e128c1f280110c56197c2d944918922031424d4cdb802a00a41f74cd987020e140428207059609ea66bc359065133560b98109028d334e1748cd18c12333e32f861e870b16541c24ccd818a03540f84ccb80c203c40be80748003001c001800108ba101c1fc8157199318dc663c65b0bed331618783289987072c27e4cc18196034401642098412082c2c44cbf88ea10c265ec0f1038e05e40f74cbb88f20362246c45b091932e607881c702f207c265bc109029107e605f80cd03e907ce0fc80c103e532d623884989967034c0fa4cb1891232be3188cad8cbe1912655c5110b39142e285859c995311c424c80c109f9329e4cf84e1134932960f781f10b621672214c087079610a2651c1cb0a1a328623884fc885310fc2378428993f150c2ce44a9894e12a40164c9d85be15b264dc30707120dc264cc2df0519) (q (ReplayFast.packedGroup 6 0x159406f8a831a4a26ea6cec553015d366605785310b820acc1428287143a26ec12b8d251506330423085650aa63606100805d0b2a25dc46e8d81031a16d405d861f0bc60bb42de83a70c1a0e746c7c32f0ec135ae0e98d0f0126045c0578d6b1af327ec2988a069ad702bc6698093022e0e1c6bc85371ad628bc296c52d0b51361e2ef861504de09c40ff818d142202ec12b80e3132135e60578093070e14bc6bc85a89b03177c30a80bb031a09ca6bcc093015e334c29b8d6b89c215344bb4cd3812602bc08b8a25148314c4521494b865e0e741d3854d05d91f6e026809e8f3701f402e82011a261dee137860b0ef3198430b45519ad618320f6c05d1a25024e0e98d0f015e170408b8a4103da024c3bc82e1850a0a0c03e8d7f056615946d682e104d625cc3bd855101de34943cd80bb031a13d46518a0c8f37020403e8d7f0bc2178c2dc85bd0c7e18346898a2f146228441e38421009a36023bdc07d1afe28cc5418a0b1a2611ac6d0860c8ef316546c38984812707b4520807d022e35fc0e98d0f015e1704159809313f6080468986090c1616d42dc861f0c2e09bc29b8a091a4a282c07385651b15024e2cc8a4104c61e6c151821503da01f408b8d7f015e170415987db0ef2252c049856514660804689860b0b72185c2a5826e812702040e98d0f056616543bd898512ea236c0498dab013a1554660842d01ae35e24a5c07d0b2a2a2c6d18a3101ce15941008d2112ea063446d47db8b322904131879b054608540f6807d022e35fc0e98d0f015e170415980ef1a4a1de451882011a26182c2dc861704de152c3bd8dab0fb51de62ca8537126a23644b9897f031614a43bc83dd013a252a3edca31133e344c0718cd28f371f6c05741ed8b8202bc3cd81ed08c211b42358d8d950635166518a868f3715fc07380df1b3226fa0f6cd45148201f408b8d7f03a6343c05785c1056616546c780c3018a0e843cd81ed050e13f46c64d8f9a8a290408b81d31a1e17040578d7d1b1e1f6c14389bb135626fc2b284090ef636ac4c34d999946131a6c6c07d135e26ac4e18d9d1a251e6e15985950f961e6c3ec854b1af1290608b8d7f015e17041598d8d1b322894521899308d6038c52089b11b4e36926cfc5df0cbe1752520cdaf1b1a045c6cc8993148602046cf8409080a291c52080ef0892013c0514daf9b1a045c6cc8993148635146cf8da7881629226ccc595010a0b2c13e8d991a89363603185951b4e0214165827d0502351400b80e91b19369e08b8d7f03a6343c05785c1056616646a78a2513fa290c2358da701e636ac6d782570546284c0fe822d0c1216d430f8db11362037c14582e89b630204021809e9b5f0acc2cc82570546284c0fe822d0c1a16f42f18dad1b5e152c3bc4daf830e062c05d82e10f9536b62ca854b11b11dee2ca897511b6062c3bd4dab80c636346d4c043008a06d26d3c0af148617045238565126e101c5244da5805e3584036822d0b92003c2da863107f51f6e3ec854b0fb534962378d249b47119c2358a809b4316f40c68d9a8b8f18ec05d85c70bd1358630486110b6a17142e486391ac1367e08b8d99010235fc0e98d0f015e17041598a251486264c23580e31b2e03bc6cf80d71a4a29141e383fb0c6218e42da85c50b92184403680050459367e0e98d0f13fa353c0318595074a03641978471045e292c6cec60d037a16f46cdc5e30175366604081d30b2a0b2c13e83a5052e0cdc1304d9799820acc2ca8d4f13fa290c523899308d615944ba88db031a365605d85df0bc616d42de85c90c6a35866b0806c9b27197431a4d91859628f26bcc1d31a1e16541d083a5074e0cbc176861f0b6a177c30480bb045e35e26c7cd7f1aed362e2ca898511b609ac1744d7f80ba017c5174d7780fa0acc2ca8d7708c215944c2897511b609ac174861f0b6a177c30480bb1a2635e60c689fa9aef28cc5418d1308d618442e2863907f9357e0fd82809a27080411645c1822e02bc6bb8d5f01b617040318d13008636326b9c5311ae5344e51381d31b1e28ec1008d0f13fe036c05382bd00ba26540728a571a26328c1308a5b009a35e42dc860b1b2135e60408d7f0c2e18fc6bc8d2514aa14dc270826f08460a0c6c0c433014534960408d248b83357c06d80ab1aee02bc08b8a27057a01744f281c91b1e28ec1008d8b132a35546c089ff0456040c30785c10bee05540b4816b149e27341d881b303dd362e12f8a4e9b0f09ac46d4d73878e0ffa6afc1c91aee020408b8a27015e362c6c78a3b1ae6357c6c34d7384020af402e8d731b2308b42988a529ae7343c4ff8d7f057a017430686110b7a17142f18639017606f452d8ca31ae6295a6c7c0810b2a1604165827d052e0e841d28281069e005c00e80eb068209846c6c17900e9362e2ca807b00fa27fc51d8cf90596362601382809b0f35fc15e805d0176178c2de860d1b02361602e859504561d840fd8a3b05960a026c0c595065e36026afcd551abd360e0f384fc9aef35dc2ca8d81873a0ec45274d77822e02bc6bb8d7d14ad35fe2358a529afb328c6bdc57f098d35e6236846f14aa294c29b83c709c210926bbca271a8a345c51d8201057a01741978d770455343e0418d0e9aef18442e286391ae7118402e8a5914a6101c33ac53107f9045e0578595059e045c6a28d771af2) (ReplayFast.packedGroup 6 0x93e124834483430dcc1ba830b060e0c0413282630342093c6db898d1402096412989ff050a27e2127c2831406266412789b701d206bc6d8424f85120a1c50c824f14a106862ca8dbb1406020c2f689e9038a068c6aa810b136e274406e816b034117b60e68d0e8343370402c828300d217242e5865f0cc218242f68761145606844db8289050e286411c8a508343020c2ca8dbf13a204a40d2819f0342030400a809e9b7f020c2ca8dbe9b83020c2ca802f006226dc4e88dbf821606c40d04dbb84c616546da8db71b7636f60e483a09b7728046dcc34f06b21faa6dbcdb5039e36745468d3b149d36d616982c5012536760e78d0f0b02165416b809305a62a341d283411aaa08fc2e04d91860e0e4c1b94d0381d6340a6c5c2d31b0f11cc2af4d818bda19842e54d6b93fa14dc5044ca7994e263227ac45908ee11cc23c84f51a1a039c5498a8b09c2282a27ac18d09ea28326b3c47301b1357616b80931ab70b4c2ae4d5988d228ba698c0e91b61348608580b2951b165469841d380c6074c19b816694830c0419045579ace01742f2860f0176155c1184a1b8cbe18522e0c5c11b7226c2509c0850596165413e8281050607ec69049f3874e0bb24f5c42d1b5e10cc017808c937301743b08a41045d266e2a88760930b1974306494b93c6272c4c9865982d605522e2c0e301be261a2e0c28b050e284a2dec65d0b9916e602e8db68b6b14dc51842e180b636ea049c117015e16542e082b3012636041708a3113c23674043805b145e11ac2da85b9144a01f42de839d065e34cc06b8431005202cc4fd81b9020636ea2dec2e1022e360451880af0b82024c1d885b5945e11ac4f0805b1b3a0acc2ca858106820e740e482e7074e035c1658db5144a356403e89af017634942ef8a330b6a159430f82ec85c3024c05785c10566045c2ca858100ba0b841a0839d05ce032406b82cb0cb210c401483bf079602cc2de89ed13d6278c23585311a2618442e2863907f6100c4f945bd9a9e0e9c02e82b3147a2984500820108d614c40dc822d1ab218344da85bd1a4a178c532891381ce02ea32cc2e11b02298a170c25505c116e6043859505960a04015843101aa34c2170c25f1b0202bc2e082b305c2287c50e898f0cb211ac29885b91442159420489368b73263c50e805d1a4a10a44d68a1b1b490b8605785c11b020174159811703fa0b844cf8cd31b462a04071822d1ac215662058a8c85c302bc2e080931b02156417085530b8219640fe805d015e0acc11686090b6a17242dc899d006601a40b78a848cb3038c06f8cc11a4a261a2dcc0af08d618242da861f0baa021c2e08659122634942378429130e10b44cd8079051600ec2dc4913815e170415989a10aca0ba46c582831a2e264a32cc6090b6a175404380331ac21024202865914f234cc1e580d7086119660438d2508de10a44dc842d00f20a2c2dcc433011d156602e82b313de277c4c589ed03fa038c2358531045a3584204840513e210a44f542e19b02024c05785c10566045c2ca858105c20e741a085590b72278412a89ed13be14c4142879a8b73045c2e080931b020b842ac826300fa16042ca839d06820cbc057859900b6196404385b904aa34cc1518a1101ae0a1421887d90052361c05989fa8b73045c05785c11b021654170839d065e160404983410ab2016c131807d056608043b0860b0b72185c1378285050e097c12a81c9135a28744c78d5508d6038c6ad894a8cb301f41598a3104021d8430585b90c2e09bc1428255143d15666c8898500b616541ce832f015e0acc0438d6b01ae0b2c2188a25148600a423585310166244c36e822f1aba18342de85e30cb202ec17185589ad716542bf8d6b074136462ca89ef13c6021c1658281074200ac06a843085c30b8404981170b020ec41a08d910b2a15fc1d28d6b83ae13424c2cd6b14890b866c083b114c6045c04983b105ce035c06483a7015e17042188029016628a41598dbd13da14c44c2879b05c20a1c4d44dbd85662984500846b0a6206e46ac89850f360b844da4daf810e10b44dd8443150536066c083b11b0216546d7494b80ba0acc2ca80bb0bbe178c2da85bd0c3e1834689894b0ec136ee05d85e30b7a17d40ae4d8384aa0a8a6c0c09313ce045c04982e701ae07242ca858106820e746c081b9038228046c18a689b03045c04982e7059616542c08341073a0e9c0e480af08ce17042bf8a3d1ab226d46aa8a011b0236ce65184ca9b0302bc08b809305ce0b2c51e85371b66119c03f85c10566299407385651b0136e614289ac999701146654db3822e36cc5144db7806201a26dac1b9038227ec51b8d839b0634e26d9c595076236be1aa839c9ad70b2c173c5950b02072469983410749024e08b80af0b2a074c04982e705960e9419b8a610a6228a2669ca310a622a02173c09303a6343c05781171a9e334c6b58d7905ce28c42a98d869ae335c40474da18cc2175a685cd0b05d1361e08b85c11b3a02bc2a68d869b3b039c06f8a331a4a26ba6c3c0af022e28bc2358d7f0b820acc6ce82e90c3e16d46c389769b3b0a14508825514510b9e057811703a6343c0498d6b1af2334c6a782e69b330a1450f825514c50b9e0578531040201742e082b30b2a2a046cc8d9d04de185430b85b50b72187c3058761065e0e741d382e705ca))) (q (ReplayFast.packedGroup 6 0x63a4e3ca3b06de2942454c08505910a4e2ca8085052609fa3fac05901ba1fd242dc16b139d1fd6045806b0fb716f42ec477b8b2a1aae0e782c507411a7e03e826c8d3b0e2c1d4468b85820a02164c5950591186e32d861a8d1318a42ee46798c3a19542ed4643810203b414d87da8c4334ec4ff42c9841a0b2414045cd880a28122e1c6550b8513d605d8d0700d50be62f380ba85e3280c2f689e8849f279c0d0c5ed1401067e18083228237068412785cd033e046a175c47909a10b6612f8998833f19e416c85ed13d2016c5288595038a068c0cf8d55004e00a408581a5136e274403c80df006e022c2eb85d50cc2197c2f086210c2a0bac14080d705560b3421882e914ea29bc2b2846714e202ec65181c114e50bae4db807914a228fc156826f040207fc5158a190476297a16cc5ed0b2e166416c82eb05f21a241de81c51aaa095415442eb8cf216042cc8345067e08d46a5823b069e0a8c27a42d98cf216042cc83a709ea048c1a2833f046a352c3214123874e165416c411b8b9a1654501812302360e9c16cc2f105b1046e0d085cd1406048c17c824f13fe0ac42cb85990d120ef408d89fd1a9e1a7415189fb04a608044c6826f01c6185466782e48237093c2e68a030246046c4ff81a105920b344fd8a0f00ba1a7c1588393072a168c3458a0d05d61aa66518a0a8d13165434441238236093c4ff85cd14060ac40d08581065e08d44fd833d00ba0d3c09182cd141e27fc158869f07160e542d18a0d1946282c35482ea8d3f283c4ff85950b4628346518a0b0d33159446e44f58b2a1e741c587a6824701744fe8d4f04021dec3b0411b8b9a280c12781a10b2e1a644fd811b02460ef41a784f48d33280c33c85970b2a352c34e86990f3a0e2c3d3834f07791a662cc86988d3b280c2cc82f90d330a8c11d8a008d130bc445442f98b2a0be43ce41238342093c33c85cd0b2e08a408d83a7077a0d3c1b181228cf316640428081054a19e227ac1c70396077c4ee8a0d0662221c277888e8247017412789ff0b9a280c15881a102461a64344868b110e2a34304865f0c3e0b9406d80e701b2282c27a8ca30d37283c2d18a0c8d33048c2e683931405048e12785cd140606842cc85950f3a1a6c425833113ba059c01382811b05046e4fd805d049e27fc2e68a03056206842cc859510b61a64465879d0d3e1a74454838d10962a3450086110c1a0d241a986550cba1fd439085c30c3209c44fe8281005607ec10382a901d607bc0d9809d138e10bc45e81230236282420b80108d33216c2e6869913f6093c4ff8a0303421604178833d06a61aac06d80e303de36ac4c646ab85e20cbc158838b0d552a3602e859515191aae02e85950d560b94311865d0c1a2a363b0822b1abe27f242dc5cd038e1a664fd8a030b0216544ee834506620bc442545cd849e17346ae89fe8c8708ec15145cd9b6a073c5468d5d149d09961d78a00849f068469d824f0b02099450185cd05e60bc412d8d0e8b9b0994501824f0b020e2c1c987a70f1e0d3c68742f987261e3a178c3930716216a132c25b0bda093c2c0833f04ca0bcc178878e84cb160419f824f04ca216c178c39314bd0996127838b14bd093e2c085950f3a0bcc4548d3b06da17b412d833f1b7506860d08d3b049d068612781a104ca0db216cc38d109509962c085950bda096c19f884b04ca36e445442658b2a1a6c34f88cb0b320bc417c81c511ba067c6aa80d903ce234c2778a6908e211d42298a65090622f2127c1a10b0216546ce86430bda370c16c8a5104ca093c45442658506094451d85ed13ca29446e18595069e212c0e28265066208ec51342d99b86165416c836511510b666e185ed0b02165416c824f871a093c42542d985ba0b6414182510bda165434e869913d228fc66b8285050e28ac50c89b70402094c6df82731332274430c8dc102d619742e680689b8717b42c085970b2a0ef419f88a91b77212c6dcc38d14bd190e50089ff0342367450185950d3e0a0c6dc80c301a6035c32189f9050a0a2c4fe89ab04fe0b3400b8a0f013e168c50684fd11ba0b7c0f388a88c8706846ce89ff1b72165434f82830476190c06b82d58ab60b526dcc59503421a7c141827d13fa0a1412a89f89b3b36d46ce8d33140136766da82831a2e073c6ce8a8d149d335e11d824114320a145284251810616541284643840e09fa184c1cf0749094613f827d004e034c67c41a18b0206841c3825106ee0c2418383010c8617b41c58cd71b7608ec6dc834510b536ee2f680830b02165419f87eb0656071408581a299af16046dd8db919ae0cfc3f54dbb8b02200c42d83490651190e141859513fa021413f827d002e00ac103820d0186035c15582c1059a10c44fc89fb13fe283c504828b00ba08ac03f84671356184405186550866179c3218421078628142248a0b01ce0e5405d4d0f848a0cf2128c2511a1e36de12a8a009a1f27e414289ff06db096c500425187260942132c263076e35542e089b305122852128c5ed06da0e1c2c0838b04ca0854128823b068a216c1908db884a317b42c08597067e216c12883bc84cb17b404185810b2a15fc132833f110e216c0e281a3033e042c0f3888f09de139c24f84bf10f909962c082650692335c42d42658bda09943f58321050a0a2412d89b3061707146aa42658b02) (q (ReplayFast.packedGroup 6 0x16405d85e30cba18d42f086610c2e17f46bd8dd909c628b254ccd7b153237cc5484a99819e0adc03d81bb00b202ec2f1865d0c6a178433086170bfa35ec6ec84e3145a0b1c53fce3b07f128b602c852b07f2102c2b18a988a5711c423c8a9489c7016429540cf837635ec03d8595019e021c23a842d086210cc01583cb09c628746fd828104fe0b041418a2d1512294c53b8461006a36bc6b88e3e945b11ac22e8a7f1be2377401a87db011d2876521845d1946291a271c475010e10c41e583bf003e00ac1c380590b2a138c1648dfb0502374416080bb0bbe178c32f865d0b9218d46ee8a2d143a28ba516c05907f20ffc20285311459138e23a808708620efc02c8a4309c618d432e85e301760aac7078d28819f35ec71680cf08c2119c6d3cca31515033e71682bf037601ec02c80bb0bc6197431a80cf115229145218d7391520f1c271452b88120fe2271c0591b4e0fe2067ce2d057e06ec6b984171c4e2a046bd81bb00f628bc27182bf00b202ec29580cf143b02142f1865d0c1a177c32f861f0b920afc6e580590b2a294c71f828304fe009c0fd82070456287419783311b7627b40b481669c7f0afc17485651c7b328c541452b810a165413e8281050607ec10385e30cba18342ef865f0c0a0afc02c8a1d00660874116822b05fe14aa713c2bf00f606ec02c80bb0bc619743068635135a28c4669822d001e0ffa4d6c07b00b202ec2f1865d0c6a0f1c4d68e2707f1284604285df0cbe172402c85950502081c508803300da389e2058a34935b0f1c02c80bb0bc6197431a8e26882f021403d8059017616541608293151a09f4140828303f626b420b8a809c4b03d406c44178bc219842db85df0cbe175403d8059143a26ec0198416935b01ec02c80bb0bc219842db85df0cbe17544d6803314fa28c44d783c71c4929f602c8a7c935b178433085b70bbe197c2ea807b00b2287c4d683c7005e3896712808a9ae70afc03d81bb00b202ec2f1865d0c6a29145128a4300b235ca716cd7b1c5a2a4471e845b1a4538f6526808505920e1c6e881bb00f6016405d85e30cba18d45448e39878e38e471dc40b153138e602c83f89c6f178c32e860d0bbe197c2e48a4d010a0b2451c83871ba2372c02c85951b720b040fe8dbb050208ac0b4801d004e0cbc198816713ed38b623c8e2d1c6b0b442b14e2d9be638c47168e339c662a04521845b1bee2a0a719c46308ba29146fb8a8a9c630ac415d8a269c5b11e40dd807b00b202ec2f1865d0c6a38b4717cdf5148538b623c80591bca0f1c1fc840b0ac60b345244de5948a37dc6f24df388f228626edc10306620b826caca9b1bb60ae4235807b00b2080453ec5311a3119d653e807b03760dbc33a4a7d81ba03946f9467595360ae453e8a8708d6021c02c80bb0bbe197c2ea867514b636547158a931a4a11bc71189c29c5716542b2855311b919d653e8a9b150e11ac15c80590176178c32e8635048a2a6c543846b00b219d451b4a7d950e10142048a7d08522a4a714c53111b12a361608a8c9bb728dc6ed81169c4f14c41ff44179c22022c20b8e2583120042711c2871c4538160438059081238142a4848b08660fe41df842e9c47378c7084e2194da0e841d78a609c3f372c2ca8e139456384c1d04e1d865e0e92700c0871c01386e1e58e1981da115a700c46f01f238042184e1784b629aa70ac3a506761342709c3af145129d60578a749bbb01645448ddd14fd3846017808e8a5f14c46ca452b8a5e14ac2bd4e0f88ee157a705c45b00b20f1c7054e0d80b2382e20483fa9c13038c06e89b29c0f19142454dfd8b2a0214140801d0b321654042827d050203641038dfc9c0b016420483fc9c0700341fc4e01803e03626ffc0eb01b137f607782a89bf716546fcc085059a0a0401584770861379602c8595148a2a2c04282c9059a03946f24df788e637d6166855e9bcb0a042048a31040e0aec50f80bb006637926f9c9c31a4a2a4a6f8c9c51a4a2a526f7c9f714ea040c6f6c36f0329349e6938a3c840714dc271820304e537ae32e85ba9bd334a451f82b914e9379e05d8de58bbe197c2e4806c9bc710cc216459f82d6055a101c59f0405378608d8d6b141d109629b84249a530adc6944ddf89da36aa6eec035080a01b26edcd2714d1376615b836f001a003c0ca841d04e5365602c8d948b9b171c1fe4205877e0f2c2e683f884070814101857a9b47368c54484631521375e2ef80ba9bab36741588a3e9b97071c6e54d099a120bb26e9c46914d937466e882bd057e28aa6e8ca39057629d26e7c5a3147d37362988d129b97072c6d54d199a3208b26e4c0d501a6157a6e3c537147d3716100836f050609b26c1c38d1b05370e2ca8853072622826ddc0591b7536fe2de862280e301640384dbb806601a26dcca4d0526288a6d5c57f09a1367e02c8d529b3b0adc1568a509a6b016469a4d75805e00c44d78dbf139134a615f8a4c9a03016468086550c2208ac00580051a51340602c85d10bf235d2236c46d1a0115462a8822e9b0716541c588429abf0e4c3484d359a6a177a6a5c46913d9350e528833113c934f62ca82c50611343e6b785fe9a0f165450a8a3b010a350a66bccd7141d0a4e103829299af0dbc5264ccf8c5218ea546c0810b2a0a5413e4a19858e157a4f4cd9f017527761b780bb1a7a) (ReplayFast.packedGroup 6 0x197c32285c903760314065840908ba010403d8dcb00b20fe41df8007001a10bc0358191086605a40d2848909fe07c2118c4770376035c065840908ba01ec02c8595031a02ec15b82bb1bca28941e38a8d04fa0fe44d782830c7610dc3448e10831b01642f085e30cc219742fe863507f206ec020807b001a0f1c0ca836f1bc901066bd8041031a038c07284271a7618520c6c231031a34ec049418d831a01045364231808208c40c68a6d082f0b4c2af418d831a105c0208d7b0ac6024c2134563831a08c40208d7b0ac60b4c213cca314e1063620b8d7b1b9608c427e84ff008201ec02c845d0812109c4548e3514ea045c51f8a510572159424786470c92197431486350bd20ff405d818d1c55109e204845d082e35ec6e5823109fa13fc020807b00b2156c53a88db11ba063405d8d99084d237653c88dc882f091420b4da786760e926bbc8a90b2a15fc51f83a50676133220bc0411af6105c67fcca31a7629c2296c46b00b214b41df83c7195e334c2ac83fc995f021c2184a3599fe0362296c46b00b20fe41ff840b0a6228d220bc0410462286453a84170a6234ec515441780b208c46bd8dcb09fa13fc0208a1914ea102420b842708d601ec29688dd88d636b41fe8caf091d109e23585df0bc6197c32e86450c6a12241fc83fd08660efc2138cd2882f10240208231143229d42358d7b1b9613f427f807b00b20f1c1fc86310c6a197c32e86450bc6123c20b852d831a02ec15582bd1c3d105e2a688b2846301046bd8479046229b40498dcb01ae16540208e21046301046bd847908e208c453880931b96035c2ca80411af611c41188a7107420ebc5324231808235ec23c8a7508ea1164276807b00b2165420b82b9046235dc08b8a6f14a214dc2b288dd031a02ec2f1865d0c6a14b47054d779af611e42388231008229d420b82b9081211d422c807b030a01642ca8d770a6e366405d818d1166153446e4d7780b229546698d769b33178c32e86351b2f102402c88d8846309141184d278176178c32e8635081223661e383f8846301046bd841708ea035c6e585950462236453783a1075e298a46ccd7b08f2010453a80d71b96165429b88d90a62384a118c0411af611e453a8417057211d422c80d700f6372c02c8595031a02ec2f1865d0c6a183470f82010a62382c1188e1d14dd105e6bd84790082105c69388a9022e28fa693cd7b08f211c420b8409008229d423a845901ae032c0c28595117a09f414189ad031a22cc53cc5311c56289a459c595116526b646d807b00b226b452a85651a15236e15982bd144d22f602c8067147628942988d96882f010420b88a91a4e28fa20bc0411af611e453a847508e2105c45d84e3117a2a3469d8a3e917b010469d89b689c71664044843708a6138a45dc59519a622ce6d688da89c7165445e85531175105e020845901ae01ec6e58595031a062c27180cf082e2a3451f83a1075e28f220bc0411af611e453a847508b226c420b89ae89c701046bd847914ea11d422c8a451462105e15e8416819f00bc1e38437011a176432e863509c501066bd804101ca033c71e418988e22a0a067cd7b008203740728a790102038c30a860906de036c6e585950312348c50c80cf1be234942168a33088a14c453d88b29a47019416180d8831335ec23a818894f3328c4df40cf9432328c5458a950a6e033a30acca314ad182665183e7937e2a345234203949a2a344e241898082039406e80e31af611c42958a8b14ae26fc5468a4706de14dc12280cf8b2a38a451940419af6033c15b836f040611d40c48a79008238f42308e35151101060438d7b08ea10c41e58a77077e10b4219841509da01ec5178d230a8e38f4100803500b2103c03685c90b96197c33086090c2a18b4116827307ce147c0204d239512118471e4a79831235ec1018475019e11ac22e8d231c6a16ce043847508620f2c1df8029003e328c15b807b1b9601645198a79040200d4202806d0b92197c2d9860900221d8407f8103065e275c4f8816702ee2992691cd231af506266bd8dcb040611d427e84ff010e10c41e583bf085a10cc06782b7037601ec02c80bb0bbe178c32f865d0baa191431a8d9914ee00d40c48a2f13d6294c6d38daf050e023a6d3c40f091127ae04384310796007c21685990586380470c80d88313080c0438d7b08ea10c41e58dcb09fa10b421983bf019e0adc03d81bb00b202ec2ef865f0c8a178c32e86351b3229dc01a85e10cc216dc2ea84ff040200440c489eb150a104c2444d9980b20fe453dc40b080a29ea101cd7b04060b545408d7b04060b5422d8e3c85ab118c22e8da68407033c15b81bb00f6016405d85e10cc2185c16a8d9904062a026ccc2d51b31376e161855e9b3335ec1e4855b151135c60dd807b1bb50f2623c8a8885ab033c15b807b0376016405d85e30cba18d42f086610c2e35ec27682d5040615641fc83c909c929fe02c800700d9080e1b782b700f6080a16acd7b05aa29fc5488a9988f238d253fc0cf056e01ec0dd80590176178c32e86350bc2198430b85fd1bb235c41688a7e85ab2a6406782b700f606ec02c80bb0bc2198430b836f05aa28c452a82011b3209b216ac0cf056e01ec0dd80590176178c32e86350bc2198430b85fd04c60e1c6bd8dd909c614ac16a8a2c9ae3033c15b807b0376)))) (q (q (ReplayFast.packedGroup 6 0x33c2d0863b14ee28aa31dc07b00b202ec2f086610bfa177c32f85c900820614669806d0a62000c53a8cd7032916866e888db015d15662cc80cf01ae032c2ca818508fa10242b185a104fa0a0410382a9050600ac03d80590176177c2f1865f0cba172432286350ab218ec4d68e39152118ee204842f0866111424585651bb9168645e8a4c8ab3289c6838a5d03fa29f229cc06d0b92197c31883f88463372c06b8595074a0cbc0658d85144d0416067807b00b228ec51f82b1031a02ea067cdcb04620b0c0678459020a14e42af846d1b1914e608284590586118c29c8e011432368a29cc9eb1515041622c845d08b627ac54040cf819e04140dd8d3b19fe1b2a082cd3b020a033c11882c300ca01046e581890abe36b45388a7501f2380431d80d8831306241758a6d0b462a1a175ca8908e62a0a082c231058601ec6e58595020a0e1c1d2832f05d628640578539020635dc15c82e085d704141188dcb058616541d2833b019e22a4020807b00b2061c0578ddf0b4211c423a8a4715160ae41754539820a08c46e582c30b2a0e9419d80cf1152010403d805913e2278c70082b913de0bae05d842514fe17820c3c57f05d504160678231058622a4020807b1b960164082855f1bd202ec2f085e30cc2197431f8635030e14e453c867513d622b42ac83c7084a28b229cc07b00b208c445482c3019e04142af8de9017601940208dcb0b2a14e41b786950b46036407c8a94820b033c11888a900f6016408285cd1bd202ec6b98a7108e229ca6b9c5e10cc218fc06785cd046222a4020807b1ae619d423884750a56109454545cd88f211cc5494187947e29c453a8e01084a29ba082c4ed1af5033e11882c300ca010403d8dcb0b2a04142e681bb1a7603d406c8081010e1a5453689b714de061c06745cd9a76041411885cd1c6a36b4536463b8c7629ba6d6c8a90082372c2ca8a8913d6290c1b788cb1b2b14dc54045cd820a08c4454804100f6372c02c84090b9a37a405d85e10cc218fc53c8a3f14ea10944f58a6e94f3178c32e86350bc219842fe8231008201ec6e5805913d60fe4456800d1bd919d6020807b1536292c33a8425151d17366ed8230820b34ec0824425878e10922d0cd95149504162d08a6d046222a408285a10082165454485a314860dbc4658537150e11d454045a1846216840dd85cc8b4308c445481051bd2010403d8059017616842f086610c7e36b45398a7508ea29bc1e38a789b5b08c445481051bd201ec02c80bb0bc219842fe85df0cbe17242d08409008235cc1b78d97832a000c0364d739152292c23a88ad8bc6197431a88a91ae629122d0c105046216842e6c24114bd168603d80590176102402085950a720dbc45645398b4638da082c2311152010403d80590b2a11e423b86cb0b9a29b45218a8715020dbc15b88cb017614e42d085e10cc217f408281948d9706ec0de8a728b9b01ec02c86cb017617346cb82b714bd365e11888a90b9a28f2365c5cd08ee10240c68a5e8b9b0904118cd3b046115462a880ba8847109c5394231884601041188a190b9a29b231dc0851b8e1b2a2e6ca75020e28aa118c231084629c4515804108e629b40838a74884708c421184590b9a286471e8dcb008206142ca846b1b462a547008429058229ec66b88ac8b9b17342368a9b08d623722e6c4591431108e6bd8231084606ec03d80591432374405d85e30cba18d42e6852d1c79173602c8a891c761732211c04108e214ac0c48a33020f14c44b9854b12e9041608381050af508c631d8423145608c40208dcb1b2e13f450c84ff14ea29b4204852f0a6218c44b9865f0a9619142474d97808201ec23c847514da29d45378531078e382c53c8a858c6629fe330863e8847108c31dc45908ba118450c8a88884708c42118a191ba2372c50c807b0376016405d85e30cba18d429785e10cc218fc2ef865f0c8a172427e84ff15122a142098489086618ec5408649810e10b231dc04100f629fc21b842513762a34521452f80b210242e64423837608c403d805908f211d46e880bb0bc6197431a8423145e365c518442380f606ec02c80bb0bc2198431f86170bbe197c2ea847501ae032c02085950a5e10241e48a810c76108c20f8537000e1922297c07b0376016405d85e10cc218fc30b85df0cbe172423c8475008214bc540863b14fe107a297c07b0376016405d85e30cba18d42f086610bfa0104297836f0d13380c0ca452f80f606ec02c80bb0a5e38da118c23114da1a241188a1911b9334e02c80bb0bbe197c2e4806d000a3462344c2310d1229b253cc425083e28fc21b8a8d136d1a26118805900821a2446e4a778b4628e246eca870b462a22344c1bb08b2035c065807b0b2a11dc5408a2f057602ec2ef85e10cbe19842ea85fd0c2e18fc31d841f000e3764324ca43151a09f44dd8283011d18ee15d80c5019601ec2198435086e29dc4dd8a8d009e290c6e280a2846301ec02c845d081208c450c8dd10c9229cc0de863a8c9308c450c8dd10812117403d8059037618ee05d85e30cba18d42e645e9944a2a344d745cd87f20ff41df83c7195e334c54842318812117403d8059046229cc51581bd0ac629d46e885310b99158e06b855c88f726dc5468a3e8463117423e807b00b206ec1188dd108f602ec2f1865d0c6a178433085fd0bbe) (q (ReplayFast.packedGroup 6 0xc0828a4308d2287452541059bf638ca005ca5714760b346fe4003819e000c0498003020a02bc6e5859505a60e9400582ad0312361c197807b14660cec4f8810303720b820c4c10500160ab46e580030b2a0b4c1d2832f015e01ec02c87610c2219542f380bb037a17342af400b80060b4c08280af1b16372c2ca83a5065e0e841d38059148e02141648d17050228cc14181fb055e3342001c105015e033c020807b00b214bc00188a91baa02ec2f086610bfa185c0c68231084a29b40c48dd50a5e01ec2ca836f11961a540ca81930a5a002c07f81a504da0a0c14382851b5e3654247442584620634057852f00f6016408280cf000622a46ea80bb0bc2198431f85df0cbe1754020855114e229d42128a6f010e34942378e23136d1546118818d015e14bc03d8059020a033c00188a91baa02ec2f1865d0c6a178433086170bfa01042ca836f11961a540ca8193001a002c07f81a504da0a0c14382850a5a123c2a983fe891f276c4e28a2300a2123a296c5951196156454a4231800622a45218003115202bc5238a3f031a2934297807b00b204140678dd501761784330863f1946168c33a418d815e14bc03d8059020a033c00188a91baa02ec2f086610c2e17f4168818d0462361c538423185a202bc020807b0b2a0dbc34a81950326002c07f81a504da0a0c14382851b0e275c4df8a211c6a0144062809e831b0b444548d87148d000e057852f020a01ec02c82311ba202ec2ef85e10bc6197c330865d0b92187c2fe86170c1a06342968a6d008202bc0c48dd10a5e01ec2ca836f11960654005826d050e36bc00182ed8b6a28e2001c0af0a5e01ec020836f032a000c07d85950d26372c02c87611a2601a419782ed02d2059c6f7452d831a29b40c68a2f031a02bc297807b00b208c46e880bb0bbe197c30f8105008215442968a8905db16542a9854d05da232a2a8c18d148514b604280bb0bbe197c30f85950aa2346419781fb1b0609fc14182e4831b02bc297807b00b208c46e880bb0bc6197430685e10cc2185c2fe85df0cbe172408280410c760634296836f1456373453a452d808201ec2ca88cb0d2a06540c988c9001603fc0d2855304da276c6ee8283050e014c4e2848f81de027a0c6c2311ba202bc2978105008201ec02c8595031a28ac51f8a75010a14c44b98d1903f6152c13f82831a15063605782310a5e01ec02c8dd10176178c32e8635031a28e4512852d01ae28420c6c041019e02bc118863b0a5e01ec02c8dd10176178c32e860d1b9606343658dfd018601040838041015e18ec03d805901761784330863f0bbe197c2e48ddd08522a441e3848e8d97165452689b90a620e4c464418d808202bc118863b0a5e01ec02c8dd101761784330863f020a165406580d708e21b2c140818d04f91b2e5268dcf0ce918ee5198107152914be0dd84270d9508c6118863b019e367408280af008216042cb8595146629c410081bb06de14bc1428a2104aa0cf41de8d83114108c6118863b88e6156a247c41f08661252118c105015e16545198a4714e20aec04282cd050209f40dd818d83f60a0c2974105819e04140498105015e033c6c58a56820b033c52980cf14a206ec03d8059031a297415f80bb0bc6197431a80af046222a4082423194ba295c34484710a5906360678a53019e29440dd80af14ae37dc082ca3b0462102c52c40af815e11742308a8908b2156a057c18d020a02bc020848e85db0e2c176452f80f6016405d85e30cba18340208d0d04560cbc6c1448f917a2a220c6c0cf015e294a082c0af1b96165408282d3074a063419a8a60831b033c52984171b96165416983a5065e01ec02c8479145e2a1c15781bd142602ec4cd8a42820b02bc53680af0a8e01042ca818d06de232c464851f0209063605785631c5d04162c58532815f033c020818d020a045c05788bd0c76289c298854b12e50416067818d008214bc45488ad020a06ec45e8a74820b063429788a91bd2010406788ad020a102403d80590176177c2f0865f0cc2191431f848f14ea28fc2b284250d9e122c6f18a6e891f063429788a91bd201ec02c80bb0bc219842fe85df0cbe19142e48041019e22b408284091b96123c1b788ba891f29342b2848f0b4613fc27e8a4a8a5f033c0c68105008201ec02c8dd10a5e02ec0dd8a75117a2942297c5e30cba18d429748bd8aca18ea344ca5114ba168c52d423180f601640678d9d0176178c32e86350bc219842fe82630082271c344418d8ab604160678041046222a40828117115a06340dd86cb14ea28fc23a856514de14dc4bb418d8082033c11888a9020a045c4568de9081201ec02c80bb0bbe17842f1865f0cc219742e485fd0c6a063445d836f14ea15944bb855307f922ee020807b00b2365a456c595138e29742d0c8cb0ab3152c466418d947e28ec526856512ee168c2a98a4b1c1611d452241058462035c6e5859508f204143658da71ac5041623c823101ae372c2ca857f1c2a11dc067807b00b204146ce80bb0bc6197431a840900b2063446c8a6e820b11dc11888a908120412118c409019e01042b185a10ab206ec53a863b0aca08c4528463b92ee154c4ba423180b2289c11885311ac1156606785630126033c2b185a10ab2098c03d805901761024456863b146e28ac51c847506de366445d48ad84c6) (ReplayFast.packedGroup 6 0x5ac69742c98016019c6e882c91b46000c5078a0913f614c41e4839511650f26298807f000627fc07180591a3207f46db89f8846327b411889d2859317b41cf42c3946227bc4ea8231866205ac68041eb9b963554704406780ce156a057cd9d1baa28ea033c00b08f210940018479008211cc057845900b227fc5048a0b140e0ac403f8d268017000c08d8dcb00b21654118800b14060bc453a808303463704014810b13a205ac033807d057214dc537843114da11642378475015e29c45398409038213d2033c00b01720b0451f400b8462372c2cc800b059222a416181eb00ce041423e8087085a10c470d8d228593002c0018dcb0b2a0b241e480870862281c01481a287930b241188dd10016000c08d8dcb0b2a0b5404185ed034607ac07d810b05820d3c6ca85ed148a278c0df82ea869f01644fb8a4d147206fc1988d1f08f50bae2ca80831b96068c08580fb0bda000c08d805900fe119c29b8a251396278c0b5833102aa17dc32d85e5017603746aa89b0859308c46e8800b0006372c02c85950592021c218802b00520efc67c8a0f13f635e423583ff0c721954308868b0006016468989fc859308c46e8857f059217b426642c99b46000c02c8a0f13f628240828531078e0a4c1ff89f90c7207f432a8611045907ae2ca81ea820b000c6f0400b848a002a033c0030236372c5058a0f1c0235aa005c0030016041406b80cb0236372c2ca806705d6281c0d180270502290c29b8a811c022a0a082c0d70196000c08d8dcb0b2a11c4295847514162a2c0d18537004e0a0452340678016035c0018dcb0afe019c70082c880cf000c02082311ba2035c065811b1b96165408285ed0346009c07d810b0502019c06e834f084614dc6aa89bc869f0d3c525410588b2035c06580030236165450789fb141235ac03f8a8d050226ac0fd80dd14f9002e12280030016041402082311ba2123a082c0d70196000c08d83c908ea3654082448f81ca116406b80cb1b9601642ca82d50bda068c01380fb02160a045218a2f13da274c03e833102d635a2033c4590006046c02c806700fa02ec2f1865d0bea11ec29b8a3113de0f9c4ea447b80b227dc4ed83e71471019e22c80d70196016403380cf144a278c03f8331017635b44a542d58006281a005c23105aa09142ca80d70196372c0d180270502042c07d85ed0006046c212847500160d8e0df89f713de0bb629b89e2801734a407284590006046c02c800b06c601f405d85e30cba17d417680590a6227dc4ed83e786621962005c0e508b2035c065805900162a4451880cf13de2754100807d07cd10962f68daa884735544e243e7866205ac2ab4363949a14c4512434f8b46293216ac0e508b2000c08d8059141e0afc16a88a91a9e35ac23a80410176177c2f1865f0cba191431a8e0485ab000c50782bf0812039422c811b13f614c416a8d6b05a311d416842d5800601645468da513550b46001869a8593282c2f684d084630b1c2ae41eb8106068c00d8e24832b167c4eb4193806206360b58068831335042e4410788e6286205cc0031b9616545018a3f010602e2082c0031b96165450380b91485033e0018dcb0b2a282452280b99b12068a020c1bf038627d42f68a0c8017016403f85c71c15000e6e5800301b6038c072800b0082382452b8081012602b616984731a6628d2020cd3b0017000c07280e30016033c12280b90082000c07180dd01ca002c0568105136e29d46928a6f0a6e28ac53a8a6d0a6225ca082c04101720dbc0058595119623242a98e168173000c07180e5001602e4067c6150d1102e600180dd08f6091400180dd0bd20394304800b04060104005810711b902b62ca8a5714e22a541f3836f0b41002e00180e501c6036c0208dcb0b2e165405c84731432002c7048a5101020dbc34980d905a2289c05681bd10860ef46a183630e32059c0848a5902e22732056cdcb017211cc50c800301ca038c0058a5106de165402080db1c12020434980d905a2289c05580ad00f60b5205cc003015f03940718a5704b62992001c0cf015e024c00180af08b2105a057c0030082165408280b908da0634057836f1196155468a40af800602e423680af14ea062453940b9846202e41688d868173000c05780b91ba6108a05cc231194606542ca8041020a0dbc34982310006033c6e58597146e02e442181bd06620ef44fa83630e32059c0848a9702e2276205cc36f008228dc05b80b900f6372c02c8581065e0cf43b0834f06a6184432a8603032603dc0d281ee832b010406780af00061164082819504620b241b781eb04c616642ca8daf1a4a0a1c152879683d704141b785950082000c27888c508ca356434980cf1b96165c07b8425108606f419883bd03ce07ac1ac8d4b0ed61c643f88167023e04244ea4425808202dc05c807b1b960b5602c8581065e0d1419e876102c20d3c308865503de180c0d28192859308c40ca8105000602bc2348423000611a423180af019e01041b782c90b660b52164c2630b3216545478d25054a270c1438796846304140578a711506000c22c8e35015e118c2348a8b0b662a4a0cac00308b238d40678a51020a065452941bd9b06370a0cac003015e033c231846914aa16cc52d410580060414236818d1a2a11ac6a2418d800611b40578a95152606262358e3c820b))) (q (q (ReplayFast.packedGroup 6 0x3ac4c4809f01fe06940c7400b815a002c0e5804104ba0412058c5951096210c20c883e815b000c0044093802202c4045400b86da000c00481bb00f601046e88595001602141608281003a2a342c08da3015a0d140c68187012628c44f78a8b137a03846b840938b322a34229808505260b042ca827d05060a0400e807b0376024c6bf81fb04c602e40c9819504b228a20cac33113e226a41c984e283272a341318193034217a40ca8a328327064c44241a18a622a0c4dd8195886e154c4384193912e106443740b980f627dc54a82031b722a2408180b8831b01ec0dd80ad1b55024e6d18d7f0006267c0498187020902b60208da31afe1654005808505820a04013801d04fa0a0c54682930b0235ec0c380ad04b20cf40bc8166830f03e408bc47101b1041600189a7019f168c4d2404180160104160855e81730f1c01c843701c2023c05bc011016337ac2ec40ad8006267c049c003132226844c78987057600e421b80e100cf27a4047400b8016019c6f0825d000616544c88999133e269c1b785371c522672033ca19008311e46bd400b8006264c12c8a3c801309744cc4003801234ec05680091aba000c0048193022e372c0058083059e019469c859507420e940f180d908f20cec02089e50382296a005c0090006372c2ca82cf074a0cec45480411aca2a640824003801602b4001800b0012019c04940038016010405580b50012000c6e580590b2a27ec4ff80b1010a345c165828105060e841d281fb05ed02c60048d5b0209010600480410162064c11881168163010400580ad8012063404940418012010405b8d3b03d5010600480411b96165416783a506760e8445480b9019e020c69c8d21034a064c08b8d5503c602b40c38d5d0162000c08d89cd147626cc5298a57006205ac13384090fe9061e4f282ad13c5033e08281870abd02e600480411b96165416783a100ca016405c80831a72068c69080fb03c6036422c8195017601f403f80ce832b00246e58595059e0e9419a832f00b2178c32e85f5032a216c0aa41958012372c2ca82cf074a0cd4001824e832734ec00440b9801201046e58595059e0e9419a8003140101060048581008202dc2f681eb0ef634f41d78340816f038c00480030c4101060048041055602dc2f682e6816f16540048dcb05560e8400189fb055e09944ff4067801217b416982e6808300240208db50bda0b9c00440418016000c4ff8a0913f60104232845b0d522832020c003141201fc0048dcb00b2165405d8a130bc604144fe865d05a618346c783a4801700240018dcb0b02165416283a1074a0ebc0d083408013000c6e580590b2a002c0048a0314a20bc404185ed034607ac013802901f6042c0208a6f086210bc53680d708b211dc2378475086602e41408de914ea29cc03e81c1032a02ea020c00300120bc450185950106372c0d1810b13a205ac00581eb1b82046c03f8041145622a451f80af0a6e29d40338d9f03822a64539406788c629b2020c07f000600241788a030b2a020c6e581a3021627440b58d39034a002c0f58dc10b72172c33085d70082070453984271aaa26dc21b808c8083002c004800305e2280c2ca80831b96068c08589d102d607ac2dc85c90cbe17c407d805902ad002600580031b9601640338087001222a40578231032602ac05b804108ea13f4657842d073e0efc1e584330bda27fc5038a0f14f614341fc8a0b0c6232b41614193810e000c6e585950afe064c1178a068327021c6e585950afe0a5c0c98204832b01642ef85e30cbe197432285f5058606544f842c3881215942454205800601641024297800601642f6820593fe353c50780e308d602ec2f1865d0c6a0b441028cae846311dc71a400980ce000c02c8009015602dc0208475195e0e7c1df83cb0bda28145038a7b006a14e2004c00b1c62019c04380031b9616540048a53140e28bc07185ed0346042c11840098016019c0438dcb0b2a15fc004822f8bda064e0d18029086211d426840099c6206340018059141e27fc4fd8d7908d6038c1688caf079628142028cd31ac20024116418d88ee156a033c0030236019c0c688a9020a17b41b18067031a22a408285950106372c0d1810b001607ac2f68003023634a4164805903262a244f789d5148a00c40b5807d1a6a155405d419380ce063445481050b2a020c6e581a30216002c0f585ed1a52016403f8193045e02ea0c9c003023622a417680590bbe197c2e482970a6e064c4e542978bbe197c2e480590326276a0c6c2c905aa17b40c681bf13d9063600580670592374416a85950106372c0d1810b03d617b416180671ba2002c16482d50bda16041a282eb031a08be232846708b6345454a418d84a201fc2ca80831b96068c08580fb03d617b402c80bb0bbe178c32f865d0b9217d423d834f045e35d44f0818d139108be03f80590176178c32e860d0bbe197c30f85d50506000c08d82e91a1a15246c18d19045e106400281fd0662023c4ef829713510d3e02c89e5139a0f9c51342eb8b2a020c6e581a3021603ec2f682eb069d0b26033800b0006046c16488a9020a17b40f583631a5204142ca80831b96068c08580fb0bda368c001811b00b20e5403f80bb0bc619742fa82ed079214dc2cf89da879301642cf89ca85db0bb44fb439580b229144f789d500fa) (ReplayFast.packedGroup 6 0xad43cd406d80b201b2034c05900d101be02c806e80d70164035418f80f6063a115c05d0455023e03c808e812301e4048426f80fa09ba0c8c07b03210b6602f83fa811701e404542d580fe1082168c05f07f10b2602f83fe8587017c1fe415d80b605720abc05b02ad056602d815882b7016c0ad415580b6055214bc07f083d023603c808c84e301f413842598cba0962149c65d0c990a0632e85ee84ff197c6eb427d8cbe18f213dc6290cad09e6314865084e718a4317426d8cb6193a127c661049d099e330862c84cb198430340118b7e004212cc5bb0021093e2db8010848f0dbc0dd82b7072d090e04284a28483021466e40a38102028a11ec087085508ee043842e846f019411b4231810a0a02117c08504f108b6042827a840b021413e4203810a09fa0f5c5950701059e031816681430204050409f8102027a052c0810149068e2ca8382834316541bf419d810606720cdc0830335065600189a28327000c4ce41818006262a0bdc0031331046e03181c702f6059a05dc1c700c605cc69540b981c616e2058c44b195502b60f880ad03dd02be1438285167d019e03e81bb06de019c0c740ad8b62327a033c2730c361802005c6550c4d002605d8a63001202ec52f40098016071469c81ad1aaa01fc0c285810bda02ec19f811b0b2e00241de80ad037a106c20c80b1115202bc4f3805b037e02e411e85c1142e273c4da803d01be019a05cc0090176293a058c00b030a16042f680bb067e046c2cb8009077a07146aa85990afe02c405c8db308a502ee004800b0bda000c05d899f14de29544f7824704a638c402d8a31143e0cc40fe822b0c2219542ed81c51aaa34e44de81a5020f01e406f828b0072022a05dc25f0175033e00885c30c2102ee0018999015b01fc0e28d39035a06946aa85ed000626544c585c5130e2624158805b037e00dc056808b0bae19842f08193017626842328ca3134902b60018283050e09444c94009800600241208243132d002600585ed000616041a280090bda061408d81c51aaa020c2ca81a3004e041c056825d019d02b61db82590159041e2ca868a817302e40de40b18162279a067c003132d02b60de80030b3226444cf898b13260cc420c8537015a269c08384528173106405640b1866228a2056c0b1109d002e001800b015a26341238a00815b002c00180ad0016092c0c0836f0172002c4548003019e06540d0823b132d068600189950b3216544c782a3040506560018a99194d033e0018995133e269c0678ca30341060600588a91aa102e600582430171048e0e380d8820b00ac1fa40b9800609044cb40ad9332091c52f400b80162804001825f1319002e005804080eb16342bd404194be000c16c400b80f6002c00181bb1c62010405c81cb194602b44cf8a3114aa2a44545805d08c2039c2b280bb0bbe197c30f8105032a03c40308074820b27cc52a40ad8082002c05c8ca309da38c40dd807b0b0204140f58467040a060419e80ad045a048c5148a650832017407385650326177c32f8645091a122c282840714c108b6116859511560e4c42e422d8aca29920c0c00b008202e40e58105000608b44c8806101e2060403ac1ef1b5201d2116c07b0376002c7188041017207ac102825f00ba119c6518cc10176178c32e86350006328c4d0805d08ce26741e3853107f6101c4d14205840a293a058c38b016107ae1178a6a820b165c6518e31037601ec1d383bd020a119c102825f0006264466089a100ba02ec2b28d088343000c2ca899313420dbc29b8698820b0e9c65181cb0006269c52e8a39152a03c4129845b01ce288c11681eb138a0a0c1428db1149a079c0d084fc8173000c05c81050082002c00182310b46269412f8a68846338c40dd80030b02269c51c8a9b01e2017423684e1015a06f40c08253065e0d1451181c703fa07dc11584ff0c22195432984f6819f000c067422f8006097c4d3422d9446037c14581ea840b000c12f8994820b165c00583bd0082097c0824203850a1e5a0f5ca3900ba34320d0c05d010a165406b852b04fa0a0c682418d80ba08b205cc99f04be298a020c041059a1572020cdc9001638c40dd807b008228c4522805d04020dbc05c8003133e010c0c681958302298a0c6c0f1030f018403a40b9948a29542cc8595054a26f414380df0f2e09b430b86610bc202ec2798a8f19462a2c22e8a80808f162c2d240419afa002c2cc8041008e28941b78d7b08f213f405c818d0546094c51440b9944e289451985990b2a0a9422989af086e0a1c3ca40478016010471881bb00f6166402e8d7b08f213f402380b906de08040c682830546061c13682530c3a19542f38a650327116c489418d808603c40308db103c201d20c3c5990546094c52740b99c6206ec03d8a3b148e29240738186808f017471885990b2a0a94229818d06de011c52b89bf050e1e743cb84190f29011e02e81bb00f6116c02389b31382039c05d85e30cba02e44dd404788b60dbc07880610b2a038421b8d710f2a0a1c14489e5142a05e40238074831b38c40dd807b147626c45238a4901be061e22d80bb0bc6290c32e80b9878e101c69f40ad8b02165c19e83bd0379010671881bb00f6000c4c889a11326265402e80e708b60dbc10080bb0bc219842fe861704da0a0c1438285130e263c040804d1a06)) (q (ReplayFast.packedGroup 6 0x150c229468b8b2a1672344c4a50b1119e61aa85928ceb0f7c330c5190a45187e0e4861e8cbf145c29145e18bc20c8a272c4ef09c919762a4851f0a75196e2a1809d054919661c683aa8caf0ef416b85688cab2fd46038537181d0dc6111832c860f0c1c1c983708ca712042b34651890a159a2fec3930bf9193e1f085228c8b0bfc322464d85fe0c8a322c11f064518fe26a863d893e12d231dc119036918e624f84d5024a12d231ac215148118b61b485928c0f146429245ff89de139a2afc02f00d61f6c175455d8102020c0da452788fa15b2213c5af0b25107e02780a287ff05841fcc4a509990ea62a98cfa86e309ac1b842138b2e084610882130b1109fe03f846504fd0e560fe821c86c7073c1bd819a858703d40e480d884f303d40e580d884e30f7c294426f80c6133a100c5190a4d02be02a842e81270b7c1d44071839207dc2d6839d0b2618b4038858706c501c6316839d039207dc2d681ef06d6164c27f8385035a06bc0cc811b0746035c16782c505a6133426784ab0a1a32bc12f807101262bbc55f8ae315ae2bd45568af315e214c40b685370eb5024e26784ed070e157c049863d015e00c41008c47184214dc621420183da102c2098c3e83db137c13c806a815f2e3c5c985371709024e3178b790c0e2e42038c1c903ee143427683a305a60b1416782ab01ae13fc0f781a5070e09bc13880930abe01c40578c1b17f230545c183f9168d02be05783ff0402172450d8d4d0d3e07b4143855880e30b0c29b807117462db46488c9500620a1c20982f680e301c464b8b75081200bc1ca40718816137c13c807087f3102c0188395850e0bda161c0af16822fdc5fd802f078e118c205855d05a102be0578c2b170e30b420982c2815f02bc6178b8b08160b0e31880b8815f14c42a5875c812709c405783f901262bb456a8ae915ca1594298875c8127016c03f8537154e2c745708abb01be00dc14383c7040203f404940af95ce2c7c20f80af162a2c8456e8407058617fa138c271072a2acc590816d158d0e5613883f9072a2aac29b8aba872b05b41ca43f9957a14dc566427187f209c40b58171178a14dc5d6427184e205bc5bb853716fd09c65c48537174d09be31e826f0c6a00bc0188b2d02de2ca2137c26f072a05b454f8abd006e09c2137c42715622a745558abb156a2aa4003845d01be0a1c29882c904de18ca31ac63b0c6a05bc31c463b82d605c431d463d99ca1c3231dcb3104e22eb231ccb2904e22dda31acb2d04e22e22318c4df04f309e42e9462f82d605c45d8427181be0a1c045867904e1109e54e8aab1552037c1008426872b2a9456f8b2715d62c8406f8037050e14dc1ca462d8392179a306c1c90c1918a601784370119189e27082968c43161c266418f8372040c0c7436386f20d8c2664397872e1762211c03f0845187e04282cb01b1187620884b109b5185620884b10c2a01aa30dc1c90745185e16283a28c2b36040954611822633da306c0c30745182602d8d2e8bff080434f438383720e0c2ff818e8c0f05bc5c6825f155909061bd82408c0714f41c38263034118062b785a48bfb09ac2a58c288bef0e642fac315034117c628b85248bdf0d7c195415184460ca20a5c151002a052a2f4c54b0b4d179e16583a2892f03bc24b43f780f201f410c829087db0fb400c83f68bcb013c22283cb07dd178e17f83208bc315dc29145df861e0e121bac38b06e90a3e03c807d051d176e2d885128baf129425f45cd82c20cfa29fc54b0a7d171e1eb84bc8b8b058426545c389de13a22e0c2cb07410a3e16f828e86ef0c041bb45bf840e08b22ddc6dd0b661b522dbc07f00f216da2d9c07f00fa16ca2dcc2f3077916de241843c8b6b01ec03c81a88b6714642a045a1893e13aa184c2cb06f60c222cfc0811bfd166602780a088cf03dc233457f9b4218ca2afc0e501ba038c5aa42d985b206240364117839603dc08b455d831201aa2accb730a622d922abc043014115562a18454884305dc0b34155837e0cc40aa42c38c32364c16185310841154608581c5035a066a1cac2b504020e5229cc0e1007610ec047426f9b421de4137452f839207da296cd03053a13d2295c07d056e277227ac3bb0b3913ce25284bc891b06cc24644f183fa36ec67e822a89c70c3419444a3805e103c21d84a180d6126e3ed808c891f07540b3448d82e607ba245c2f31a61048e031812288f7145c293446d81ba00bc03444678a1a07d21b7c36f0376063a225c3a107460c541c2442d83ae10b2218c3c105a110be1c083f2885b0b4c65d442b88760232213c287072900460ab8cc700210d160758344853f0a7c2ce442584fe381a211c4b10255108620b8b22883f117458a4253869e17aa057c287015e094c55143ff81c602e4034802f16550ff6104822687f30fe40b58171177d0fee2de806c87f32df40b78ba486c70cdc1b143e787820b62058c0a1016207d21e4c10902cd0ede0dc810302ad0ebe16983a0873f0e1c1d5426f8116001413743978b7a01a21cac08b0cf209ba1c1cd6f02ad0e061e783cd0b110dfe026829f089a028a1b6c2d307450d8e0e98111070a0e721a7cd5702ad0d1624c80b10929019e07f806682bb040c0ae433b8942126a19ac05f1ac1019e15b806685ef01e43fa42f18b2a3362176c45d1c190bae03c8e1085cf) (ReplayFast.packedGroup 6 0xaa233ec26f127119de02a84568cbb153467d462f824e0c8a312c0030cf917ee1ef82008ba3000c35745b3838a07d217ac2f5055112d625a85798af20c8a2bdc1c501b10fee07283fa8a5706ec29545638b1622b22adc0e50eb9155e1ee865e89ef00e427b439580660e52215c0e108550b0e16282c28707040c1c144a381c2128a29cc1531bbd0bde01782f689e307440fc448d83a20672233c1cb08cd0bae06e82ea888f01ec03f8a09140e01f44fe88a913f637ec1b18a0e887b16b42c9436786ce109a19ac3350689108600b8019045a035c11e40058a6200121a2c3450dbd0dde03d807d06ed0ec623c82cd01b10d8e29885ba868b16cc36d4335866a0d14276807b00fe13a43644335866a0d141d886d106c6166c03f8079087a0fde23e8512876316dc1b1437f8d7614fc35e436386c61b6c1a286d686c70fdc1bf854306c50e5e18a833c86ff16cc33b436d8b36164a1b1c5b30d750d1603f807d0a7d0cd634085bb0cfe01fc32e43338b0e0d0213fc30f03d50016002833483af11e40eb84fc84df15342a5893482b734b40ad426783fa0aec115425381d2155a0a4c045021205d40a44243841a090a08ac11519ed093610882308483071c075848c83f311d427e4193821e074a0c0c01907961a5418686ce82af0424199842082ab158c2ad40e3881a10ec01d80e108ba0f0438686331b26099c32383e509aa1222068c3c108ba14e42ec8d9305a10336024818681730bfc2bd40138a621b52001c0630026000c05c840b08122f043b080630006004c05c840b00c206042048bc1080a2ee4223886f0a162f0a05cc06300c22b2c203840315922b0c223877904de018c03081810a15023e0d780a080af04642eb4003802621c4204840b10b6000c02b883f00ca30740b580fd01c602e415785c91aae353412a815517e631fc27881fd07620db202bc85b10b9007e07e8156803707040ab401383f2004c42d884a802707e400180d1017e018c12d80130c5e31042098c3f092a01840c9834516a6037401884330036172c034401b81ba018c5d7806517fe00c400d8da1011a023c12a81a5034e2f845e88289049a307c2788363066230da009c253000607e401880610326007c00980e30bf605ac07e8057068a1e5415780b90b96174467a862507e6033405f8013095e04ac0d2809f05060b941d3836903dd015e2fd816b01c600c402b8795017217242e58d571b4209541208b6708262da2120c01f0026090421983f080af034405f8495087e10cc0b580e3006201a42e485cb1aae368412a8397055e0904651805684830074046808f034e13dc141828706fe2f1c1208bde80af015c5b58b65038209fa2fdc0e3006201840c98063177a104c0b88bbb00d2172c6d08345165e17ec219808f051609545d445fb81a202fc24a434581a20d121bfc06317522fa407e815484a707e442d8252856b0b7c1d6425384a6104c2088c8284a732142078c8c849b006c15782bb056a30dc1b18c1e83f301840018afb163207e4257806109621e6c58741f980c2018c562816d019a006c1268aa103f22b440d7819c83f301840318ac502da09345508193017e004c12980a1013e150c03184cf0b3a0ee428781f884a701840318ac502da03f40dc81570be633d46a3824d154203440d2812b032200fc01e8b0f15a61aa458a84e1163602fc1bf806103260344066859d0a1e13f2126c06100c62b1407e824d15a206e412985fa849b00dc0308063158a03f40328adb019a006c0ce8cf7034a04ac2f582811aae17640aa8157161202ac1bd808b049a2b922fdc037034e04aa126c28705122bbc1268ad289ef0a2c0474071876201c213dc4f704f617ea459c1fd045509ae1358c9a915b153429948ab8a9a0e3467d48978b0e1342001c00310df13b4137485d90ba212e425840b109f1024635484b98c211362098c5e800721c422680030ef1198e10c8326800716b4331840b080a000c2ce84470a1a322a331c40b080a10244378c88889b212c3bc88710b5a000c031801f0026213c44b84110826320c62f8bbb04aa05bc5f8817f0b3a096c61f83f10a861134331828b16cd225e646840f10de3212427c77910e21434427444781a202fc223439781c601945ee8b4500660a2c1cb82ea909f16b400180d1017e324c2088413190e213c647487180c2216c4388b19162e10344378b0e90e301844388b25080221bc589487180c2101c2018b1110df0fe43cd485d80c22bec580840715fd216e3bc850d04dd213e2ce8447888e12523cac06518321e5460b484b90960184558884f173a104c5cf484f90962e8428687789097212c202840b0bae1e6c5cd484b80c22ae442787611095213e030850d10972adc2038ab4907f096c622436d831a0cbc1b647f5805e354a16cc543013a115a14bc3c7052d0016007800505b11e762e48d4105a115fe2bf808c8f37007c00983f28f2b0194030840708262b6a1b6c0cd00c62f0464683310a6231fc1b68c9687f3018c1fc47798ef209ba3bdc58b0a9a16923bcc0d1019a13f23b5c38d19c91d8606880bf09311d762e7863708120b44003806a866b0cd40c6470d8782100c16846dd83fa1b5615e818c8d9f12f40a643fb89120fec32346cb808603a40c346a9888a1a6e1e5823c82bb06e40ae469981d606bc04f469589560f4c2c44693813a))))) (q (q (q (ReplayFast.packedGroup 6 0x242c1c689c4851b337c033828d0522267c3df428d851a019c16e828d00ce276c4b987fc86070c544d2839685bb25cc41842918cea1eba146c9ef0c0d090e013831c80cf337c03340b7861e0d6c4ef81ad0655019e05b806704860a3414889c10faa275c4c1429189de251c0238944851b1f244b7893f0ad625c2121c90f11de270447f4067816e019c1b0829105ba0c0c4e084ef0ed6226c18a828d04860d541cf8396860725343dd8973102d0b7605b8067052223c44e089148523019c192428d89de06841c28387030a16a42b884e6816f10cc05b828d122225c436d86d9130613bc272841b0ed62254148875919c216ac4f2896085230eac2828507075a0e3c1c884d90d5d0a3605b83e319c20c0c148828d0faa0b743e0428d89de276c4af876b0bfe0a3444943e3816e0c0c15a86e6860723fc277877b12190b762a584ef0c02263a148c2b50f9102de2198067064a0d842128ce10a1202dc41d87dd12ce08642f1889b051a17fa05bcce109de147405b876b0bfe1e44146c1850b5502de28c84ef034a13944c7807f083a14dc2ff876b030a16ac3f6868d043218ec100828d05220c1418183e305ba02dc046451d904225cc3e34509900a24544b987a8884b019c19284ef084a1d7c28284d912711096033832506c2142427784250a3a27b4376451d895e146427784e5131e14dc2ff876b030a274c17e83150c761fb2212c4ef084a1bb428284d90f6d1096277843309ca01fc20d8047084a13cc1eb8201043220e2212c74b0d8a0eac1c783910a0a141c1d684d905ba1092284c731100a24543d4821904020f5c279863911f50d86671836100ce0c9427785090ebe27b44b3450999c60d841878067064a13bc284876b008e25942ff818505e221746628119069a18fc387450999c6019c19284ef11f60c3c1af8ce7139a0ca2192c7cf12ee0c944b98828864b0c3c301897480cf019c28e832509de1d6c2b7876b0ef61e3c18a85090f8a17fc0c285ab13a5142667085088adf15bc192475b856a019a2d5c31506ae33cc12183848a131d6c28489348adf13bc28c854b0b5626fc2d243258ade0c92397c4d50aef049425a456f8a3a019c4ed88270432178c64c88870127098c18a81a1070e024a28ec06706c2338c28e84ef056a15bc2bb89ed0dd515de0338ce30a3a0ad44fb856f8f8a152c32887aa8a3b0ad4192c7cd0a9619443d6427f92a2152c328891e80cf09fc1b08ce10e5e1e942778361034a269c4fb8803043217fc0c285250ade15dc28e85a9064a019c31d472f8f46240c4b987fa84ff09fc3d3854b0ca21e7a13fc27f11c6269c50088030c721cba500c27f11c6269c4fbc5190a96263e27785ab0bfe14f41c3898e934f27dc40189a711f127de2a5865112e61fda13fcce311c613bc500827f0e5e13544fb88e684ff338c47184ef1402152c13f85aa940323e42a5865111c1238e481854b0ca2238a4f7c21513dd27fe2a589f48c77086431d49fd82e613323d8c3570b251b9e3d885090dcd1e963d387a50f4127ee10c89f9864215dc29249f7890a140a3d2c79f0cea1e92284c4850a1127d628c853c93a7274c4d149f384320c82407c8670f6a252c40749f1824a19324f7c35f1989277e187835b13bd27b626a850493d711d432449e7895616224f2c1850bfd09fe2ff8185070e09fa4f0ccf50c65277e178832893bb152c43745e7870a179c0f549d3802e009c4e949db85be152c2b4456b85be120c2a5856a93b311d411e49d78906327224ec49d096527561cc8396899302ec26449d3829a2172332c0030cc90c6e18d81a093a303dc67849cf8a3e152429e49cd830a0bc242ec85d138d272e0f581a3010a0c6a4e4c0bd018e07da18ec19913450c6e18d831d0059271e0da80eb03ed115e22b8454938b1f4c049890a93870b0411649c188321392284c4d90a11180e28f85530c0633ea4dfc571070e14f4273898f84c6263a4ddc15518d926e62a58566934315342b34541850a15a2272c4ef0b8613940c285750ae215042d48263134118ee1928291011218ea4dbc54d0ad126d62a689b385be15a24d7c3cb047526b63e6896f1296221a04fc04b013d26ae2f1888e935313bc2d449a78432015c193499d8b2a26724d2c2430341268e1c281eb059608b24d0c3870345267e28c85c7894a171a4cec3150d11266e1ee86609333046432645c78b8e148a4cbc05500a213024cac595062a16224c9c31d0341264626983df0965011e2a98046931f06140d1498d81d6027a4c5c3e10af117de18a85f707320d44121833c93130d4419e498781a607ba4b9c2190c0d01d617f8074929708642f1491380061a1a026c04d0141237610a82d70545236e237823c8af315e425b48d9966e2cf42d18b3a919711bc24c4457995e11bc22b48c981aa0e8a351c0030d45231601380290462035c657485b81a6035442d48bd839e0e8245dc02900320532456c55312d922a62d6859c90e30b5c1d6486f8b1a0e342d3485d839207aa1e9c3d3195d216e118884b805632ba2c1c583098d20fe0e6810f03391e6e1c687ea8f2b0f44263477981ee12623b0c3870b4d1d7634a8cae8daf1b5c4b346df87360cfa36bc54d12c51b562a58553126d1b3e2a5855312c91af625685888d7713bc67246af81ce10922ffc49f0bfd1a060e2819c8cff034c0fb42f385e6) (q (ReplayFast.packedGroup 6 0x247e085819c8d03042c340491581d6243602580a0921700ac10148ad8906159a36fc8ad12dd057e0af83150dbd0d2e186834b0b9923be186834b19e5238e2a182a8914f00a400c814681d303a426846398c72229c5bd81711581229e0b7816d155d229642a840f163109162d782451311106620c84e8817f02fc4e880f70efe114a447c54300cd1d7e2c2833c8e23042c3af45fb8bf60e341c98710819f03f419880ce85d30a0c1744495887e1252431c40900d90f9e22e840107cd1abe07c86ae84570cc4115485d9b261bf2357c2c71acd0b9e2008430850b1594357406d81ca01b20c7c28505cd05760ae8d0f031d215642a8b130812322242ac401080a2c92424c84910ae0e4c4524849871a0e2c423446b88d60e341c58848907b21541c988a280b703f402d481f8366053a2afc0dd0abd053e025814e8dff00341684385870a073c0d045fb8bf61bfa370c38b071a21122efc113033503ce079863a8abb12c4201873489f30e3427c4017802e00ac1f94137826e1572150c21505410c1604280830bbd0476182811d06450bae3ed82ea824f1bbc38181270dc1205e0d2857e82b303f40ac41899a82192a037c06f03121bf2283c5070b46159a407c2190be1091612283bc8ffb350431547ef99621bf2376c4490b311b1625884dc8aff038437e84370afd18fe0df801e8bff039431f45b984da137a1a9c43707f505861a981608a3700fc37643d986ca16e218dc2d70d89060e2ff802c804711e40c1401d8056008c00e80170635028e02180a2843f175c02984bc801f0a2c00780070c16368413284f7043e146c1ec852289c70d24271446b914e0e4c42c400588d600123f1c2cd04611f8608181908fbb0f3c1f842e59b7e0b923eac29309b51f4e017806a8bbb01f403d8b32855b01f415682851a1909ce13985dc8f9b03c40e381f68f8b075465047bb838e271a3d8c0f103ed1eb61e589d88f4f04f4196410580aa041411347a5870e197235ec5e9070e1af232bc3870cad0d1e1a384e28f1f039c22f8d0c8d8b146436285248f0b32fc263477f80aa151224bc443092d045e08b84c68ebf06c40ce475d80b2379a3adc1c1003d1c36234870c8eb3117438646fd88c60f1c16844a1882210e42504615821e12322cec0310c290ed61da859c8ddb0f0420184b107c91bae050801904791b9e6058331189d1b6e141808a8db316141a046c593ea085413182a28d7b0b5c1de40cf83fa033c133455b88ba156a346c09d0aa913de06f84f68167165405946758b5a1ec20c0c3d1030102c607780b080b7016c6b4463f881e00d4035463b808a061a1f7c05307dd060e163827882c305840c1463997322c040b58bb682c7058c266460182c60d022ffc49f0d7917160b085c501d3161c19f40a381d2028a2fdc38b0df904e62ae8139139117de08681b48bdf352400445d5818619fa2d5c1c519ed16a6029814c8ae300b40cc89ca8a8b021c2a2437387160dca215c03b085515be10382028ad70c3c1954549839a043c0b34545879600b228ec2cb046102ce015802719ee02cc06a8caf0011144e1e8823c8a130e2c1d54505861a162227cc38b1079139e06180c10741139661a8be7050a3092098c13100590c4e18883130059127e18b831900591276238849288a3072c4e34425871616a220ec4a9005a04cc25f43e3826e0cb21c7c89f072621421b0c16509a10c7606280d503ed090e1c5865c83b712042b640938fc20e4c3f7407180ce079c03881e500cd01d6220859c80e3090c049806703b601c403a87c50f6a135c0f086ea80eb019c212849d093e0e3c28c80748127024c121c5d7094a3384099841a8127019c2d681db00e20c74049841d04860864138409380ce16b404983e2863b019c212831c8487239c49c836110cd076e033830f03b617ba038c24300e1106e266848f098d076e0ed81ad0bcd01c6038841b0b0e0c5425f80bb0999106e03385ad0cf201c420d81ad0bad107641d88030f0a0d843f5441b80ce076c2f342dd84660d02146c28d065101c60388067062a0c3c16e841d08360c7220ec43d0b5a1e1441d87eb06c20d9440142dd80ce0c5421e830f06ca14642d6842508a2107424f82dd00eb19841ef80750f0d107620e849d8cea1eb2228c38f07c719841ef83e2884b16b4212860704321f1c3d089dd0f11109641087f90fca0d843bf441b935a127c20d441d843217ec10c85e310c50f8e40887e306c21fda1c7c6750ef901c603880670b2a1514454424383ce019a038c06703ce019c21e835500e2019c12183e3071d106e25983df101d0f8e21e811b073f1434267438f8b2a019c2d6843d0486144c0ed811b09f2179c3ae81af08a20f5c24e84cc80e3019c2d6843d00e2259c47c87c506c20d5443e43618ed632741a6c4ed07ed01c6033843d06aa01c20f2c355087901c603881a104c61b3c4fa407180ce10f40f081e500e102de2a480b6864b147c29e431d903e21f44a587c485bb0bf44f940938432024a148c3e909810a361108225005909f60f581c90bcd080613e85d4816f181c2b4828513e9024e10084b1064d019e66f80670126241c4bc87d113b625ea049c067051a1f4c05b882f0432024c2fb89aa8127019c146890b0fa602dc417897d0432178c4478093193102de05b828d00ce25f4148888f069a0c0c1c389c48523) (ReplayFast.packedGroup 6 0x1adc496453798da319c29b8c22889b113457f840715f51136205844c87ab16141ea46b7916e21a435b892680a30ca41958051196d1b761ef84b286e7130418d82c10499062e4288767108221d40c58372896f148c2ba84b68ae30f742b8454585b2151434944b5896a130235ec87710f61b7443a463b85621e3a2cec983115625fa250c9671156258a22bc48512850f664a8859e82f70e740bd40cb81ae032a1a8c0dd08ad04b6187812c821b12ec08642918b5e0f62142c07b0ebd09162538290819f0d4412240bf80ba033a04ac095017d06060148180822f0acc14240cb8196045a22bc03b09410bd6204894c85df05c42ce40978a86025c17a409b8032026c029845685530aa417782a686bb0c6c26082ef85de08c2135c3df07ba1d02064c26b10fd031e06480c6862718ec13043078a961af42b4426b92ce1f1c18388c2825b0d74096856a844b1c241c6872a827f230443c895f0f8209ac47a4131827e08941108130827f0ca4196813f062504c6098831306550e263db87a085e30c3c66287af07120bc23dbc89f060e23e23d7c30f198a16fc0d0404d809a0a8a3d5c0eb05491e9618885d68eff0c1c46b4627895a058a25ec3150c05043608685a8809b013415244a9818a03540fa4145843e00b209ac145026904be25484bf097a0fa409744a9894e12a409783eb0985113e227862708a504d609a802c8dcf252c3db45658aca31aa31ac63509811ade1c986ba8d6b152c17d44f989f2213427c839311391ace10882028d63030c65946af818a03540f745ab8b5606d225ac4b505b10ec62a487ba8007000c1d8457b800615ea0c1c0030305028e00180a2825f000c09746a380061dfa343c0030d5d045e00181168047000c01145458006151220ec00308390c4e0018312893f000c24f46658006272a30fc0030c3d09e600182788587000c161459f8006167a216c0030859036600180d8805b000c01644a9800612a2312c3e10e6517de187835d02a1174643884c080e30994038431b8a86027415342fb863615a2146c3670e7103b607682fa825b04b4001828c8ae30f84470455584ee02742b883cd07a215522b8c0030ae200b41bd85f687f307140d681ee857b0fa425e4131800604fc098400380060d942138002800b0af400243e587820f92030c45d05a1000e030800306be0d54343862507f21742312c6250d4627c433246a386d20182260c09d11c5050e055806a80cb1b9c5db4063828613042c3832a80c31a8c35a806300ca000c1a1838700c21ac435985f1042a33bc13046b592261a8c00186b710de152c35a479b8b0e12fa29dc53b0acd15ee041857a8ebf01e403f8b38818f031c18283a08307279c0c1456598e2159461a422b839207d20adc1bf0662056c11543b1810a0ec22efc1cf06f2177a002c0dd0009126606080d5093114ee21a853a850b1184142475b99920eda003cc7117ce31ac630800718151bb614b8a850df907460e8847519f200a465746e3813a150c22b46dd8b1626a2304c0df0c111a2e1ef865e8d03074469b42a181120a82311c14b06c6051a309c38d07161f7a305c5810b0e093209dc39319c904be097813b005908ae15d822a852f118c14b42e788ba0b9a2eec0dd0fa5153e0bc87cc892f11bc24b447788ee37d2293c16d0eb514560d98914899306b434043e780f217721b1c4a5043d0bb60e68d1081df03bc37640d18802034213dc27b003d0ba60758598811f03ac04740a380a233a201cc3690879001e01c800716b900e60fe80131a9a172401c88631602003c12e8c34800f07f40098613199e14c41f38c59130a188c15e821504520bb46348445000e30d413080e70aca0ba405142ed83fa004c3098ccf0a620d8c305805f078e382c58082ed0d950fc602783cb088a0fc2176cccb02f22e645db803d01fa093a003c5310dba35342e482ed000e218c26442ed8a621b743098ccf05da132612e8b00892b11bc24a42cd859a16fa083c10710aa102c20384031621041e08384c90822103458b44c99906104c5874107820e321216dc2db0a9e15a225ac2d70a4d055e0ab8592896712cc2ba85228837099403343a390760e8c417882709de1dec41b43f7840e1f8a1d1c43d06ca200c1aa87eb074613b43cd8ce4874716b41d143bd894a131a1d1c3f7106e268441d42658a861a2a10ec5d7023b12942644107914a323202cc07900b203743fa400f83fa0174145803900f2182c0078da104ca093c083811d04390d6e19e8166868f03d40fb4311899a042420d42cf9b2610c20eac2cf0f0e07544cc877c859f0b3c676879e859f075418882cf0f561df4371872f03ca1eba167c2cf0a1226743c9431183aa1df408c83ff0f6e19d43d787ab0f8612d2167c7b706aa1ecc3d287b30a2a1d7c114858b0a9a14d20eac7b703aa1e7c1ad834706520c442d7896505ae0ef46658261059e08da0eac4e303aa1e1a1c4c1cf074507561af8cc50f26074e1c483aa82ef145c3274157894a175c25e805307e200a41e783cb098e13340ea817703a6055c004868892cb26dc3d947c38f861ecc2a685670a021dea3e1c4d3090a26843e1427380760f94139808c92a3030c4c34809900e0f84404442f80a610ba052c0eb0149189e027842e8b3b03fc2ce446588ca189a4a6c86308ba1e724a3c0bd018e07d24a2c35f02a1))) (q (ReplayFast.packedGroup 6 0x10ec34d8c0280672b640198bda874b03ac5a1435395b200bc07b8c0908be0d4c1ccc0f71812302c20980f115b10b362af84f705060a1c5ed82cd17e90b1e1bd8bf484430e641638220873313041fb865a8657127c19e42dd8b2a216c67c420d8d3a0b5c31a411b898e133c256811a841300641d14201878610e42328201011907364d086fa819f00b424f82dc80af082439f81cd06b2204410688b7019e015c434420d86ca0e620e6c8e9039a0eaa104c20910d20d9c474862d074a1daa104c1cd06ae164c49b83a519d5073649981cd10d20e34474835910221b9c0e68869071a08220e6c387075222dc1aa8315067e0e5c1e0873f019e10f449681a103d608340e6832b124a135418e84fd124e13bc637432b933a0cac27943c1862a0d5c2e643a9871633b447443a58b5a24b427789268733142421388e880af27c43268057124908261c3829111d1044e2c4820902261a8a1c7c05f00fe118c6cd4385855e22ca102c0670409089e57e8b0309c22b3a002cc0115ee312c5ab800518a1081e1038019044d0dc610c847a86bf0de4308435d9aae350423486ff00350d2e18e81dd0cfe15821a4c707071a1ca2196c32d036908f634a823c866f30142348c0c847308e4152404d8f560132196c1c5068d08d611a848312310c662a5865281930324248430f86321802074c165039603a2067c3150732033a178c77b0e3d0bae4538244857b1a5411d428987be204a0a0c151083a0fac0a084c284f712144d0426b8cc214a432f83a304321f62042c7fd07c9020604280810549007613b801c847f01241f9422d813219da111cdb5074908866e486871c1e1a4a0c1c7450e920f6c39c416384d6088a0a8c4a7057904de00c83fc817f00f405f4135810a1552098c54b0a7504b62eb8363094a058c0a340c785d611b2031c1fd001e004a028c589099a0cdc004402b838209ea00cc35f087a014400c830f128a019a00cc35f00a20d64031843d026e04c400c802b19c60a2418684e30cf2166c2cb823f070a060c19e858309ce32d2028c35f02a20a24063832d06e20a241a48050818f0a24271823f0512138c1108063061a0d241ac833d018e04d2031c22d05e2018c18684e3042a10f43af8491047e0cf41c3812d0f5e181c0c542358902115a116c2f1046a05462b5830f02a23314110822c80a308fc028423585e20d74031830d06b233cc11a834a86bb0bc41c7835d00a3018c186805106810e3e25282f100c60c342c98597043e1a243ee84f287131d0c39940338066218a1c2c695089d0dc61ac834b11de08d611a8dbc86bb08fc196c4e305110cae1e78520845308a4182c5170a6900d61e0803485e30d24144c35f00c509c6370883c826b129415e81350bad08b64d1891f01a608b41c242238e6a189439c41d589521de2064c8cb08a9018e21e8063061e03240a88066827f035c464406381920d6417881d5019200ac0aa822312160d641ce813f0192018c1e683d70a52085418240638192075401581550446242c1ac839d00c604fe3bf85fd065612142b3854b121e1674449406384e20d641ce8c4904e205540ea80c90056088c031890b06ba0a2410a813e85130d641ce80c904460cb40d9828886bb018c1ac839d07be3144194c6cf0dad09c61ac827107ae0ca2138c359019213e4424806304e204f2111c22306b90ca6424865f08d50756064875f019212440ea835900c60e24194821504ae041c27c83708713161c1ea41d58922055406483cb00c60f4420a8359073a0e3c0ea83890ea907561ce867d03aa0cac68d8c7707c224721c7c0c906b213e4083838984ae0c121b8c13f06550c1619683e306210bc60988137826e27220eec0c3018a1582096c257020d032617880c9061e0c143db812d00520d640ee86bc865724bc499886511562392178c0c90f6e0d642fb86b105e10756491892511c222ac43040c98f6e032411187a706b20e7421e815506561e6c1ac815106e20cac2c3839d071e07542c38388871f05f42c384c7099a1f143dd4389898e13343e2844c8657212409e84f904e31a2c23541d582ea133209fc6070a5214943d783df0a2e258a064c43d019104f61c7838b071a2102064c359019221240c5813d01921dfc1ac884902aa0e740ea856f0bfa121409f84d31902140c27786de83ab0e7419683290232161c2c086b30bfa12142b3813f0dbe134c31e40c986b205541ce80c909f219f40ea82150655075653a832d065207545f685870d661adc2a08c28819304f41ac80c9042a17c423582710d750326196832902320bf406483df096d062e49783a912610326064818b07122774250432b8c0e1eba144c1550cfa07545f68c2905122d8a09ec7b7027a0caa3cdc67d18a10cae3cd832a8f6f10f43db47bb98fe2c342048c7a8f6f0d640f946bd833a179a35dc6bd12ae1aec4a747af926a197449c477f8efe1f5a2fec88b119e25e42fe87d08eff22543bf898286b30d6421342f5976a31341988c08806b00d417a47558f5e1d54202840f18f11ebe63a8b07081231ca3afcce307d91cce39f873309061cda3aacb0908022c2a3a3c44d0f5d1d0e3a3875509021d0a36ac75f15b119f636a867c8e8f11fc242874682df302c0b78baa8f5f31844278b008ebf30142048c088e83014c1f9472b97b62d0c1448bf48e13030c06981f08d6f) (q (ReplayFast.packedGroup 6 0x300c02a803503c2033201dcc0b07ae069403a8bab0076011456c403b8076015400a8411015a128c1a884331812301c237850d0a26131a022c4f3008901d602a80750c6e02d46024075802a331c1db8074816b1d643868c090163143460640ad8bba037424d40ab821200640a7408b83662d0a022c109008a05d407540858eb60b9a036c035086610ec4868b4280ab01b402a8c03002a00d465a8c09199602f203ac1ad179101b62c9859b0b5e036c6068c0b00aa00d4514806d0a0230240648499009606cc058406d802a302c02a8c0308221cdc26f81730c9601b45d5405580ea301402a8015006a302c6658ad908160214219808b1812117407280ab1b26333c32385d3091217742808b43181a06cc40f81cb06b207d2055cc0500aa0b441df874081170054224843f168600846034085980a015400a83ef0796301c010808a80eb301402a80150212042c66d8bab17920edc6638c0b01b6173c00a840b0ab617746048449168501b66ab80ac80ab30146058075181212bc00a80351452101c25280b5021202ac2808c0d1996072c02a817301762b645a1866703e202140178021034a300c0c08c07021a01b205ac07518122eac05a80db99962b6205ac0150ab6331c056c3b709922f22055cc0b00ea302420384af002a1cdc26d817504da156c56c40a58476301a042c2e7007610ec042408b8a2a2d0a043c18909b901d62488c05181600542798449087e2d0c019cc0719962b64010c40b078e118c3ce85dc802b00d40b4803315b2302c0b78171038e2e0405d801519da07da00ac01914520054604803315b205bc6058171170202ec01a8169038e042404580a5034a021c2868c0d0a222f240108b43005e037445d85a918060804603807511b5029628683bc811707bc1ac8622810f0fe40d689d5033500ce21e8015181205a401980f3170100ce0b48119181605b45d58cb90a9e00840da810f0a9227542d5402180422b64605816f02e201545c0402182d21b2a00ac087180a117400a847d02d200d451480db09fe00840f780ad01161b5405580a502d200d404380db004207bc04580ab016a16c41d38a29002a02b46028283194a0a7c14e8bfd05ca00ca010c01502d21b2c0e380208117036c27f8087180a117400a847d02d200d451481df015a2b6436a80e501160296052898d0866013c2448c03059e191a045ca29006a05a400a808701b6077c0568ad901ca16c41d38c0508ba017c14f8ca517b60a6414e808a815b094c0568d3081b7021c602805f002a05a401a81f103e606dc0e281cb03920e9c5e48c0d180201ec06d8d3109160a0c31d8bfc81b7301401a8169010e07c40e38bab038a2f2403d81b7199a07cc384805f002a11f45148ad90daa05ac5c085150a5a10cc5fe81170ac2303a043c01503662e0404380da81172ff41568bf4810f05a4365801480ab012c0d9824106b23352010c16f15b1005600a80e3180605a401a8020804f10dc3f7402182de033456c40159686071c0b4808700aa059c01081e301c2301402f81c702d20f245c080370a922f240d3816701f600a400a802704f230040dd852b17ea0b04332808a84f3071c0b38021076604fc161408781c6300c0438b8102d200d406680db81b62b62043c30f038e01540718c03168605a401a8a2900a60334139810d010e301c13c81a503de051c1d9830d06b509e656c80e108fa18a42ec8d93180a1b5437e427395b200bc029847d14520f341e783cb0a0a301c60286d5102e3352086c053061e071c016832b058a0ecc00c83f9021a0844225418194520604117cc070afe3012036c087180a28a426380a3078610cc3d6405581c6300c0b48035019a038c601822f00322d0c070816914522b64130802f00da01542e58da1181605bc0b88b8119aa04340d286db026d08be0b48035019a2b64103c413181507a62008c0481c72d0c0718c0a83c7118422f8c0f004630320a6c3c10c55044e21d8272822300640a5408b80f208bc3f18283181e022c15f89e881d700640a640db82e2302a01ac0f7181200d41a940bd95b217fc2e48d4105ce301201ac0f1017a300c07b8c0915b200d460240bd81ee302405e845d180902f660580bd040e03c456c80db02de05c419c80bb1701036e05e8ad9040e0e6406280c10186167c5a185dd0b92355c06d8bab076e2f242ef837903c622f206dc2070672044424781e90c1902f610385850b0e0e6407b8c09018a030c05e8a29180203ac5a180f104f22b645fe82b11816036c0dd81bf17922eac60282870bba17246a080610dfa0efc60389d9022610cc1e1428782d205c42a48b81062a154206dcad9005e01e41cc80db0eb9081e1d28c0b01ee30241038c03050e038e0718c04850f0f5405e80c50752030c13c8bfd01e22b641cc855f05060a2c1438bdb0b7e2fd2103c3d5017a03141d480c304f22ff40788ad907320f8c103855e87cb116c60343e387aa02f406283a9018609e40788ad9181603dc6048a2902de05c45c08109098a0e0405183c318090f561d480f7181210cc21b843b180e1eb460143d18c8e364c3ac43c397fa2f6c01987db09ed0f066a082e6875303dc6048353981a0d4c2808c0a840f0a0c145828717b62fd402a820686a730340758b4301e20ea41a98c06875303c456c802f01ee302422f839907f603dc60480c50866) (ReplayFast.packedGroup 6 0x105a011c1cb006a000c5fa8021170203f40d2802317920dbc0198c0103ce075a011c1a500422e0404181af00462d0c5fe803701be0232019c1cb006a000c5fa8021170203f400a838306de0dac1d78c00805f30140068c07078e118c5d5800100520b2400d85f314fe0b542a98c0e8057119c0198c08803f0dec28e401b801a301c6028bab00020f1c231801100422e0407e805f00fe00540ac801b076e18fc1978c0d1792300412b8bdb007a007c16a864104b207fc1848bf4803f00d4041842d001a007a014c021170203f40068c07078e118c00a80350c6618dc53f8cc705aa056400d83b70c7e0cbc6068bc91802020c216801f86121952008cbab180a003460380211702005456c8031003e004437e401f95b200ec60240118c6e333c66385d30286007a000cbab000230242198035099e143424e4001886600845c080fd001a301c60283c700be01fc00a8035086e10d45a18c03009e0ba420f808f034a2f240dc802901ce2ff414a829b18162fd45ed800103fe0042014c1b900422e0407e8c05001a301c01485f31ade351c1c781910556138460681cb0b3e11e460782b305722ff414a8bf4805306e40108b81002a007a013c083006a0aac06c8473181e0afc15c82c7180100360068b43005e010c6058021170200d46028027014210cc2218445181200ac6014027807e30346058c0500422e040148bc901fe00345a18015034a009c02a8c02805f00fc6068029179200345a18c0b082a2b6402c8c09180a102c03081a5005d01860108b81002a03bc60184b1010e1c3201fc9eb001a2d0c2228c03088630242198c0b00422e04602802b829a146a014c02b181a00fc0d28028807f01846048c0b001a2d0c0158c0d08ea1aa460180211702005401f8bab01fa108c2f58d410eb2301201fc00d168600ac60681af0c2900ae0068b43035e00ac0068b43082a01846048059181600845c08253088a300c26184b1081a1dba015c00d168610540308c0900b2302c280845f00422e0400a81a504a610cc2228c030962103401584890faa191a015c0611812302c0068b43034a105402c8253088a300c2068021170200fc2198d310a02117c0c280150152029c0738bfd00d20a543218bab17ea2f6c0ff802b067613aa02ccad901ca0162030c035001a2d0c221846f0dd600340d78b42801b302c0108b8100d62b6406e80611792069c177800d0852300a030c06b15b200546058c05081617742e7826d00422e0403084290d8a300a030c41500d601846068ad9181630142058475001a069430a8cc300da2eaa035cc0b180a022460184291812101c0354089980a302c0428bab00422e04201807500d6328c6064085981600845c08015006a05e40c380491806130c2ae40758a4e3324386406b980a302c0108b81002a302400681a5034e2f240348bab00da13c4606850100d501b600a84ff00d63034014c48d005232fa035c35d0c96137a034c615197a176c65c406195b2037402ccc0718160164604850115b2104c00a8021170200c40f6405998162b6401a846f00b2124c0108b810062005401a8a290866110c21f84411686300c208806b015a172c0d281a71b422f242d984f5076a2ff460082cd0b46303a02cc4ff181600845c08ad90062005403485cf04da016430e8c0280b300d424a404583860162006c04515b200845c08085001a01d460480e1006e005403485c90b9635046d08629180e01b40308c04810b01d46048021170200dc0448015181602141e5808b008a2b6405685dd05ee10cc2e5828319ea04ac09484af063e0414395842107e9011603a8045010b302c60480850117101c602408580422e0401b822f181101d66048c0303d23024601801500422e04605842b0bb20a0407084b108460034089406d806a125436a40558042175c2f24045879600d4024818702f232fc2674033880e302a017c021170203fc00a84291806009e38689e1084500866028021004e13ca010c021005e2d0c01980ab175500ce0a98033006a00840178b43013e150c0138c0300aa005451484cf09f61c442858bc9010a3022017c055005e3024022839e806700d4010890d168600bc60480550066143419b4045805e302460580271806100c0108055002a052456c85dd0b92350438680b08067302c0138c030806015427f8015086216e431b402f9816009c60184030042015427f845d00da03841e88488804f302c0108015180a009c60480ef168600cc01384291811009e6028c0b0042005401a8407004e00bc32385bd008a301c0458b430bba01d456c408b888a2432017cc051816101c02a84ff002a022c56c802f168618c42ee408b804e008403ac17d02210116605840710b9009e6028c0b080e1174010805509fe00d402283cb02a2301c2cc8b4301c2009a022c4bb095e3014605840708ba015427f801509b6192c1498d410c8e1bf460384c708ea2764354843316860384244402f804203bc6048035121a302c02a84ff01ca104c01740218042022a01dc40b181500be219844507ca1222010c04515b200bc01d8c03034a015400a81ad179201d45d580bb0042302413986d5015a10cc21b80a4804300542148c0b180e00846024075802a06e403a850d181a0edc2f98d470fc213842148c0680eb040c0dc8015069e302456c80150b92081c2ee40458076)))) (q (q (ReplayFast.packedGroup 6 0x16ec2ac8b4704922d6200dc04d00d2007c00e81f90035007600f888f0182035465783cb005d006e0268069003e223c03d807900fa006c59981b5013604d400e85e70176225a00ec07b00f2265459a83d302fe0c7200dc069009a006c1bd865b0c2e022c1a3401b803a06640268069003e223c00d82d90a8a08b402980490636130423b832d06d201e43a3867d16bd006e2ca801f087e006c32d837d0d2a1b8a00fc88f00fe01e403e8453169a0a1413b8275003e361c5b08b7319520212034c04d00fe01e4043806f00d20d5c5ac4069809a01e403f806f00fa2d3413b8285003e2d840cb808d09da13f4035847100d22dbc24186ad071a1a3a046c06f00fe01e4026811b16b1022e03c807d06ae2d22043c06f010d022603c807d16a22d3c2d18b4a810f0c74026807900fe0a1403e8b4d06f62d840cb807900fe01f45a68df509fa2dcc042c5a316e101be324847500dd020e353807b00fa0dd4005408180f601f41ba406b80f61ae436884190d8d013603f807d00d60274034804d0b6e1b3203ac2ed112e134411e80d5022901be3ca823a80d71b4429f86d280d301fc03e837e80a301ac034805080db216c4628cf680d301fc03c807d0b2a111c03689b100d226f2036c4470166165404e806d003e08c400480d70c9101b622385ed00fe01f44f18a450a720744525406b80f201f4028844704a20c2c4d8405180320142034c8c505b9014619a88a8809b01ec03f85c28047153401140438bae003408e402f813a032416c402d99c2003425287a4803703e42488543019100361ff85d7094a087c279801b0032009400685970afa164c01683e9013a1e142f7402d894a26bc028400d86aa006c27983810d12175c252821f003200940998cdf087a164c01689c90b36082c108820f06560a8c15386d9058a00340b2844a804b189c0a3401b86c6160400d8c9f02ad006e252801b0a1e131a00dc59b0036127c04083bb00d9006e2cd8317062a0c342c0802507fe00bc27a804300361c24305804c8087129425f859b0b0200bc27a81d9062a12940d982a5049a035c27e83bc805f0ffc037859b062a07cc0178043036601a406981650392182c11c834280870ffc0f9806f0b360c54252824500d6010c047806983ee0d1c0618068805f0c5c1ff81f30b360c542c084a5005d01be2cd8317062a160425283b907fe09540f9802f85520dcc28a802f00d501b609c894680d711441b089c6805b272401640698c160a92008c12700221d9c092876280c3017c0a540238cae169a002c0230009017e252831080b304942bc405580322072017c02f035e1aba027c04f00160154277871880ab0bc4391404f8e3a015400c802b0096013c10c86630a5204641eb83df09861c5a02ac04b0e2a1c844cd871c809f013c2d682650a8610f4454867919be097c2fd817a809f012c374865f009e0f5c27986e4809f0f7c32f86e880971cf402585af06ca1cec02b858b060d012e025858b0e75012e01d872500ae2774380854b0b4e27d41c3838b04c617d4389402f838a00ba021c1c901d100fe0e7835e807b04944c5403b807a219401d8ced11c900f6197803d09da087401d88e506b2202c490836713e21ce201ec03d007623941ac880b0ee21914146403d807a24a401d81e711c900f601e813b116100f627f803b11ca16bc02b841b046a140c01e8157124100f626a828c807700ec4328057115624ba01dc03d00ae00ec18a81a104c624c44e7892e807b1424458403b870e062a01bc88d071a2422019c831074600cc41585190a960bec33085430262205201ac5e9074500ce41883a3105a20ac05b87808063346c2b384350a45002e01980190fe6233c01880370e36002c3cc8219006900de1b380308017150c0b48035042a0bcc1488097013a002a01ac60711a500c646888af119e00d40198019114600c446a88d10a9a26cc3cc854306aa1a5c25285930bae0ffc09681510c4e165c0a0809d0146084c15340358d16000a019c8af1172235424089a111a100c646788af11a200643f988450cbe0f5c1ef80031332130a017c1af07b100ae37986fb005e1bdc242802a805f16b433c86ef0df21bec66f88ab0de100ae0e686f880530a840d440278dea178c3814023989e312c2058af6804305440a2401b825e0baa00ac0190fd90046090811f0fc90036025810b0362051a005c1c903e1000e00588f300062552005c957003220641d3895b12aa23cc0068877048622fc18a800a801b27e410d82170432197c28b86bf0d82163c05c864d078a040412c8619001a074c45f400d85b60dac34f89cf12b1002e30189588007255c4ad800b00061efa005c019101e2062001c9570a9a162c3b08290800330140008085180a2b6401d8021170200c40068c07180a00540374001802200040108b81175603f40068c07180a0f1c231805f00fe00a437e801b0be629fc6d0829705aa000c60684e11792002c0d281af168600dc04680df0122093c5fe828303f609a44e18bf4801707140e08021170203f40068c0708c601fc00a8d37181601d42038c0318120974077802717fa18245a14003980a003460383c708c62eac00080290592006c2f98a7f05aa147c2fc800b1b42351c37e8035039600bc0018bf5004600ac0198c01007a2f240ce89930d0100f61d38547048e163c29a403388f2) (q (ReplayFast.packedGroup 6 0xb600c801d10520e342c68034803b196401680470cea01244b580410016008c670801d12a501260168047008201241d682df13f2085433a8023009e016c2918575129e26444b4405b80160f5c1ee83df127612d43de404f8a9a197c1ef805a809333840054047805a22244428047110215343288022808f0784005402d805a27ec020c659009100b60278041008e002c016865900920174001812500b20c9c1f082150ba224f2024c04911050176023800b005a017413f895280bb1cbc027404b89b2008a023c041001614240338796808301043e485ad0f961f3c011854d00161974329838b0f7201c43cb404183ca16b400583a70046012c0238c9f00e206f41ce8040808f008c0258023008e0e34444886d0632221a023c5ad02ae011c32e86591109012e025896f127e0c644b8404f8e9e0eac284838d009e1c1425e874c8097002c2d6820d04ca231a024c0490a12231a024c31512de180c4b6400b80d2012c024800b0cea017444485ad056a008c44281db00c21e2a034c04b0092002c33a805d111216b416f878b1106008c442855700c3090c43682651085017632c804b99be006402587fa8093337c024872700ba1964382404d87be008a024c0230016337c024876d0ee610f41aa877711561da2024c0490bae002c2d6801902d219e4030404b99be2404352800b0b5a19e448288ff10a6252c0254049809a047c00c8169029601a426b8b9906aa0c8c17f804880d3013400585ad0cf2191443a404d8032017402687e680bb0794005404d99be0064036400b809a002c4668cdf0a122412005ccdf009a006400588a10eda1fec180819f0c5e04642eb806a8017002c02bc3ab00461214283400b99be0134005850911f9013602b805d009a337c00c806900db19643fd406999be0bfc32c864d0c5e04642eb806880bb015c0268cdf00321f9c4298889110e0ad41d583ad0f160e1c16b802904c6273c44240298342068c17e818500520c8202bc04d0ed2337c32c876c809b017402b804d070e1dd42a585a70b161dca02bc04d19be015c037806d0f4601741c3890319be152c2d385730c5e0034035405d862a0172037ccdf00321fec036c31507560e1c02ec1eb107e0d5419f405799be006402b82b50ff5015e66f89fb056a23fa026c019105201343e789fb12e1013601183550506337c4b5831512ea25dc0aa855303e61ac425481d500ee05a40af859f18da01cc5af847f018e2c12024c6dd1105011e4a0897502ee254a01ec40d004500c62a98030807725fc2a58980806315344c140238076015c01e8023006227ec3d986b5126900f600c880d0047337c02b867d0046098c192803d10ce22ac4734023804619f402b8031007617c446e8568807b015c01e88e7048622d418a867d0b16169c1c3867d0b160d5401d8229067900f633e8057065e162c28f853d0b4a169c15b81c300760c1430389a10ad201741338d1d00dd008e01d80470ce6008c32c8057007a15342b4865d05b60b8c03683911a3a0122023c03b101e008c00c877d136a015a011c0470b5e162c1b2802300ad012e2a6858b0b4e159c2d281c3060a15a415d804c808f1e7c01d8019101e1fda01ec5170a9a162c29984690ef500c602b80190062337c01e87f70a860ad43be4031807a201c1d18031007500f601d803d19be011c02b803d056a1ed402589dd0f0d012e01e82b50f6a152c1aa87b30b16090c03a8792808f27ec3cf403d8a86015c01e8047123a24ac13788ac808f146401e80570a86152c02589171a36246c023856309de1bb2025c0570063152c28c8030807b079402b854319be00f442f891d13ba237a01ec03d06d20db201ec04b19be01ec01e807d0cb215c203eccdf0cb20164035403d807a218203dc5430b36055a03cc31d024501de35884a90af607d413e839b03d501ae03588f680eb1d84181406f81ce117c024406b80d62382036c58b0a9a145c2f883850a6901ae47d854d00d6016c47d406b83ca01a647d885111c223dc47a80690b5a01ac2a6865311d609943d0801912961fe2035c8f711f604f432e406991c223ec001827b11ed016e32880028037006c02d4051803602fa026c01b0f1d012600d82f88087006c170403f8956133200fc80907ba0a2200ec4d30db9006e2da8cdf003619ac00e8669051e19b200ec01d00f601fc36485a109d21b0c2768042803b01fc03e853f0689006e66f80510036019c00f801d00fe01e401f8355035e2d6201fc07b00fe0d545eb401f803a006c03f807900fa0e7400f803f0ce21a0c1c68c2716c21a8416f8c39058203b201fc081003f01ec3488d910d09007600d8019003e007433883770cdd007e34883770cf5007600e84ed003e0ad4350401f884a162c2dd401d803e06bc00f803f00f201f400e8b4b073a073c04581151692064c265401d809a0074024404d871a357a024c68507161a0a00ec07900fa007201fc06d003f006c00f82050406035c425401f80f601f45e783e7092e2f2c03d807d010614045e6401d86aa2d2200dc01b009a007c14282ed003a133a00fc01d0036013400f803f00ee088403e807907ce26c403a403f809a0f9c03c807d1362006c02486ab007e196c15e4049809a0074044401f803637e400f85c100da0074026807b00f2236200fc01b10b500760e5804d03f213f403c807f08f2) (ReplayFast.packedGroup 6 0x200bc5910001004e12d8000801f0954000400b84920002004c3690001001e1aa8000800b09943c640039342197c23e83d70059000600180d7000210f4002803b001a000c000843d0cf2166c06b80050012001c045859700160c54217816080170004001843d01ae003c651808b01361712003c09f018a001c017800f194611bc06480990d32002a004c00301ae000421e8005001a12441f6800f000f001c01e805b15f1001e62c806d160100161258091008500060aa800107ae000c21e809f01460034002846f09221a340098067000e024c02e8c7c800f004c033809319010016000800d0046003a000c43d00360004058800f1946314c01c80068003000c0518001000a02cc00740058006035c0068017046e0fb421e80a308e611240028091007e08fa000c00301ae003400b8237000210f400d80d5003a003c65180090072032c2c380af04c20b5c018838d00d6013c01b865f010500c62b6803080730244267401d801a01dc02d8afb1996095c048823f077e2ecc5ca805117c5006e001843d011605a4051800d01ae31646278017046e000415d801b02f22c0400e8047001d007600683ed00061164651844918de01145ae401b94ce00345db815b03fa2f9c31080ae8007000c21e8778800f01740378af88007001c0018169001e00ec078817904ba095c125800100362f9c5db81fd007218b40ad859b003a313a00dc00f087a0db40aa80770076092c000825704ba000c0be817901e2001c0b4801d01660aec0598bb318ca2e546188331037e118400d401d810e187c05682a300cd001e00180190cf219d42cd8779001e00ec078809102fa097412b824b06860ccc1c3861f082e12fc15183ab00d6001c01e804f04d6020a003c56509ca014a001c00d087a164c3bc859b003a003c00386270006092c01dc03b008f2c040398c608077016c03b8afa800702ac0218049012e024402582610092020401d8003012a0e22021c34106860c5404d403b8102012c048804904c22c0404a806d0075001e21e8779001e02ac04080a9001a011c0038237008602ec04e4047807a000c02387530cbe1d42023c061009e1d2a021c04700ca02040d28043189e023c05380610e1d010e0008c4f17b231c45db8065057606ec081846102ba010c1b580790141011e0468046811f07140d6808f0c71006e073801a8167312c03b8c4e800f005c0168257005a097c007824b02aa008c00380b180ee314a011c155004600f40098c94812f003407b80f1002e00b2049c093009a025a056ccdf0455012666f80488157337c2ea403799be00da054ccdf0695029e66f8348814b337c11240a399be04fa050ccdf04e1027e66f84a8813b337c1d8409b99be36f204bccdf1091024e66f813c8123337c2a7408f99be1ec2046ccdf0c19022e66f831c80d7337c035408999be23c2043ccdf0739021666f89108107337c483408199be07ca03fccdf0e6101f666f880080f7337c402407599be1ffa031ccdf0e59017e66f885880af337c42b405399be1ea2025ccdf01ea0122023ccdf0a5d00d666f86130125004600887648063226432f88948043013432f401380620134194400f98d600d462f806f00ba2bfc62b825d1866003c125825707e200045f28c670042004c62682d3059631b461185370a62063a010ccdf18d601bc57f803500420cbc0bc861b05e90086635806f15fe09746198001006a0e143078cc7004205e40be8bb502b22e5a009c3c702f205f45da8051172d003e635806f15fe09745ad8c3304ae2f94125800103fa003c00989ba806b31ac62f806f00ba2bfc62b86cb019a09745ad824b04ae0774619800117ca018c6364029993e01ea010c00d087a31ac001c0690096000a008c021002221e41aa843d12c2000c03089b912bd0086008896119be01ac1c6865d12b9004600c8021000610f41aa8cdf00d6004432c87e48023337c010800300d600e44fd8659002221ec43f85e10a2e26840d580d10ac5009666f806b0cb221ec023886a8043006466f806b004a1964010402589fe009466f806b0a120eac4618387062a0d542e681f2804b337c02b806a8043337c035887f0fca0ad428483ab0f120eb4420838705ae00a413189ff10f9002e0058035044e01d46318bd509c23172006c5d7001a017c25289fc801b00641ff800d03ca007666f89c8801b00342cb8678801b175c27983ff004a1294006805302660794033807d19be00741aa8155006231c403f83e90042127c067823302ca0d6c27383a1058a0c4a03fc49118da01dc632407d8b8e145c28c85d7023200341d186630fb101ee0b181828013165421482230011008e200802280f3121c0114077880e008a03ac405004501ce204802280df102c011406d881e008a034c4d700450186242802280bb100c011405b8826008a027c4d3004501262ea8078804b014c01240478aae008a01dc3ed18b100c6018803a80830f6c011403598b631542708bd2805b041c011401d932e04da005ccdf003a24140118cdf003a23fc01a802d10a616340058481090a23b447e85ad00e222841c985e9120500d666f801d120a337c00e89a1120100b666f801d06aa24144808023087a09ec47e401d803200744118019003a20a4016854d104900b600e88250b1608a400e802d0fce20a41aa865d003a0e1c1c583970fe1))) (q (q (ReplayFast.packedGroup 4 0x140018014800b003400180010022065400b80070012002c01387490432197c01486e48007000c002800d00d6001c012800e800b00442bb800a80070004001800b0036005c00e89b3000e090c4378005108d0076006800700d627c402b4011802201a4009801100d2005600380090042029432e4013800e002400e870e80230034003806b002221fc194886e802300340358001000e000c007c8ab10f1002e007800d0016002401580691036208432f803d1341003e006800b00aa0024034802a8017008c0088007002600d40438c3b0016003c3c182df1071003e0088007006a007a005c011000e00d400580871822003c5f581fd002630ec1578001161a0a0c1ca86051a9a063400d815519010046003802300221fa441a88ab106500460038011005a20e400a801f803633ea008c00d002e013400f8071002100b6006800f0016004c0008023002e00b41f6807109660042016cc3d1626304c5f782df055e07f41ca86051a9a197c0c64023804600cc2d6807b00fa26841a6877a8047003403a806b009a00340358009005613542598074803b196403f4015802a0e3403d401b800e006c2a9854d1135006e00d85530411006e32c801d00361534026802d00d2008a016c4b9024a008e004807e803b0034035401b8cb21534042400184be) (ReplayFast.packedGroup 2 0x2c33c800900be27c40314001801a001c0058017000200440ca8003000a225443f8517009a193c1b88873193e1e42002c003000200440ca80170016001400780851296327c0294005801a002c00280030022004c4b08949024a010425c4013801a000c28b800f00d6193c044400f803621ba002c0130007)) (q (ReplayFast.packedGroup 1 0xc003865900090026003800900160004006875713e22242006c00900160004026800d00b21c2a006c65900050016006887a8007003400b806b0002) (ReplayFast.packedGroup 0 0xc80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24266 : (runProg 6 (evenMask 217) (s24266,get4 s24266 0) p24266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h99 h107 h108 h109 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s24266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5347 u115 115),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z6256 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z7588 u28 28),Z1819,Z1819⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5481 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R Z6632 u99 99),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2042,(R Z7793 u108 108),Z2042,Z2042⟩,(R Z4303 u120 120)⟩,⟨⟨(R u1 Z396 1),(R (R Z5627 u109 109) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R (R Z6844 u28 28) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2459,(R Z4801 u100 100)⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1496 u94 94),(R Z7097 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 Z2960 121),Z5201⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5379 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z6384,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,(R Z7639 u108 108),Z1894,Z1894⟩,Z3546⟩,⟨⟨Z295,(R Z5513 u109 109),Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z6724 u99 99),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 Z2100 57),(R Z4411 u120 120)⟩,⟨⟨Z453,(R (R Z5666 u100 100) u114 114),Z453,Z453⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6870 u108 108),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z4822 u117 117)⟩,⟨⟨(R Z650 u109 109),Z6012,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1603 u127 127),(R Z7155 u99 99),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u63 Z3230 63),Z5237⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5421,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z6464,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1953,(R (R Z7714 u99 99) u108 108),Z1953,Z1953⟩,Z3665⟩,⟨⟨(R u71 Z320 71),(R Z5545 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z6754 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2187 u110 110) u122 122),Z4563⟩,⟨⟨Z484,(R (R Z5729 u109 109) u120 120),Z484,Z484⟩,⟨(R Z1391 u123 123),Z6959,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4849⟩,⟨⟨(R u7 Z723 7),(R Z6088 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z7283 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3324,(R Z5271 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5444 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z6544 u28 28) u99 99),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3868⟩,⟨⟨(R u7 Z338 7),(R Z5588 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z6817,Z1198,Z1198⟩,Z2310,Z4736⟩,⟨⟨(R u107 Z529 107),(R (R Z5776 u114 114) u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u124 Z1436 124),Z7003,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4929 u109 109)⟩,⟨⟨(R u80 Z797 80),Z6184,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1729,(R Z7515 u99 99),Z1729,Z1729⟩,Z3384,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5353 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z6272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z7592 u28 28),Z1825,Z1825⟩,Z3498⟩,⟨⟨Z247,(R (R Z5485 u109 109) u120 120),Z247,Z247⟩,⟨Z1082,(R Z6652 u99 99),Z1082,Z1082⟩,⟨Z2052,(R Z7808 u108 108),Z2052,Z2052⟩,(R Z4354 u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z5633 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z6849 u99 99),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z4807 u114 114)⟩,⟨⟨Z606,Z5960,Z606,Z606⟩,⟨Z1554,(R Z7114 u108 108),Z1554,Z1554⟩,(R (R (R u121 Z2964 121) u122 122) u123 123),Z5212⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5394 u109 109) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z6412 u28 28),Z917,Z917⟩,⟨(R Z1919 u109 109),Z7659,(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3613⟩,⟨⟨(R u7 Z303 7),(R Z5517 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1128 u94 94),Z6735,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2119 121),(R Z4455 u117 117)⟩,⟨⟨Z461,(R (R Z5687 u100 100) u114 114),Z461,Z461⟩,⟨(R (R Z1336 u94 94) u122 122),Z6884,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4831⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z6036,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7208 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5426 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6480 u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1963,(R Z7733 u28 28),Z1963,Z1963⟩,Z3696⟩,⟨⟨(R u71 Z325 71),(R (R Z5561 u109 109) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z6759,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z488,(R (R Z5740 u114 114) u120 120),Z488,Z488⟩,⟨(R u84 Z1422 84),(R Z6972 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2826,(R Z4862 u114 114)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6120,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1674 1),(R Z7322 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3351,(R (R Z5286 u109 109) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5451 u100 100) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1030,(R Z6560 u28 28),Z1030,Z1030⟩,⟨(R u7 Z1995 7),(R (R Z7755 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z4055⟩,⟨⟨(R u71 Z361 71),(R (R Z5595 u100 100) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z6824,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4779 u115 115)⟩,⟨⟨Z546,(R (R Z5818 u109 109) u115 115),Z546,Z546⟩,⟨(R u124 (R u84 Z1440 84) 124),(R (R Z7018 u99 99) u108 108),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4958 u109 109)⟩,⟨⟨(R u80 Z801 80),Z6200,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1743,(R Z7532 u99 99),Z1743,Z1743⟩,Z3390,(R Z5321 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5360 u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z6352,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z7601 u108 108),Z1833,Z1833⟩,Z3505⟩,⟨⟨Z272,(R (R Z5494 u114 114) u115 115),Z272,Z272⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6672,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7826 u99 99),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z4371⟩,⟨⟨(R u65 Z427 65),(R (R Z5640 u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z6858,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u80 Z2500 80),Z4813⟩,⟨⟨Z621,Z5980,Z621,Z621⟩,⟨(R u63 Z1563 63),(R Z7124 u108 108),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u124 (R u116 Z3115 116) 124),(R Z5219 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5400 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z6428,Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z7690 u28 28) u99 99),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3642⟩,⟨⟨(R u7 Z309 7),(R (R Z5526 u100 100) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z6741 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2151,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z472,(R (R (R Z5694 u100 100) u114 114) u117 117),Z472,Z472⟩,⟨Z1358,(R Z6913 u108 108),Z1358,Z1358⟩,Z2632,(R Z4835 u120 120)⟩,⟨⟨Z683,Z6056,Z683,Z683⟩,⟨(R u80 Z1638 80),(R Z7244 u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u126 Z3306 126),(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5433,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6500,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1972 u110 110),(R Z7740 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3732⟩,⟨⟨(R u71 Z329 71),(R Z5567 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z6772 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z4659 u117 117)⟩,⟨⟨Z492,(R (R Z5764 u109 109) u117 117),Z492,Z492⟩,⟨(R u124 Z1427 124),Z6981,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u63 Z2833 63),(R Z4883 u114 114)⟩,⟨⟨(R u71 Z746 71),Z6136,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z7346 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3357,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5460 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1047,Z6584,Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R (R Z7765 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z4199⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5605 u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1213 84),Z6833,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u63 Z2409 63),Z4786⟩,⟨⟨Z561,(R (R (R Z5825 u109 109) u114 114) u120 120),Z561,Z561⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7024,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u57 Z2940 57),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨(R u80 Z806 80),Z6216,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7547 u99 99),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3422,(R Z5332 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z6368,Z882,Z882⟩,⟨Z1879,(R (R Z7614 u99 99) u108 108),Z1879,Z1879⟩,Z3521⟩,⟨⟨Z291,(R (R Z5500 u115 115) u120 120),Z291,Z291⟩,⟨Z1112,(R Z6700 u108 108),Z1112,Z1112⟩,(R (R Z2081 u100 100) u120 120),(R Z4405 u117 117)⟩,⟨⟨Z440,(R (R Z5657 u100 100) u114 114),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z6865 u99 99) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2512 57),(R Z4818 u109 109)⟩,⟨⟨Z631,Z5996,Z631,Z631⟩,⟨Z1580,(R (R Z7133 u28 28) u108 108),Z1580,Z1580⟩,(R u126 Z3197 126),Z5228⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5409 u115 115) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z6448,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,Z7699,Z1931,Z1931⟩,Z3649⟩,⟨⟨(R u7 Z316 7),Z5535,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z6745,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4527⟩,⟨⟨Z479,(R (R (R Z5702 u100 100) u117 117) u120 120),Z479,Z479⟩,⟨Z1379,Z6926,Z1379,Z1379⟩,Z2738,(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u7 Z716 7),Z6072,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1651 80),(R Z7268 u108 108),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z3320,(R Z5260 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5438 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R Z6520 u108 108),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1977,(R (R Z7744 u28 28) u108 108),Z1977,Z1977⟩,Z3821⟩,⟨⟨(R u71 Z333 71),(R (R Z5577 u115 115) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,(R Z6808 u28 28),Z1184,Z1184⟩,Z2260,(R (R Z4681 u114 114) u120 120)⟩,⟨⟨(R Z517 u43 43),(R Z5770 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1431 84),(R Z6995 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2848,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R u80 Z787 80),Z6160,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1718,(R (R Z7358 u28 28) u108 108),Z1718,Z1718⟩,Z3375,(R (R Z5303 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5467 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z6612,Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z7777 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z370 71),(R Z5613 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z6840 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2432 107),(R Z4794 u115 115)⟩,⟨⟨(R u80 Z577 80),(R (R Z5839 u114 114) u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,Z7042,Z1485,Z1485⟩,(R u57 Z2947 57),(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R u80 Z810 80),Z6240,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1787 u43 43),Z7572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3428,Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5348 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z6260,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,(R Z7589 u28 28),Z1820,Z1820⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5482 u109 109) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z6636 u99 99),Z1076,Z1076⟩,⟨Z2044,(R Z7798 u99 99),Z2044,Z2044⟩,Z4315⟩,⟨⟨(R u1 Z398 1),(R (R Z5628 u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z6845 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4803⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5857 u114 114) u117 117) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1497 u94 94),Z7101,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 Z2961 121),(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5391 u109 109) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z6400,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1895,(R Z7647 u28 28),Z1895,Z1895⟩,Z3547⟩,⟨⟨Z296,Z5514,Z296,Z296⟩,⟨(R Z1124 u94 94),Z6725,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u57 Z2102 57),(R Z4422 u100 100)⟩,⟨⟨Z454,(R (R Z5667 u100 100) u115 115),Z454,Z454⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6873,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4823 u120 120)⟩,⟨⟨(R Z651 u109 109),(R Z6016 u108 108),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1604 u127 127),(R Z7157 u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 Z3231 63),(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5423 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R Z6468 u99 99),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,(R Z7719 u108 108),Z1954,Z1954⟩,Z3668⟩,⟨⟨(R u71 Z321 71),(R Z5548 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z6756,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4575 u117 117)⟩,⟨⟨Z485,(R Z5732 u114 114),Z485,Z485⟩,⟨(R Z1392 u123 123),(R Z6961 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u126 Z2818 126),Z4852⟩,⟨⟨(R u7 Z725 7),Z6092,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z7287 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3325,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5446 u100 100) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z6548 u28 28),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z7751 u28 28) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3982⟩,⟨⟨(R u7 Z340 7),(R (R Z5590 u100 100) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,Z6818,Z1202,Z1202⟩,Z2313,(R Z4772 u100 100)⟩,⟨⟨(R u107 Z535 107),(R (R Z5779 u115 115) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1437 84),Z7008,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),Z4937⟩,⟨⟨(R u80 Z798 80),Z6188,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1732,(R (R Z7524 u28 28) u99 99),Z1732,Z1732⟩,Z3385,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5357 u100 100) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z6276,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R (R Z7593 u28 28) u108 108),Z1827,Z1827⟩,Z3500⟩,⟨⟨Z268,(R Z5488 u114 114),Z268,Z268⟩,⟨Z1088,Z6656,Z1088,Z1088⟩,⟨Z2053,(R Z7812 u108 108),Z2053,Z2053⟩,(R Z4355 u117 117)⟩,⟨⟨(R u65 Z418 65),(R Z5634 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z6851,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2488,(R Z4808 u115 115)⟩,⟨⟨Z609,Z5964,Z609,Z609⟩,⟨(R u63 Z1557 63),Z7117,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 (R u57 Z3029 57) 63),(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5397 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z6416,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R Z7668 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3632⟩,⟨⟨(R u7 Z304 7),(R Z5518 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z6736,Z1129,Z1129⟩,(R u121 (R u107 Z2123 107) 121),(R Z4456 u117 117)⟩,⟨⟨Z462,(R (R Z5689 u100 100) u117 117),Z462,Z462⟩,⟨(R (R Z1337 u94 94) u122 122),Z6895,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2626,(R Z4832 u114 114)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z6040,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7217 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5427 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6484,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1966,(R (R Z7734 u28 28) u99 99),Z1966,Z1966⟩,Z3725⟩,⟨⟨(R u71 Z326 71),(R (R Z5562 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z6760 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z489,(R (R Z5743 u115 115) u117 117),Z489,Z489⟩,⟨Z1423,Z6973,Z1423,Z1423⟩,(R u63 Z2827 63),(R Z4865 u120 120)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6124,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),Z7338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3352,(R (R Z5287 u109 109) u115 115)⟩⟩,⟨⟨⟨Z163,Z5454,Z163,Z163⟩,⟨Z1032,(R Z6568 u28 28),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R (R Z7759 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z4071⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5598,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1206,(R Z6825 u108 108),Z1206,Z1206⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4780 u117 117)⟩,⟨⟨Z548,(R (R Z5820 u109 109) u120 120),Z548,Z548⟩,⟨Z1447,(R Z7019 u99 99),Z1447,Z1447⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4971 u109 109)⟩,⟨⟨(R u80 Z803 80),Z6204,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1756,(R Z7535 u108 108),Z1756,Z1756⟩,Z3412,(R Z5323 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z6356,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z7608 u108 108),Z1836,Z1836⟩,Z3506⟩,⟨⟨Z287,(R (R Z5495 u114 114) u117 117),Z287,Z287⟩,⟨Z1103,Z6680,Z1103,Z1103⟩,⟨(R Z2078 u100 100),(R (R Z7827 u99 99) u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z4390 u109 109)⟩,⟨⟨(R u65 Z430 65),(R (R Z5643 u115 115) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z6859 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2501 u108 108) u110 110),(R Z4814 u100 100)⟩,⟨⟨Z623,Z5984,Z623,Z623⟩,⟨(R u63 Z1566 63),Z7127,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u124 (R (R (R Z3120 u108 108) u122 122) u123 123) 124),(R Z5223 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5403 u114 114) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z6432,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R Z7692 u28 28),Z1924,Z1924⟩,Z3644⟩,⟨⟨(R u7 Z311 7),(R (R Z5527 u100 100) u115 115),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1139 7),Z6742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨Z473,(R (R (R Z5695 u100 100) u114 114) u120 120),Z473,Z473⟩,⟨Z1370,Z6920,Z1370,Z1370⟩,(R (R Z2634 u52 52) u179 179),(R Z4838 u100 100)⟩,⟨⟨(R u80 Z689 80),Z6060,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),(R (R Z7250 u28 28) u99 99),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z3317,(R (R Z5253 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5435 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z6508 u99 99),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u110 110),(R (R Z7741 u28 28) u99 99),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3755⟩,⟨⟨(R u71 Z330 71),(R Z5568 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z6799 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2253,(R Z4663 u120 120)⟩,⟨⟨Z493,(R (R Z5765 u109 109) u120 120),Z493,Z493⟩,⟨(R u84 Z1428 84),(R Z6985 u99 99),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u63 Z2836 63),(R Z4884 u115 115)⟩,⟨⟨(R u71 Z748 71),(R Z6144 u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z7354 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3359,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5461 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1049,Z6592,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z7769 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u71 Z367 71),Z5610,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),(R Z6835 u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u63 Z2415 63),(R Z4787 u100 100)⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7026,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u57 Z2941 57),(R (R Z5031 u109 109) u115 115)⟩,⟨⟨(R u80 Z807 80),(R Z6220 u108 108),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7557 u108 108),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3424,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5376 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z6372,Z884,Z884⟩,⟨Z1885,(R Z7619 u108 108),Z1885,Z1885⟩,Z3522⟩,⟨⟨Z292,(R (R Z5503 u117 117) u120 120),Z292,Z292⟩,⟨Z1114,Z6708,Z1114,Z1114⟩,(R (R Z2082 u100 100) u120 120),(R Z4406 u117 117)⟩,⟨⟨Z443,(R (R Z5658 u100 100) u115 115),Z443,Z443⟩,⟨(R u121 Z1279 121),(R Z6866 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2515 57),Z4819⟩,⟨⟨Z646,Z6000,Z646,Z646⟩,⟨Z1591,(R Z7148 u108 108),Z1591,Z1591⟩,(R u126 Z3201 126),(R Z5230 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5412 u117 117) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z6452,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,(R Z7701 u108 108),Z1937,Z1937⟩,Z3651⟩,⟨⟨(R u7 Z317 7),(R Z5537 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z6747,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2171,(R Z4539 u117 117)⟩,⟨⟨Z481,(R Z5709 u109 109),Z481,Z481⟩,⟨Z1384,Z6929,Z1384,Z1384⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨(R u7 Z719 7),(R Z6076 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1652 80),(R Z7273 u99 99),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z3321,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5439 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6524,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1981 7),(R Z7745 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3823⟩,⟨⟨Z334,(R (R Z5578 u115 115) u120 120),Z334,Z334⟩,⟨Z1191,(R Z6811 u99 99),Z1191,Z1191⟩,(R Z2264 u43 43),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R Z518 u43 43),(R Z5771 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u124 Z1433 124),(R Z6996 u28 28),(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R Z4894 u115 115) u117 117)⟩,⟨⟨(R u80 Z788 80),Z6168,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1723,(R Z7491 u28 28),Z1723,Z1723⟩,Z3378,(R (R Z5304 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5468 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z6616 u108 108),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2024 u99 99),(R (R Z7778 u99 99) u108 108),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z4263⟩,⟨⟨Z387,(R Z5614 u120 120),Z387,Z387⟩,⟨(R Z1232 u120 120),(R (R Z6841 u28 28) u99 99),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u107 Z2434 107),(R Z4796 u120 120)⟩,⟨⟨(R u80 Z578 80),(R (R Z5840 u114 114) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1487,(R Z7043 u28 28),Z1487,Z1487⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5048 u115 115) u120 120)⟩,⟨⟨Z811,Z6244,Z811,Z811⟩,⟨Z1788,(R Z7574 u108 108),Z1788,Z1788⟩,Z3430,(R Z5344 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5349 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z6264,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1822,(R (R Z7590 u28 28) u99 99),Z1822,Z1822⟩,Z3488⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5483 u109 109) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z6640 u99 99) u108 108),Z1077,Z1077⟩,⟨Z2047,(R (R Z7799 u99 99) u108 108),Z2047,Z2047⟩,Z4319⟩,⟨⟨(R u1 Z404 1),(R (R Z5629 u109 109) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R Z6847 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z4805 u109 109)⟩,⟨⟨Z599,(R (R (R Z5863 u115 115) u117 117) u120 120),Z599,Z599⟩,⟨(R Z1498 u94 94),Z7107,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 Z2962 121),(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5392 u109 109) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z6404,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1897,(R (R Z7648 u28 28) u108 108),Z1897,Z1897⟩,Z3550⟩,⟨⟨Z297,(R Z5515 u114 114),Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z6727 u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 (R u107 Z2112 107) 121),(R Z4437 u109 109)⟩,⟨⟨Z456,(R (R Z5669 u100 100) u120 120),Z456,Z456⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6874 u108 108),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4826 u100 100)⟩,⟨⟨Z652,Z6020,Z652,Z652⟩,⟨(R Z1605 u127 127),(R Z7159 u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6472,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1957,(R Z7723 u108 108),Z1957,Z1957⟩,Z3689⟩,⟨⟨(R u71 Z322 71),(R Z5559 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R Z6757 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2228 107),(R Z4577 u120 120)⟩,⟨⟨Z486,(R (R Z5738 u114 114) u115 115),Z486,Z486⟩,⟨(R Z1393 u123 123),(R Z6964 u99 99),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z4853 u114 114)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6100,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1668 1),(R Z7289 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z3326,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5448 u100 100) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z6552 u28 28),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R (R Z7753 u28 28) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R Z5592 u100 100) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R Z6822 u99 99),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4774⟩,⟨⟨(R u107 Z538 107),(R (R Z5780 u115 115) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z7016 u99 99),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,Z2888,Z4942⟩,⟨⟨(R u80 Z799 80),Z6192,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1734,(R Z7526 u28 28),Z1734,Z1734⟩,Z3386,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5358 u100 100) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z6284,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z7594 u28 28),Z1829,Z1829⟩,Z3501⟩,⟨⟨Z269,(R Z5489 u115 115),Z269,Z269⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6660 u108 108),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2054,(R (R Z7823 u99 99) u108 108),Z2054,Z2054⟩,(R Z4357 u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z5638 u114 114) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z6852 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u80 Z2489 80),(R Z4809 u117 117)⟩,⟨⟨Z615,Z5968,Z615,Z615⟩,⟨(R u63 Z1560 63),(R Z7118 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 (R u57 Z3031 57) 63),(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5398 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z6420,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z7669 u99 99) u108 108),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3633⟩,⟨⟨(R u7 Z305 7),(R (R Z5524 u100 100) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z6737,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u107 Z2125 107) 121),(R Z4459 u120 120)⟩,⟨⟨Z469,(R (R Z5690 u100 100) u120 120),Z469,Z469⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6897 u108 108),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2630,(R Z4833 u115 115)⟩,⟨⟨(R u80 Z679 80),Z6048,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7234 u108 108),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u126 (R u124 Z3302 124) 126),(R (R Z5250 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5431 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z6492,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1969,(R Z7736 u28 28),Z1969,Z1969⟩,Z3727⟩,⟨⟨(R u71 Z327 71),(R (R Z5563 u109 109) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z6763,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R Z4639 u109 109) u120 120)⟩,⟨⟨Z490,(R (R Z5747 u117 117) u120 120),Z490,Z490⟩,⟨(R u124 Z1424 124),Z6976,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u63 Z2830 63),(R (R Z4878 u109 109) u115 115)⟩,⟨⟨(R u71 Z742 71),Z6128,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z7339 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3353,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5456 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,(R Z6576 u99 99),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z7762 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z4111 u120 120)⟩,⟨⟨(R u71 Z363 71),(R Z5600 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z6828,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2401,(R Z4781 u120 120)⟩,⟨⟨Z550,(R (R (R Z5823 u109 109) u114 114) u115 115),Z550,Z550⟩,⟨Z1458,(R Z7021 u99 99),Z1458,Z1458⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4983 u109 109)⟩,⟨⟨(R u80 Z804 80),(R Z6208 u99 99),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7538,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3413,(R Z5324 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z6360,Z864,Z864⟩,⟨Z1871,(R Z7612 u99 99),Z1871,Z1871⟩,Z3517⟩,⟨⟨Z288,(R (R Z5496 u114 114) u120 120),Z288,Z288⟩,⟨Z1105,Z6688,Z1105,Z1105⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z7829 u99 99) u108 108),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u65 Z431 65),(R (R Z5647 u117 117) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R Z6863 u99 99),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2507,Z4815⟩,⟨⟨Z625,Z5988,Z625,Z625⟩,⟨(R u63 Z1569 63),(R (R Z7130 u28 28) u99 99),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u126 (R u121 Z3157 121) 126),Z5224⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5405 u114 114) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z6436 u108 108),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,(R (R Z7693 u28 28) u108 108),Z1925,Z1925⟩,Z3645⟩,⟨⟨(R u7 Z314 7),(R (R Z5528 u100 100) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6743,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z476,(R (R (R Z5698 u100 100) u115 115) u117 117),Z476,Z476⟩,⟨Z1372,(R Z6922 u28 28),Z1372,Z1372⟩,(R (R Z2635 u52 52) u179 179),(R Z4839 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6064 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u80 Z1642 80),(R Z7252 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z3318,(R (R Z5254 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5436,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6512,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1975 u110 110),(R Z7742 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3756⟩,⟨⟨(R u71 Z331 71),(R Z5569 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,Z6806,Z1177,Z1177⟩,Z2255,(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z514,(R Z5768 u114 114),Z514,Z514⟩,⟨(R u124 (R u84 Z1429 84) 124),Z6987,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,(R u63 Z2839 63),(R Z4886 u120 120)⟩,⟨⟨(R u71 Z749 71),Z6148,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),(R (R Z7355 u28 28) u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z3372,(R (R Z5299 u114 114) u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5465 u109 109),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1051,Z6600,Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z7771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z4236 u115 115)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5611 u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1220 84),Z6838,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u63 Z2417 63),Z4789⟩,⟨⟨Z574,(R (R (R Z5829 u109 109) u115 115) u120 120),Z574,Z574⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7033 u108 108),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u57 Z2945 57),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u80 Z808 80),Z6224,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1763 u114 114),(R Z7568 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3425,(R Z5336 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5377 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R Z6376 u99 99),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R Z7623 u108 108),Z1888,Z1888⟩,Z3524⟩,⟨⟨Z293,(R Z5509 u100 100),Z293,Z293⟩,⟨Z1118,Z6713,Z1118,Z1118⟩,Z2083,(R Z4407 u117 117)⟩,⟨⟨Z446,(R (R Z5659 u100 100) u117 117),Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z6868 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2516 57),(R Z4820 u114 114)⟩,⟨⟨(R Z647 u109 109),(R Z6004 u99 99),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1601 u127 127),(R Z7153 u99 99),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5419 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z6456 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7708 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3661⟩,⟨⟨(R u71 Z318 71),(R Z5538 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z6752,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4543 u120 120)⟩,⟨⟨Z482,(R Z5725 u109 109),Z482,Z482⟩,⟨(R Z1389 u123 123),Z6931,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u7 Z720 7),Z6080,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),(R (R Z7274 u99 99) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z3322,(R Z5269 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5440 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6532,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1984 7),(R (R Z7748 u28 28) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3854⟩,⟨⟨(R u7 Z335 7),(R (R Z5581 u117 117) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,Z6812,Z1196,Z1196⟩,(R (R Z2266 u43 43) u60 60),(R (R Z4695 u115 115) u117 117)⟩,⟨⟨(R Z519 u43 43),(R (R Z5774 u114 114) u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1434 84),(R (R Z6997 u28 28) u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R Z4895 u115 115) u120 120)⟩,⟨⟨(R u80 Z791 80),Z6172,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1724,(R Z7494 u99 99),Z1724,Z1724⟩,Z3380,(R (R Z5307 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5469 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),Z6620,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2030,(R Z7781 u99 99),Z2030,Z2030⟩,(R Z4266 u100 100)⟩,⟨⟨(R u1 Z389 1),(R Z5625 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z6842 u28 28),Z1235,Z1235⟩,(R (R Z2451 u109 109) u127 127),Z4799⟩,⟨⟨(R u80 Z583 80),(R (R Z5847 u117 117) u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1490,Z7047,Z1490,Z1490⟩,(R u121 Z2958 121),(R Z5196 u100 100)⟩,⟨⟨(R u1 Z814 1),Z6248,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),(R Z7578 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3443,Z5345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5352 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z6268 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z7591 u28 28),Z1823,Z1823⟩,Z3489⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5484 u109 109) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z6644 u99 99),Z1079,Z1079⟩,⟨Z2048,(R Z7800 u99 99),Z2048,Z2048⟩,(R Z4322 u100 100)⟩,⟨⟨(R u1 Z405 1),(R Z5632 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),Z6848,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z4806⟩,⟨⟨Z602,Z5956,Z602,Z602⟩,⟨Z1553,(R Z7111 u99 99),Z1553,Z1553⟩,(R u121 Z2963 121),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5393 u109 109) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z6408,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1918 u109 109) u117 117),Z7654,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,Z3611⟩,⟨⟨(R u7 Z302 7),(R Z5516 u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),Z6730,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2117 121),Z4443⟩,⟨⟨Z459,(R (R (R Z5684 u100 100) u109 109) u120 120),Z459,Z459⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6880 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4830 u109 109)⟩,⟨⟨Z657,Z6028,Z657,Z657⟩,⟨Z1606,(R Z7169 u108 108),Z1606,Z1606⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5425 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z6476,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1962,(R Z7729 u108 108),Z1962,Z1962⟩,Z3691⟩,⟨⟨(R u71 Z324 71),(R (R Z5560 u109 109) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z6758,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R Z4623 u109 109)⟩,⟨⟨Z487,(R (R Z5739 u114 114) u117 117),Z487,Z487⟩,⟨Z1421,Z6965,Z1421,Z1421⟩,Z2825,(R Z4856 u120 120)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6108,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),(R Z7313 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3328,(R Z5274 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5450 u100 100) u117 117),Z141,Z141⟩,⟨Z1027,(R (R Z6556 u28 28) u108 108),Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z7754 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z4004 u100 100)⟩,⟨⟨(R u7 Z344 7),(R (R Z5594 u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u20 20),Z6823,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4778 u114 114)⟩,⟨⟨Z540,(R (R Z5783 u117 117) u120 120),Z540,Z540⟩,⟨(R u124 Z1439 124),(R Z7017 u99 99),(R u124 Z1439 124),(R u124 Z1439 124)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4956⟩,⟨⟨(R u80 Z800 80),(R Z6196 u28 28),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1735,(R (R Z7527 u28 28) u108 108),Z1735,Z1735⟩,Z3388,(R Z5319 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5359 u100 100) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z6292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z7596 u28 28),Z1831,Z1831⟩,Z3503⟩,⟨⟨Z270,(R Z5490 u117 117),Z270,Z270⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6664,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2055,(R Z7824 u99 99),Z2055,Z2055⟩,(R Z4359 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5639 u114 114) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z6856 u99 99),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u80 Z2490 80),(R Z4810 u120 120)⟩,⟨⟨Z620,Z5976,Z620,Z620⟩,⟨(R u63 Z1562 63),Z7122,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u57 Z3033 57),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5399 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z6424 u99 99),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7684 u108 108),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3641⟩,⟨⟨(R u7 Z308 7),(R Z5525 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z6738 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,(R Z4474 u100 100)⟩,⟨⟨Z470,(R (R (R Z5693 u100 100) u114 114) u115 115),Z470,Z470⟩,⟨Z1341,(R Z6910 u99 99),Z1341,Z1341⟩,Z2631,(R Z4834 u117 117)⟩,⟨⟨(R u80 Z680 80),Z6052,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1637,(R Z7241 u99 99),Z1637,Z1637⟩,(R u126 (R u124 Z3303 124) 126),(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z6496 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1971 u110 110),(R (R Z7737 u28 28) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3729⟩,⟨⟨(R u71 Z328 71),(R Z5566 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z6769 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R Z4640 u109 109) u120 120)⟩,⟨⟨Z491,(R (R Z5763 u109 109) u115 115),Z491,Z491⟩,⟨(R u84 Z1425 84),Z6979,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2832,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6132 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z7340,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3355,(R (R Z5289 u109 109) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5459 u115 115),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,Z6580,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z7763 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z4191⟩,⟨⟨(R u71 Z364 71),(R Z5602 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R Z6832 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u63 Z2404 63),Z4784⟩,⟨⟨Z555,(R (R (R Z5824 u109 109) u114 114) u117 117),Z555,Z555⟩,⟨Z1461,Z7022,Z1461,Z1461⟩,(R u57 Z2939 57),(R Z4992 u100 100)⟩,⟨⟨(R u80 Z805 80),Z6212,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1760 u100 100),(R Z7542 u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3415,Z5327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5370 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z6364 u28 28),Z873,Z873⟩,⟨Z1876,(R Z7613 u99 99),Z1876,Z1876⟩,Z3519⟩,⟨⟨Z289,(R (R Z5499 u115 115) u117 117),Z289,Z289⟩,⟨Z1108,(R Z6692 u108 108),Z1108,Z1108⟩,⟨(R Z2080 u120 120),(R Z7845 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z4396⟩,⟨⟨Z436,(R Z5656 u100 100),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z6864 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z4816⟩,⟨⟨Z628,(R Z5992 u28 28),Z628,Z628⟩,⟨Z1574,(R Z7132 u28 28),Z1574,Z1574⟩,(R u126 Z3195 126),(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5408 u115 115) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u115 115),Z6440,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1928,(R Z7698 u99 99),Z1928,Z1928⟩,Z3647⟩,⟨⟨(R u7 Z315 7),(R (R Z5529 u100 100) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z6744 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z478,(R (R (R Z5699 u100 100) u115 115) u120 120),Z478,Z478⟩,⟨Z1373,Z6923,Z1373,Z1373⟩,Z2735,(R Z4842 u100 100)⟩,⟨⟨Z705,Z6068,Z705,Z705⟩,⟨(R u80 Z1649 80),(R (R Z7253 u28 28) u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z3319,(R (R Z5255 u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5437 u114 114),Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6516,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1976 u110 110),(R Z7743 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3757⟩,⟨⟨(R u71 Z332 71),(R (R Z5574 u114 114) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z6807,Z1182,Z1182⟩,Z2257,(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R Z515 u43 43),(R Z5769 u115 115),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u124 Z1430 124),(R Z6992 u28 28),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u63 Z2842 63),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨(R u71 Z751 71),Z6152,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z7356 u28 28),Z1712,Z1712⟩,Z3373,(R (R Z5300 u114 114) u120 120)⟩⟩,⟨⟨⟨Z194,Z5466,Z194,Z194⟩,⟨Z1054,(R Z6604 u99 99),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z7775,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5612 u115 115),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1222,(R Z6839 u28 28),Z1222,Z1222⟩,(R Z2423 u43 43),Z4792⟩,⟨⟨Z575,(R (R (R Z5832 u109 109) u117 117) u120 120),Z575,Z575⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7041,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u57 Z2946 57),(R (R Z5033 u109 109) u120 120)⟩,⟨⟨(R u80 Z809 80),Z6232,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7571 u99 99),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3427,(R Z5340 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5378 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z6380,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z7636 u99 99),Z1893,Z1893⟩,Z3545⟩,⟨⟨Z294,Z5511,Z294,Z294⟩,⟨Z1121,Z6714,Z1121,Z1121⟩,(R u57 Z2089 57),(R Z4408 u117 117)⟩,⟨⟨Z452,(R (R Z5664 u100 100) u109 109),Z452,Z452⟩,⟨Z1288,Z6869,Z1288,Z1288⟩,(R u57 Z2518 57),(R Z4821 u115 115)⟩,⟨⟨(R Z649 u109 109),Z6008,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1602 u127 127),(R (R Z7154 u99 99) u108 108),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u63 Z3229 63),(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5420,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6460,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1951,(R Z7713 u99 99),Z1951,Z1951⟩,Z3663⟩,⟨⟨(R u71 Z319 71),Z5544,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z6753,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z4561⟩,⟨⟨Z483,(R (R Z5726 u109 109) u114 114),Z483,Z483⟩,⟨(R Z1390 u123 123),Z6953,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6084,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z7279 u108 108),Z1659,Z1659⟩,Z3323,Z5270⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5443 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6536 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1986 7),(R (R Z7749 u28 28) u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3866⟩,⟨⟨(R u7 Z337 7),(R Z5587 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R Z6814 u108 108),Z1197,Z1197⟩,(R (R Z2267 u43 43) u60 60),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨Z525,(R (R Z5775 u114 114) u117 117),Z525,Z525⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z7000 u28 28),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4898 u117 117) u120 120)⟩,⟨⟨(R u80 Z794 80),Z6180,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1726,(R Z7505 u99 99),Z1726,Z1726⟩,Z3382,Z5313⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5470 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),Z6628,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2041,(R Z7787 u108 108),Z2041,Z2041⟩,(R Z4299 u117 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z5626 u109 109) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z6843 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2454,Z4800⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1495 u94 94),Z7052,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u121 Z2959 121),Z5198⟩,⟨⟨(R u1 Z817 1),Z6252,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z7581 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3445,(R Z5346 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24266 ok24266)
