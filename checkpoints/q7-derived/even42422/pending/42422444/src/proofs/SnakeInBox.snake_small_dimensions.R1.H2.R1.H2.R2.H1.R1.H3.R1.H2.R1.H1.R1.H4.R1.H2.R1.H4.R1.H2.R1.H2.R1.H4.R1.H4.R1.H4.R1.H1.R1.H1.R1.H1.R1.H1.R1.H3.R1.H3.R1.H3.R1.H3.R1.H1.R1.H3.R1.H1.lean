import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064088) (lf 882802289357127728) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1026915281094344748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 137999044263944) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 134704670638160) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 105562176995392) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449600047) (lf 126451891093556) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1130496974890811412) (lf 14698569875) (lf 14698569875)) (node (lf 2056381) (lf 101166210138120) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122309) (lf 100059182432280) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 981890278997311552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 1130512368859136032) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 7305703368091958116372) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 8456699928) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1026937271729553492) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 138000118448170) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490139) (lf 972878685319921696) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 1008900880973791239) (lf 999907981276201030) (lf 1204359)) (node (lf 7046733833) (lf 900825483422728244) (lf 7046733833) (lf 7046733833)) (node (lf 12175256455500754599946) (lf 138001863180296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 891789696731021320) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 116557293224020) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 8265042165009354391606) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 12348686344) (lf 3285391) (lf 3285391))) (node (node (lf 86871553228934) (lf 1026920777309929496) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 954873077937373256) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 8560181044298291658772) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516225560) (lf 819749695953223724) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14295802051) (lf 125352379449430) (lf 14295802051) (lf 14295802051)) (node (lf 56631493189671) (lf 1130531061630828592) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457383) (lf 792723699739787300) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 126450682724363) (lf 8191327250706466537534) (lf 4630618117)) (node (lf 26941055131685) (lf 109959216431156) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 1071938082556772360) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 417811) (lf 981884781439172662) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 1130522263792844822) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 122052099571720) (lf 3260685) (lf 3260685))) (node (node (lf 6107160603) (lf 109958276907032) (lf 6107160603) (lf 6107160603)) (node (lf 105565935550622) (lf 8412724213885960978504) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926708908190) (lf 1130534359360454692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 8191147084731138834454) (lf 3522881) (lf 3522881))) (node (node (lf 6644097059) (lf 864785694911365164) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 1035947769519194202) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 138004280049768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539315) (lf 7305703377987562766374) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 1008906381149601846) (lf 1044953867785797712) (lf 1368199)) (node (lf 97318390243469) (lf 1008926169741606964) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 134699570298892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 101165807435784) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 9060728938) (lf 3422740499) (lf 3422740499)) (node (lf 11437512780695877238806) (lf 900825487046672448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 1130514567479771162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 675621313334919188) (lf 3277079) (lf 3277079))) (node (node (lf 12684796045) (lf 8456421400) (lf 12684796045) (lf 12684796045)) (node (lf 106115557171361) (lf 116555346788436) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101313184) (lf 1103503965637296166) (lf 15101313184) (lf 15101313184)) (node (lf 3260747) (lf 828753601236353050) (lf 3260747) (lf 3260747))) (node (node (lf 6778363941) (lf 1008900880974135340) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 125352782266468) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 1103509465208782916) (lf 8121032777) (lf 8121032777)) (node (lf 3506557) (lf 8560181054193896308774) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 123154631229464) (lf 972874282441506864) (lf 548871)) (node (lf 1035923583015338118) (lf 1035922480751755308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 137999715434504) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 138004682096720) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187981) (lf 1008916276754251848) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 8456699956) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 1130507970007253012) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826438225983) (lf 999890383049900040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408773) (lf 5771788312) (lf 14295408773) (lf 14295408773)) (node (lf 1515702) (lf 1008911876761583680) (lf 1515702) (lf 1515702)) (node (lf 12765570287405265141786) (lf 1103500666699710496) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195179) (lf 909828289731313684) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 954857684640104492) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 116556689244244) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 134702523875376) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440993) (lf 7305793446681575456800) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 94567060717612) (lf 118759604551760) (lf 1335435)) (node (lf 1333122667527847944) (lf 1008911876090232884) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14698537163) (lf 138002265882632) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 720657306387382280) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 123151745466379) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 954863182332723254) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109332) (lf 134702523662358) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3449251) (lf 130854232637448) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 900825483422728216) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523358271) (lf 954873080621727816) (lf 8523358271) (lf 8523358271)) (node (lf 52232909938767) (lf 1103489671851704356) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 1071938082557263892) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 819749697295401004) (lf 15100813471) (lf 15100813471)) (node (lf 15369576645) (lf 8053932118) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777123) (lf 134703329247300) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457387) (lf 972878685588357156) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 9329000500) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 59926403964941) (lf 1008922871206674484) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 101165136265224) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1035953267681312868) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 1008906380142968886) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48934106603545) (lf 1130531059885998102) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 1044957166320730120) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 1008922871206674456) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 1026930674257133640) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 134702523793446) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227973) (lf 101165136740374) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 8412616112101741101100) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8486529217773582450784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 1130512370872401982) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424633) (lf 891813892429758502) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4899151881) (lf 100064887128118) (lf 4899151881) (lf 4899151881)) (node (lf 846771849111306380) (lf 119854821228596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513262256791027728) (lf 1130525561656688652) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8523800631) (lf 87966299193352) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 94561490010136) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8412670166292385923136) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 1130531060154433562) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 103364428988556) (lf 1026943867054456856) (lf 103364428988556) (lf 103364428988556)) (node (lf 869299194305118368) (lf 8412697198885266473044) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6913040483) (lf 1103512761730449446) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 6493992592248802672672) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 94566456410156) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 16845283336) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 134703462613062) (lf 15638241481) (lf 15638241481)) (node (lf 3408255) (lf 855785095679164458) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 8053260295) (lf 104465953325118) (lf 548899)) (node (lf 3288653861) (lf 864791188308672564) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874296258756) (lf 138000118136840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911023) (lf 666609712007053320) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417357) (lf 109959216431111) (lf 1417357) (lf 1417357)) (node (lf 12819226791) (lf 8265006136212335362102) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 137998642053140) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 101166881308680) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47830836387863) (lf 7113965592) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228210715) (lf 1026926275271098432) (lf 4228210715) (lf 4228210715)) (node (lf 1126021967331868874) (lf 1130531060557086752) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457325) (lf 1044936278552674324) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 1026915279751774252) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021443) (lf 119854821228630) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099005867797004484) (lf 1103490772168654896) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375461) (lf 8560181050895361425440) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 109960223064116) (lf 1071975470918910040) (lf 1597603)) (node (lf 7181017131) (lf 105561169854516) (lf 7181017131) (lf 7181017131)) (node (lf 1654980) (lf 138003205521416) (lf 1654980) (lf 1654980)) (node (lf 2056437) (lf 101165002031112) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 8456421387) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 954863184614424630) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1103489670912180246) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 107757508788232) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233367) (lf 105560230330392) (lf 48930482233367) (lf 48930482233367)) (node (lf 8523341879) (lf 1035937872303800392) (lf 8523341879) (lf 8523341879)) (node (lf 105784551419033653416149022) (lf 1130514568150859812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 7969714098252183502870) (lf 3522875) (lf 3522875))) (node (node (lf 15101075617) (lf 7822284272944942678060) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 1008926170412744794) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 138002266783818) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 891802891542118436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 9060728884) (lf 8191327254005001420868) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 116556286296116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 1130496974353940492) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 972859988789870600) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 125353386295396) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461588500) (lf 1035927978309894198) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 1130494776270176282) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7305631306099873546252) (lf 3326223) (lf 3326223))) (node (node (lf 10805797005) (lf 116556286296088) (lf 10805797005) (lf 10805797005)) (node (lf 1441187619047604256) (lf 1035937873914544200) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1103489671985922086) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 7305766419586253045782) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 954857684774584364) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1035951067651424352) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 1130531062570352702) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539321) (lf 999900283486847014) (lf 3539321) (lf 3539321)))) (node (node (node (lf 352267) (lf 105562176667712) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 123152416636980) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1103464382010146836) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 747687700647411720) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 954857684640038936) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 954868682575216704) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866671304) (lf 1130494776672829472) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211553) (lf 828752501322055700) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 123153758814232) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8412724220483030745172) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 134702523826218) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 6494001599448057430048) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 981879284820557868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 134699569741832) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 1103509465343000646) (lf 61030076604459) (lf 61030076604459)) (node (lf 9059893259) (lf 7969885246033140170794) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 1204357) (lf 94567060111404) (lf 107764488208452) (lf 1204357)) (node (lf 7046832167) (lf 1008906378532012084) (lf 7046832167) (lf 7046832167)) (node (lf 127557845983428) (lf 16845832200) (lf 127557845983428) (lf 127557845983428)) (node (lf 15973810352) (lf 747674506507681800) (lf 15973810352) (lf 15973810352))) (node (node (lf 647199) (lf 109960223506504) (lf 647199) (lf 647199)) (node (lf 3288719405) (lf 864791192469504054) (lf 3288719405) (lf 3288719405)) (node (lf 102762974708232082422267924) (lf 1130491477466808342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3219847) (lf 104465953177608) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279848181766) (lf 900819985864507416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 172626681348122) (lf 1035933475868033088) (lf 172626681348122) (lf 172626681348122)) (node (lf 6510321755) (lf 1103475378200330276) (lf 6510321755) (lf 6510321755)) (node (lf 3391797) (lf 7453376399873705295892) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 94566456131628) (lf 1318945) (lf 1318945)) (node (lf 11953940565910847266820) (lf 123152416637014) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 138000521101360) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 7305658340891777351716) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 123154362794036) (lf 891817185193279550) (lf 2483101701)) (node (lf 95669055742090) (lf 981894675969933364) (lf 95669055742090) (lf 95669055742090)) (node (lf 13557596300) (lf 138004279394312) (lf 13557596300) (lf 13557596300)) (node (lf 2056439) (lf 81369229328392) (lf 2056439) (lf 2056439))) (node (node (lf 7600842271574581133446) (lf 119854821228551) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 100062672371766) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1130514567211335702) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 972886377069330440) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 109956934729752) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 8265123239698251857992) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 1103503965503078436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 747680006884605974) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1026940569861783642) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 138003206307928) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 8560262117887677497380) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 8191327255104513048646) (lf 188423)) (node (lf 97318390292621) (lf 125351037157428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1103489670241091596) (lf 14966972615) (lf 14966972615)) (node (lf 2007253) (lf 999883785980035080) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 126453166309478) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 900825484362317888) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 138001058578458) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 8560262104693537964044) (lf 3277077) (lf 3277077))) (node (node (lf 12684845197) (lf 125351037157400) (lf 12684845197) (lf 12684845197)) (node (lf 106115691389105) (lf 981901273039814740) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738332016672) (lf 1130514568285077542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490121) (lf 7969885235038023893014) (lf 3490121) (lf 3490121))) (node (node (lf 3557072931) (lf 8486457131592242069548) (lf 3557072931) (lf 3557072931)) (node (lf 1035941177416278150) (lf 1035953266674679908) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274569) (lf 134703328395332) (lf 7047274569) (lf 7047274569)) (node (lf 3391869) (lf 882796791798988838) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 125351439925300) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1130491477332590612) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988130267224) (lf 972867685371379720) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 29138736029715) (lf 1035922479140667416) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 105561170034752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671304) (lf 138001058627616) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326241) (lf 747678907372978196) (lf 3326241) (lf 3326241))) (node (node (lf 4228112411) (lf 126450951569432) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1008922873220038740) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 1103490771766001706) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 8191102054232423186464) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 1008900881645305900) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 137998641561608) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355929156955920744490) (lf 138002265931850) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 9060122648) (lf 8781623050071129653290) (lf 9060122648) (lf 9060122648)))))) (node (node (node (node (node (lf 90117) (lf 116557292929048) (lf 891809488611885104) (lf 90117)) (node (lf 127005875298467) (lf 1026915281496997932) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 134700912082952) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 138003608223824) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887652990688889487364) (lf 954873081225707592) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 126452293746740) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 1130500273425743892) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007229) (lf 891803990382395400) (lf 2007229) (lf 2007229))) (node (node (lf 10182836929063844724740) (lf 105557411659800) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12886417590) (lf 981890279936835648) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 1130514567882424352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424553) (lf 792714903646765076) (lf 3424553) (lf 3424553))) (node (node (lf 10805829787) (lf 819749693805723692) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1035944470581657684) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 1130525563669954602) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211615) (lf 999900283084193824) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335431) (lf 1008900880973791243) (lf 1044943977549987910) (lf 1335431)) (node (lf 7046832137) (lf 954868679756480564) (lf 7046832137) (lf 7046832137)) (node (lf 12175328513094792527882) (lf 134703462531080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974931) (lf 972854491231649800) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 116557293273172) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 8412616117599299239990) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 1130496975025029142) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 118759604551688) (lf 3318163) (lf 3318163))) (node (node (lf 100065692762246) (lf 100062672109592) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592311) (lf 8265096218100487585864) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034767) (lf 138001058660388) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 8781541973183208931348) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 8264961094718503436332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 125352782102614) (lf 15369543875) (lf 15369543875)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 855785095276511268) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 7113965575) (lf 891820483728162884) (lf 2483200005)) (node (lf 26941055131661) (lf 109959619084340) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 738672804676943880) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1035951068658057312) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 981884782781349942) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103503964563554326) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 127550328799240) (lf 3293453) (lf 3293453))) (node (node (lf 6107127827) (lf 109959216431128) (lf 6107127827) (lf 6107127827)) (node (lf 105565935485086) (lf 1008916275747618888) (lf 105565935485086) (lf 105565935485086)) (node (lf 123160269275294) (lf 1130496976098770982) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 855785094336987158) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 7822320301741961707564) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 119854821359706) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 134706147819630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3252619) (lf 8191147093527231856678) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1035927978913873974) (lf 8560289168072744091736) (lf 1630343)) (node (lf 103915728511117) (lf 1026940568519524404) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513254010252492816) (lf 137998105182220) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 882793492458504200) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 8456585227) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 954868679890862144) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 137999044706330) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 7969669061156398088212) (lf 3326231) (lf 3326231))) (node (node (lf 87971266199692) (lf 119853881704472) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115557105825) (lf 116556286312532) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958062240) (lf 1130525563401519142) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342667) (lf 972878684917268506) (lf 3342667) (lf 3342667))) (node (node (lf 6778429477) (lf 1026915279752052780) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 126451891126374) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257893) (lf 1103512763743715396) (lf 15638257893) (lf 15638257893)) (node (lf 3539325) (lf 972868784883367974) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 125353386082328) (lf 8191327243009885143088) (lf 548875)) (node (lf 1035927981061849222) (lf 94566053920812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 134701314785288) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503516619794991923246) (lf 1130531064717836382) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11611021453) (lf 1035937874518523976) (lf 11611021453) (lf 11611021453)) (node (lf 11745452199) (lf 7379562420672666271798) (lf 11745452199) (lf 11745452199)) (node (lf 51132995624981) (lf 1130512368053829652) (lf 51132995624981) (lf 51132995624981)) (node (lf 1720444884563640414) (lf 101166478606344) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 116558232961156) (lf 123151745187864) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886417590) (lf 1008911877701107776) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066955) (lf 1130522264463933472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 101165002522644) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 94563771777068) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1008926169741606998) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304034852) (lf 138001058758704) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490145) (lf 882793493264105504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 100064618266676) (lf 127555697705040) (lf 1597579)) (node (lf 1333122667527831560) (lf 1026926274868150324) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14698504387) (lf 16442327048) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 738671705165299720) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 126450683002891) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 8265096208204882935862) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 138001058545686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 891817184522125320) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 954868679756480536) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 981894675970048072) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451415) (lf 1130511269615927332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 8191327227616722354196) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 819749698234925100) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495621) (lf 8456585302) (lf 13490495621) (lf 13490495621)) (node (lf 128108608643271) (lf 134703463465030) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539307) (lf 1044936279626416164) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074117765) (lf 9060679732) (lf 972885277557784644) (lf 11074117765)) (node (lf 26941055082509) (lf 1026937269984591924) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1103473177566429196) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 882787994900283400) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1035953265466703883) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 1008906380545622070) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 1071978764487606280) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 1026937269984591896) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1026930674659786824) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 138001058676774) (lf 53332690051105) (lf 53332690051105)) (node (lf 3342661) (lf 972878684648833046) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1026943867457142880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 1130514569895690302) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618807350) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846773498580074636) (lf 119855223881780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 1103509461450686476) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 972865486348091400) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 819749693805658136) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8486457142587358347328) (lf 135802102669479) (lf 135802102669479)) (node (lf 103971162662587912732344344) (lf 1130534358689366042) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277083) (lf 7305631310497920057364) (lf 3277083) (lf 3277083))) (node (node (lf 103364831641740) (lf 1035951066443415576) (lf 103364831641740) (lf 103364831641740)) (node (lf 869299194305052832) (lf 981901274113589332) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3260753) (lf 828752502127362080) (lf 3260753) (lf 3260753))) (node (node (lf 125905692565637) (lf 8265123224305089069100) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 137999045009434) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 138001997496390) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441023) (lf 972878685991010346) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679704) (lf 972881985465417790) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 900819985864507444) (lf 2617548809) (lf 2617548809)) (node (lf 118760746303684) (lf 134701985955848) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407076245678) (lf 693631310173929480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 109960223457352) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 8412580088802280210486) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1130525562193559572) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162371) (lf 96762392346632) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 8053489688) (lf 47832447000599) (lf 47832447000599)) (node (lf 172627486720042) (lf 1026926276210622528) (lf 172627486720042) (lf 172627486720042)) (node (lf 1126021967331868826) (lf 1130534359092019232) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522861) (lf 1071957876316946452) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 1035922479140732972) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 119855223881814) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 1130512369932877872) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391845) (lf 1044923081460154400) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 9060401204) (lf 1071984267011932264) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 105561572507700) (lf 7181033515) (lf 7181033515)) (node (lf 13557596300) (lf 134705073340424) (lf 13557596300) (lf 13557596300)) (node (lf 2007267) (lf 882786895388639240) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1008926172627337306) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 954863185017077814) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 1130511268676403222) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 972885277557686280) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346057) (lf 105561169854488) (lf 48929945346057) (lf 48929945346057)) (node (lf 8523341871) (lf 109958277021768) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664121374) (lf 134701180911652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244351) (lf 8191075027137100775446) (lf 3244351) (lf 3244351))) (node (node (lf 1008911880453079184) (lf 864785692227010604) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369674949) (lf 1008926171352268890) (lf 15369674949) (lf 15369674949)) (node (lf 135805324288199) (lf 16443179088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 7969885242734605287460) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 8456142859) (lf 972886377069412422) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 116556688949300) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1130500272888872972) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 999881586956746760) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 125352782102539) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 100064014712886) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 1130496975293464602) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178773) (lf 7010501415318493364236) (lf 3178773) (lf 3178773))) (node (node (lf 12684894363) (lf 116556688949272) (lf 12684894363) (lf 12684894363)) (node (lf 175926222913568) (lf 109959216709704) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 1130511269750145062) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 8043735273822407524396) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 123153356243040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274597) (lf 1130534361105285182) (lf 7047274597) (lf 7047274597)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614411) (lf 105562445103168) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 123153356161076) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 1130485979774369812) (lf 5839151123) (lf 5839151123)) (node (lf 13872496543863466164312) (lf 765702099425329160) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013756563) (lf 94563771711512) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1008911876090413120) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163412) (lf 1130496975696117792) (lf 15034163412) (lf 15034163412)) (node (lf 3244321) (lf 738671708118220820) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 1035953265466703896) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8486511196778003169364) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 138001058709546) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 828753601639006240) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 981879285223211052) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 137998104625160) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 1130531063107223622) (lf 58830516477995) (lf 58830516477995)) (node (lf 94567060045835) (lf 972870983906623530) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 1335429) (lf 864785690750451723) (lf 909835988728627270) (lf 1335429)) (node (lf 7046750217) (lf 1026920777309929524) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 134702925594632) (lf 1663051) (lf 1663051)) (node (lf 1949872) (lf 765688905285599240) (lf 1949872) (lf 1949872))) (node (node (lf 81605370723245044590002182) (lf 116557292945492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 7822320307239519846454) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 1103472078725873686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 107764488110088) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 954863182198259736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 105561170198592) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 1130496975964553252) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 891794095449096212) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 7084369473998944649260) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495683) (lf 123153356161110) (lf 13490495683) (lf 13490495683)) (node (lf 61029942616103) (lf 1103500667773452336) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 828755800930730020) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 123154631229492) (lf 7969885257028256448574) (lf 4630585349)) (node (lf 94569476931722) (lf 1008916274136809524) (lf 94569476931722) (lf 94569476931722)) (node (lf 1605772) (lf 134706147213320) (lf 1605772) (lf 1605772)) (node (lf 2023651) (lf 972858889278226440) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 119856096542810) (lf 1187857) (lf 1187857)) (node (lf 434227) (lf 100063611895862) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151174) (lf 134700241387542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 999907975236206600) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 981894675969933336) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372703) (lf 8412697192288196706376) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373646) (lf 1130525563267301412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375425) (lf 8191102048734865047574) (lf 3375425) (lf 3375425))) (node (node (lf 3422855203) (lf 8486367059599694495788) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 1026940570264436826) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 134705074077790) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391859) (lf 8781623046772594769956) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 900819990092513334) (lf 8560262136579375169606) (lf 319495)) (node (lf 95119232770189) (lf 7114244148) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 738678302235164680) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 126452897923174) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 8265042170506912530496) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 1130507970409906202) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 6493929535256949604372) (lf 3162391) (lf 3162391))) (node (node (lf 10805747853) (lf 126450683002904) (lf 10805747853) (lf 10805747853)) (node (lf 106115691389089) (lf 1008922871206690900) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 134701315129382) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162443) (lf 8191246163922941165590) (lf 3162443) (lf 3162443))) (node (node (lf 6778298403) (lf 954857686116761644) (lf 6778298403) (lf 6778298403)) (node (lf 1035941177349128326) (lf 1035953267077333092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 138001863278660) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 891803991053746214) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1663115) (lf 105562445267008) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 125352379449396) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 999889283538255880) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 94565113888792) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 8265123235300205346880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1130507970812559392) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 8191102047635353419796) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 126451891093528) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 8486529211176512684116) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 7305703374689027883040) (lf 3277145) (lf 3277145))) (node (node (lf 3691307043) (lf 1008900882584829996) (lf 3691307043) (lf 3691307043)) (node (lf 57729259970569) (lf 134700240912392) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 1130525565817438282) (lf 7315742821) (lf 7315742821)) (node (lf 9328558104) (lf 972878686393663536) (lf 9328558104) (lf 9328558104)))))) (node (node (node (node (node (lf 155653) (lf 9060401176) (lf 7969885249331675054128) (lf 155653)) (node (lf 127005875364007) (lf 1035922479409578028) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527523827993837576) (lf 137999446966280) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076833871) (lf 134705744511056) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940485) (lf 109960223178824) (lf 9731940485) (lf 9731940485)) (node (lf 11879702695) (lf 8053932084) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (node (lf 16779215036) (lf 91264834125832) (lf 16779215036) (lf 16779215036))) (node (node (lf 10182981044251920580612) (lf 109955995041816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886417590) (lf 981890280339488832) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287955625001034) (lf 134700912476192) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457321) (lf 882806691967041556) (lf 3457321) (lf 3457321))) (node (node (lf 10805829783) (lf 864785690750517292) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 116556286476372) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1130531061228175402) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277151) (lf 1071957877122252832) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 1026915282100977708) (lf 972888582535184458) (lf 1597575)) (node (lf 1333122667527847972) (lf 105558888153140) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 12175328519692063694858) (lf 138001997414408) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974899) (lf 1044912086343319560) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 119855827861590) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 900819989085880374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 1103478675795738646) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 122058139484168) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565254) (lf 100063611633688) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362592303) (lf 8412670170690432434248) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701915) (lf 1103486373316771876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 972858889278717972) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 8412535047308448284716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182403) (lf 126451891093590) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 134702926594110) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 891813892295540772) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 9060565044) (lf 7969885260326791331908) (lf 4630683653)) (node (lf 24741897609229) (lf 116554004594740) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1103469879031496716) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 747680004065902600) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 123154362990688) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1130525562327777302) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 999917870841004040) (lf 3326221) (lf 3326221))) (node (node (lf 10404368998033136959498) (lf 109959619084312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 864796144030826654) (lf 1008916276150272072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610177917086) (lf 1103478676869480486) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178821) (lf 882806692101259286) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 900814489246040108) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 119855224012890) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 138004682702958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 855785095410728998) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1677860873) (lf 100062672109575) (lf 1677860873) (lf 1677860873)) (node (lf 846773498580123812) (lf 1035947767908483124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513262256791076880) (lf 1103500665357533196) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800679) (lf 891800691847462920) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 8456699911) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8043735284817523802176) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 1130522264061280282) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522841) (lf 8191029990041315360788) (lf 3522841) (lf 3522841))) (node (node (lf 103364831690900) (lf 119854821228568) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115288670369) (lf 116556688965716) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101264032) (lf 1103509463195516966) (lf 15101264032) (lf 15101264032)) (node (lf 3178833) (lf 8781623041275036631066) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 1035922479141011500) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 126452293894246) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 1130534361507938372) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359103) (lf 999890383050244134) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 126452897726488) (lf 8560262124484747264048) (lf 286739)) (node (lf 1035927981531652230) (lf 94566456573996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 137999849668616) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503584176538181550126) (lf 1130534363252768862) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11610988677) (lf 1035937872303685643) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 7822284278442500816950) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1130514567077117972) (lf 51133264076869) (lf 51133264076869)) (node (lf 1720444884563640382) (lf 891806189405683720) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237015) (lf 125351036878872) (lf 1237015) (lf 1237015)) (node (lf 1573049) (lf 1008911878103760960) (lf 1573049) (lf 1573049)) (node (lf 122610245001371) (lf 1130525562998865952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 972878684514615316) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 981879282806980652) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1026940568519524438) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 1103486374122078256) (lf 128108474425541) (lf 128108474425541)) (node (lf 3514795) (lf 891800692518862880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 105562176487476) (lf 999917876880851032) (lf 1335443)) (node (lf 1400875) (lf 1035933474257109044) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 16844980232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13651122103079349665842) (lf 747678904554258440) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302663) (lf 9060679766) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 8412670160794827784246) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070629994644) (lf 1103486372377247766) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3547567) (lf 972881979022753800) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 105558888153112) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956087) (lf 1008916274136924232) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 1103490771363348516) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 828750302432985110) (lf 3440955) (lf 3440955))) (node (node (lf 12953329809) (lf 819749698637578284) (lf 12953329809) (lf 12953329809)) (node (lf 125908377215173) (lf 8456699990) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726957799) (lf 138001998348358) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162479) (lf 1071957877390688292) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221601413) (lf 8053489675) (lf 999906875724660804) (lf 13221601413)) (node (lf 59926403915789) (lf 1035944469373550644) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 891795194289242120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 125353386246244) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 1026920777712959542) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769431) (lf 1130491477735243802) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 1035944469373550616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 1035937872572366920) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 1103486373450989606) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 999900282413105174) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 900814491527741484) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1026943868396666976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 138001460625470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 101166210482214) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 100064618856502) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1026943867054456884) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1103512759985618956) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 999887084514967560) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 864785690750451736) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 954868681233039424) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 1103472079396962336) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326235) (lf 7969714097152671875092) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 123152416636952) (lf 1302559) (lf 1302559)) (node (lf 869298094524989600) (lf 981901275053113428) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 1103478677137915946) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 7305649331493499338784) (lf 3342673) (lf 3342673))) (node (node (lf 94569074278532) (lf 8412697176895033917484) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745223) (lf 137999850315814) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 1103500669249847366) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473791) (lf 1044936280029069354) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1106053) (lf 9329115160) (lf 999903583229689918) (lf 1106053)) (node (lf 7046750245) (lf 954863182198259764) (lf 7046750245) (lf 7046750245)) (node (lf 127556839325892) (lf 138000520839176) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040927409) (lf 720652908340805640) (lf 16040927409) (lf 16040927409))) (node (node (lf 385035) (lf 109959216431115) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 864791191127326774) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3187075) (lf 972874282441244680) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 8456142872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 172627486720026) (lf 1026926276613275712) (lf 172627486720026) (lf 172627486720026)) (node (lf 1126021967331803290) (lf 1103473179177041956) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 94565113954348) (lf 14966841503) (lf 14966841503)) (node (lf 11953868501719538221060) (lf 1026943867054456918) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099004218327990436) (lf 1130514568956166192) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 8191327234213792120864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 9328836660) (lf 7305793463174249873470) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 954873077803057204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13557596300) (lf 138003608223752) (lf 13557596300) (lf 13557596300)) (node (lf 2007251) (lf 891794094777597960) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 1035947770123173978) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1008906378532274230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 1103490770423824406) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 1044942872669356040) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 105561572507672) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341855) (lf 109959216545864) (lf 8523341855) (lf 8523341855)) (node (lf 105785658223678075989245982) (lf 137999715794980) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277119) (lf 828753600967917590) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 1008926171754922074) (lf 14295801989) (lf 14295801989)) (node (lf 128108608413863) (lf 16845832272) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342703) (lf 972867685371740196) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 9329164340) (lf 999907975236288582) (lf 1105927)) (node (lf 11068532859376786243596) (lf 119852807929908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 134702523580428) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 1044917583901540360) (lf 958517) (lf 958517))) (node (node (lf 11879587985) (lf 126452897874022) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680279) (lf 100064014827574) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882073) (lf 1130500273828397082) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 828753600296828940) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 119852807929880) (lf 10403094669) (lf 10403094669)) (node (lf 106115691421881) (lf 109959619362888) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 1103490771497566246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 882787995705966614) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 8265096202707324796972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 123153758896224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 1103490773510832196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 1026926277217255488) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 123153758814260) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 1130488178797658132) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583272) (lf 792723697592205320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 1008900880973791256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1026926274868330560) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564360392) (lf 1130500274231050272) (lf 14564360392) (lf 14564360392)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 125352379449368) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 1008922871877861460) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 1130507971483648042) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 7305658338692754096160) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 81371712356360) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535475786) (lf 1103512763877933126) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 9060401163) (lf 8191327239711350259754) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1597573) (lf 900814492534374444) (lf 108863999836230) (lf 1597573)) (node (lf 3288637449) (lf 100062672109620) (lf 3288637449) (lf 3288637449)) (node (lf 58829979639883) (lf 138001460477960) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973810352) (lf 792710503452475400) (lf 15973810352) (lf 15973810352))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 900819986804178998) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 1130493676490096662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 108863999754248) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 100061329932312) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 105561572851776) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 1103478676735262756) (lf 6510321749) (lf 6510321749)) (node (lf 3473717) (lf 7969885233938512265236) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808763408) (lf 7379517379178834346028) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111478853827) (lf 123153758814294) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 1103503966308384816) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408231) (lf 828759099465662500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409392645) (lf 125353386082356) (lf 8560181067388035842110) (lf 1409392645)) (node (lf 95668988559498) (lf 1026930672914726964) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 138004682096648) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 999880487445102600) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 119855828156506) (lf 1140957193) (lf 1140957193)) (node (lf 450611) (lf 100064014549046) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 137998776270870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 1044943972181000200) (lf 3195149) (lf 3195149))) (node (node (lf 10330573015638421438472) (lf 1008916274136809496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144030826654) (lf 981894677983346760) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103509463061299236) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7305703369191469744150) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1035947768177016922) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 138003608961118) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424627) (lf 828755801064947750) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 8781623065464292442182) (lf 581639)) (node (lf 103915460059277) (lf 8053768244) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 1130512367516958732) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 747685501624123400) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 126452293746699) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 8412616123096857378880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1130511268944838682) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 828744804740546580) (lf 3211543) (lf 3211543))) (node (node (lf 12684894357) (lf 7114244120) (lf 12684894357) (lf 12684894357)) (node (lf 106115691323553) (lf 1026937269984608340) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101313240) (lf 137999850012710) (lf 15101313240) (lf 15101313240)) (node (lf 3195211) (lf 8191327228716233981974) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 954857687056285740) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 125352379498596) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 1103500669115629636) (lf 8121032805) (lf 8121032805)) (node (lf 3441021) (lf 7969885243834116915238) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 105562176946240) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 125352782102580) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1130493676355878932) (lf 14295916691) (lf 14295916691)) (node (lf 893021) (lf 765703198936973320) (lf 893021) (lf 893021))) (node (node (lf 29138736029701) (lf 94566053412888) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076626847213796245654) (lf 8412697187890150195264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189259) (lf 1103489671583268896) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260711) (lf 828755799856988180) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 8053932056) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 1026937270387376212) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264549) (lf 1130514568553513002) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359067) (lf 855785095008075808) (lf 3359067) (lf 3359067))) (node (node (lf 3691372583) (lf 1008900882987483180) (lf 3691372583) (lf 3691372583)) (node (lf 57730333810761) (lf 137998775795720) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 1130531063375659082) (lf 7315742765) (lf 7315742765)) (node (lf 100064618266648) (lf 1044936280431722544) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 548869) (lf 123154362794008) (lf 8560181059691454447664) (lf 548869)) (node (lf 819750800901554310) (lf 1035922480349102124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527527676485861384) (lf 134701180551176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324271) (lf 138004279394384) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11611021453) (lf 109960491614280) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 8456585268) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 138001058529300) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975096895) (lf 972868784883023880) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14295408787) (lf 116553870114840) (lf 14295408787) (lf 14295408787)) (node (lf 12886417590) (lf 8412724209487914467392) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287955625000986) (lf 137999447359520) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522857) (lf 891813891221798932) (lf 3522857) (lf 3522857))) (node (node (lf 12819112095) (lf 900814488306352172) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 116556689129556) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 1130534359763107882) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 94565113888779) (lf 1071967774337515594) (lf 1204363)) (node (lf 1333122666856742920) (lf 981890277923356724) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99740291233317385788735498) (lf 134703730999304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 675621309442588680) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 123154362794070) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 900819989488533558) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 1130500273559961622) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3416479) (lf 127555697704968) (lf 3416479) (lf 3416479))) (node (node (lf 819742003734659206) (lf 100064014286872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592287) (lf 954873080219074632) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701911) (lf 1130507971080994852) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 1044916484390387732) (lf 3522871) (lf 3522871))) (node (node (lf 12953329823) (lf 8486322023603420708908) (lf 12953329823) (lf 12953329823)) (node (lf 14295834821) (lf 126452293746774) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798886) (lf 138001461477438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441003) (lf 101166076264484) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 7113965579) (lf 8191246189211708604484) (lf 4630814725)) (node (lf 59926403964965) (lf 981901273039798324) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 792716001010696200) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 123154363039840) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 1008906379203444790) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1103509462121775126) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 1044953867785797640) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 116554004594712) (lf 10671579283) (lf 10671579283)) (node (lf 105015575691422) (lf 8486529204579442917448) (lf 105015575691422) (lf 105015575691422)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 891813891356016662) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 8043681230626878980140) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 119855224127578) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 1130511271360757822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408249) (lf 882806693175001126) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4899086345) (lf 100064618692662) (lf 4899086345) (lf 4899086345)) (node (lf 846773498580123788) (lf 119853881704500) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502259728) (lf 1103503963892465676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 909815090625380360) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 9060728952) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8265096213702441074752) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 1130525562596212762) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 828747003763834900) (lf 3195163) (lf 3195163))) (node (node (lf 103364831690892) (lf 119855223881752) (lf 103364831690892) (lf 103364831690892)) (node (lf 869299194305118384) (lf 8265123246295321624660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 1130531060959739942) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 6125057710773940551712) (lf 3211601) (lf 3211601))) (node (node (lf 55528894275589) (lf 94566053756972) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852103) (lf 8456700010) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 1130514570432561222) (lf 15638257865) (lf 15638257865)) (node (lf 3383707) (lf 8191327237512327004198) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 7113736203) (lf 891817192172601406) (lf 548883)) (node (lf 8486322024707295297670) (lf 94566456688684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 134701583253512) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 1130534363923857512) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155205) (lf 109960223342664) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8043645207327418089526) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 134700107169812) (lf 51133264076821) (lf 51133264076821)) (node (lf 1720444884563509310) (lf 972870983906312200) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30238247673875) (lf 126450682724376) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228276267) (lf 8486529200181396406336) (lf 4228276267) (lf 4228276267)) (node (lf 120410684874907) (lf 1103509462792863776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 999900282278887444) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 1008900880973856812) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 119853881704534) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1130507971886301232) (lf 128108474179749) (lf 128108474179749)) (node (lf 3228003) (lf 7969885240535582031904) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597587) (lf 105557411659787) (lf 1044953873154637912) (lf 1597587)) (node (lf 58827026571307) (lf 105560230330420) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624713357) (lf 134704670638088) (lf 13624713357) (lf 13624713357)) (node (lf 2023669) (lf 792714901499052040) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 9060728918) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 954863183674900534) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 1130507970141470742) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 891820483057057800) (lf 3383707) (lf 3383707))) (node (node (lf 18143619768329) (lf 1026926274868150296) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309039) (lf 1026930672914841672) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418591) (lf 1130512369127571492) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473723) (lf 7305631311597431685142) (lf 3473723) (lf 3473723))) (node (node (lf 15100813457) (lf 7379562415175108132908) (lf 15100813457) (lf 15100813457)) (node (lf 117111478853765) (lf 8412724223781565628506) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 134703731900490) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244399) (lf 7305766427282834440228) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 8456142855) (lf 1044942872669454404) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 116555346772020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 1103475376589717516) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 82468740972552) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 125352379449355) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1026920779055136822) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 1130493676758532122) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 666609716033650700) (lf 3293455) (lf 3293455))) (node (node (lf 10805797013) (lf 116555346771992) (lf 10805797013) (lf 10805797013)) (node (lf 175926223028256) (lf 1035937873511891016) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 1130507971215212582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 1071957876451164182) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 900814491930394668) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520195) (lf 1026943868799320160) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 1130525565012131902) (lf 1908841) (lf 1908841)) (node (lf 3506553) (lf 972878685722574886) (lf 3506553) (lf 3506553)))) (node (node (node (lf 221195) (lf 900825487650652224) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1035951066443415604) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1044923081459761160) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 900814488306286616) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 954868682172563520) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866671304) (lf 1130493677161185312) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178785) (lf 8191075026037589147668) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 123153356161048) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 981901275455766612) (lf 1597507) (lf 1597507)) (node (lf 106993846205060452603936802) (lf 1130500274902138922) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391829) (lf 738678305187987488) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 981879283881033772) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 138001460928574) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564976683) (lf 1130525565549002822) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539327) (lf 7969876238833885413418) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 9060728856) (lf 891820490707484740) (lf 1138821)) (node (lf 3288653833) (lf 100061329932340) (lf 3288653833) (lf 3288653833)) (node (lf 127557845983430) (lf 16443179016) (lf 127557845983430) (lf 127557845983430)) (node (lf 1949928) (lf 738667307118723080) (lf 1949928) (lf 1949928))) (node (node (lf 385055) (lf 109960491892808) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 864791192066850870) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1130488178931875862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195139) (lf 999895880608120840) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 864791188308672536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627486654490) (lf 1035933475465379904) (lf 172627486654490) (lf 172627486654490)) (node (lf 1126020317460381850) (lf 1130494776941264932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375413) (lf 882786896194338836) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140627843104918) (lf 94566053478444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940559313576148996) (lf 1035951066443415638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099005867796758692) (lf 134701986218032) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 119855827861556) (lf 7969876249829001691198) (lf 1409359877)) (node (lf 783720904639398026) (lf 109956934729780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1654924) (lf 134705744510984) (lf 1654924) (lf 1654924)) (node (lf 2007219) (lf 909808493555515400) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 119856096428122) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130512368188047382) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 108857020432392) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 954873077803057176) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608588390430) (lf 109959619199048) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195727) (lf 1103500666968145956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 7305658333195195957270) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 1026940568922259546) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 134704671424600) (lf 131407143526599) (lf 131407143526599)) (node (lf 3482023) (lf 999889283538616356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 1044943972181082182) (lf 73735)) (node (lf 97318390292645) (lf 123151745466420) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 972862187813158920) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 126451891093515) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 7822320312737077985344) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 134702523695130) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 972878683977744396) (lf 3227925) (lf 3227925))) (node (node (lf 12684845205) (lf 123151745466392) (lf 12684845205) (lf 12684845205)) (node (lf 106115691421873) (lf 109959619477576) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517664) (lf 1130512369261789222) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457353) (lf 891795194960723990) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 8412670155297269645356) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 123153759010912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032807) (lf 1130512371275055172) (lf 8121032807) (lf 8121032807)) (node (lf 3375485) (lf 7305793449980110340134) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1269899) (lf 1026926274868150283) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1035953265466703924) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 1103469879568367636) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583256) (lf 101166075904008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 105560230510656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 134702523744288) (lf 15034163400) (lf 15034163400)) (node (lf 3293473) (lf 7305658332095684329492) (lf 3293473) (lf 3293473))) (node (node (lf 2080595991) (lf 125352782102552) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1008922872817385556) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130511270018580522) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 747685504442744864) (lf 3408215) (lf 3408215))) (node (node (lf 125355869642884) (lf 8486511174787770613804) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 134700106678280) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535475754) (lf 1130534361642156102) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 94567060045848) (lf 8560262121186212380714) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 1138823) (lf 981879286095626284) (lf 972886383511928902) (lf 1138823)) (node (lf 7046832165) (lf 100064014286900) (lf 7046832165) (lf 7046832165)) (node (lf 58829979607107) (lf 134703328296968) (lf 58829979607107) (lf 58829979607107)) (node (lf 1900720) (lf 101164465094664) (lf 1900720) (lf 1900720))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 8043681236124437119030) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530437) (lf 1103473178237517846) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 111063023042568) (lf 3260675) (lf 3260675))) (node (node (lf 819742003734659206) (lf 1008906378532012056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548461) (lf 105561572966464) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 8191246162823429537812) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884619280) (lf 7822239236948668891180) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571876035) (lf 1035953265466703958) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365639) (lf 1130525564072607792) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424615) (lf 7305703376888051138596) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483134469) (lf 125351036878859) (lf 972881979022901310) (lf 2483134469)) (node (lf 1417261) (lf 109958276907060) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1130484879725854732) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1044916484389896200) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 119856096591962) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 8412697182392592056374) (lf 417827) (lf 417827)) (node (lf 103367511405016791359471638) (lf 1103500666028621846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 118753162035208) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1026930672914726936) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 981894678385999944) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373598) (lf 1130531060825522212) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440961) (lf 792716003158392854) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 864785694508711980) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 1035947769116541018) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 134705745166440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506547) (lf 828759099599880230) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 100061329932299) (lf 999917870841004112) (lf 1237127)) (node (lf 103915728511141) (lf 8456421428) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998051014) (lf 1130514566540247052) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 792721498568917000) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 8053932043) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 900825486644019264) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 1130512368456482842) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 12684894349) (lf 8053768216) (lf 12684894349) (lf 12684894349)) (node (lf 106115557171377) (lf 1035944469373567060) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062240) (lf 1103500667102363686) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244363) (lf 828752501724708890) (lf 3244363) (lf 3244363))) (node (node (lf 3557138469) (lf 954857687458938924) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 125352782151780) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 1130525565414785092) (lf 7047258185) (lf 7047258185)) (node (lf 3473789) (lf 8191246172719034187814) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9887652990688889487364) (lf 105562445381696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 126450951569460) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1130494775867523092) (lf 14698569923) (lf 14698569923)) (node (lf 208914994790492) (lf 792724797103849480) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 46732801155093) (lf 94566456066072) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8486484164185122619456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52233044189211) (lf 1103490771094913056) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 8456585240) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1026937271326900308) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 134701583564842) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 891813892027105312) (lf 3391835) (lf 3391835))) (node (node (lf 6912663591) (lf 1026915280154820652) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852041) (lf 134700509380616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 1130534361910591562) (lf 7315693613) (lf 7315693613)) (node (lf 105562176487448) (lf 7305793455477668479024) (lf 105562176487448) (lf 105562176487448)))))))
set_option maxRecDepth 524288 in
private def p37762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475e10882171811475612582431a35474e0c882e72399474637991cf8f861ad28e6c05f0249472e33d8c2907fa30928e4c0c71819471e2f88d58a38b04bc0ce51c38cf6112c22791c19ab20ff46ab51bf80b2026c8b0811aa367035c06f91b2a37b19ec25b85451ac546ee067809aa3730b240e78314a36f1f9c39451b586fe10ea8d9d12119a146c605a8346a35f19ec8d6c3fd1bd546ae06580c7180946a632a82c921a619d28d3c17102ee33328bbc67b22ee36f28d2c2411891468e3228639030e449417e8346a34335642d18de6a33f1f5435e519d8cf6334467085a307fa337a83ec62d0cfe41f43dc46af8d5e1a3a8cdcdeb232e380a8ccc1b106d9465e22c9180a32b026c04091938d8e1f4c35d51918896113c6f3518f8eaa1a9604d86a50da11a7634e918d8d96026a8c5c09b07921b2c8c4c7c30ea1461e02d805d1aad461634086450c720bf41b6833ea3070ddc25b83cca30319ec2a2517f8b460f228bec02d047945ee146823ca2f3054467a5177836215028bac67b0896113c8b9cd9507fa364a8b8c5f106ee140c213510b80ee442a8b7c3fd1bdd45b636f8114a2d7035c06f912119a545a621e915aa2cf458404d515fa2be026a8b2c7c30dbd458e25b8caaa2c31b7c3e186caa2bf1b348aed09d0229370660c82231b81456e04d86cf0e2b0a94351c6a30e2945668ab8ce702fe325a8abc17702f633128aac5f11971454e037807119a545463e986daa25301648945109a2121ac288cc4b7023543e6148806105ca081a375c7b10dd543866c5821d1831371634080a101a243e2695cd2b18120f9469743418d02438488c8075068243941488dc504ca453e0e5823c9b8b43948a48dc4a29b0d240ce514b83c62e528a4c35905ca0cfa872c3411a8235ac1098c3c8683446487082611b4643941a0514786920b4c19f50e580c20a440e190e5040d45160bb8114a233438489f91390d0244640c68166a233438489f828722320d0a8a1c7d50dcd450606f8503028944fe340913d84ce09ac03c828d2277071411e4de58cf60ff42178df71bca38241b883df0d2a38343b0c4550a891a863e9874c8d2b110402e817b01361b1c36586950d3a1d943a884610a420f1a34cc7d50d9100260a286e70dd61a6435086c90ec2026c0048420a273061c143835d068543868708dc4a26f1bbc0cf512781be01648935135868602e41a4843d033a44ce04d9131a2121bba897c681067e44b61a3828706d94446322863900be018417e9102a1c3438489291111b460d641a1912b81420ad2892c18706b60d0a888d1131b0e43846898c3d00ae032c888826f00e244940ca8191031a38346658ceb220e04bc894c0df0136449e36386c90d961a5434c869d0dde1b9c36f819f028a148408b5125868e0b94891c2171ad544860c690eaa23f1b843d886fca23b1b6c3e986b0a2371bc436ac7d50da944661ac8dc4a22701e4889509380f6424a37fc6a30dfd445e3f487a58fb61e9288ac2e7023d442e33d910aa2270a3411c41ef83de006c0fb511182da19ec0b7817119d6332c887c077221544362a28e0ca21703b40a651098fa61b1a883c67b089a1124882cdf707fa37fa881c0ad015e0d1a880c1c3040d43fe10b8da2a1fb129408550fb8a3e158287cc36d068543de32e868d21eb41c433950f380c60df41eb50f1806207b2877c66521db1a34357c7e50d5e1f5e3eb867ea1d719ec874c0770299439e22c8544a0eb197483a50e585ca3712871c5cf0c2d438614882871b460d066b5821718790cfe1a080b3067d42fe14a8613016a0d0a393c659074e129a356c6ad0e4d1a9e18a87290e561abc35387170f8a1c8c1648675042a0b720e7d0bf0e5107360e681cf0c9919de24b87710cee1aae35587cea1bf0c7486ec6590d09436e044843aa1b3197c2ea8672a1af197434750b7a16e1ca286ac2cb21a71f1c868c7db0e311aa63e486a90e7e0d32867c6950eca118a866c66b21970f0c25d50c9839200ca863c6af0e754316334868ea1870d3c16f873b0e431f9c390471b8e360d3c354873ea1831f9485fc7e70e2d42f616590998cfe426438d50bb8c9e19da85cc11305bd1ef63de862c8efb1df485bc7e70f8942d606a82b4a16706c42b247758fce1dd2858c7cb0e3542be15982ab017142b6320863320fd42ae1458236a1530ecc21847898f921f2c3c445918cae1642853c653098a11b424a508b88b2422a1fec07b08a60e1421643ed87da3afc1f48eb887db0ff476183ed1d6d429622c81930a79428e18d868487fb0ff41f38ebca143018c1e94001800e0014000844107ce12cc1e38117213f1d4c84ec7b10dc116ae2d585b30c99426e33f879521331f2c3ee41c9838e0724326509780c6114c1e9509580f630d4849c4550859421e1f39086a123185c30f8289211f117405c508d9e563b942598f1ea117062429e5089887e1192843c441000e0004257854d078e11843a690858fa61d9229fcc290a0630d229dc53f016a14ea841c31f0d094206321863520ff0c74342507d8fce1f5a83dc28f047141e632786750b0a41de3e387938fb61e4a296c52d0a12112c34550758cea41ce34690718f8a41be3f387e4a0db193c33084d50ced41ae32786630ced41a623d847d0065419e15e8323062541968328a9d09c62ad2832c4cd09a22a82339c64f0ce5) (ReplayFast.packedGroup 6 0x33c48dc8cef150e077c1578a0c987f14a43538867163a1a049148c752216060c875815118e600b461f82d9190e31fc1b282070516320c9178c80a4531a9c1988867163a48a4885818321d605440168019244e48d41b28c190256486291ac681246a2ff46538217043a088c0348ca1193a33245aa82070516082c2f2826703e148d6340812b05b22fcc60a8c0d040e0a2c608922f84ce090c90252298d4e489c89992290226061464b52298d4e489c43381252266044c64b4ac7958e48a2884c09b221201aa563d22f0cf62b0456985290d4e219c58e923518ea060c875802d0362321c56383650a4a320c64982170a8231fc05b8206a46b1a9c913922f10ce2c74095921906ca48d464b8185024948d633d8ac115a6442c0c190eb194e00b410b81b119422b1c1038525016e1504662522f8d4e2b4c33d8ac1163a06c456385250a7630d2914c529199a31e48858c99180a04ac49145298d4e219c33d922900ee442c0aa80e721d6053c059816d031e489c2949235025e3434917833102262eaa91ac681163a0c841b58bf3246a0b6460691b9229e30246088269048a481291acc350cf648be5698ac1245714942b08ac68a53310464c8cc517fa01b405f80570a5244ce55c8331175514a6905867b0a522b4c2958ac08a5319ec1978331178a148429491330345342e6858c9902762ff2685c13302623012660ccc11a1604bc618486791c20cc4433522986123362913c923066225fa90ac05f01ca048a33bc64f08de138428d86768d571aac3b851b9850a44028bbc7890aad44be34080b30142060c91a82b48e4b0d6419f46a78d4e1c940eb91ef14391c9689787250d4e45dc90a818d068e0a3454a83590d02099450e89a90caa0aec0ef91b8a42b2a541ac922d0cf62b045698347032a489c6735177a25e1c943538a951246486466c9215031a48a467c8347016e45da897c6a724552fbe32e86748d4f1c9415e86a703ae44bc19f8bef237228ba897c6a7245e369c8978cd9246344e48908151005a006489f81eca25f44bc0c68cd8a45f48dc1ac9231246e0d6c0c68191032a333464b8ce7245e04bc60052378d4e487466d92371b1e0d9467d923b247301dc33d9239029948ee0c78dcf245e04bc60e52398d0200b400c80e7246a07b291bc0770d0219ec14b836b030605340a8802d003207b41338c1d047a085c1458d4ea46b09840b552338fb61dfa353d2350cd20af435383150e621d0c3f792330d1d1a9e334864f0d4e48dc33a87c70fb61cac88c52378c6219042e785dd0b2629e2353c64f057a1a9a91ac2bd17ce193c33186a7150d48c61a3922d852a186a39dc13517f91c961a4833f17de48b415e83150e521cb439887e70f961d0c39d87c50e4a1fbc9188be7218a48ce5f3867b178614ac5d452318cc619d416e8219069948be33d897f12c614ac4ae522d86920cfc915ccdb00ee487433d89232452373c0c7814d01ce32240958c1ca45319ec5608ad3244f14ac55c5225852e173c3008618a44714ac6e752218f961f2290fc6cf0135487666d910b195d486e89c913ea43332ac90bd10b19b11dbe3ed876ea42b04a466c91f7190d484e32a921185760b2a907c42d1b95483611e8d74a4170d2458e5209941a0ca44de520786b23362902ca0d066226a258ed20506460cc458e520595a60ca454a5203869a431e8638728a403199c293868ea3ff0aec16451fb9b96112c6e951ed80ee47b28fac18d068d47b611d8239005a02cc87551c9845a0d940a891a518a6091468f51858ba241e2885c18b221545ae01a803718ae05546445119857a0cc418a5103825e04ac63c8151187d37063f387e521ad0a7666985f119c1006e8f3801b053a352c10b8c188a7f14fc600429d852a0a741a3801b2222444c1798dc10c26082421e845d005a44848a99159068e0bcc1a18349195601646b98db504de033c8ad4dc18b62370214ec2950036444c14b8681016a05b40c68191032a061c309915306da46142e0833f05a6440c6d68dbd089a0a741518cab19b212dc06f91bea20719ec4e089b5136614ac6de4bed84de09c46a148ff80b2360c6bd916b02fe446200dc29723da186c14a91fd224a1804190801b05ca2fb46508cf1181a088c09788fe803747b414b861b23f60a5489291fd234e444c8a9867b22060cfc1a38349016a0654309801b1942350c8e48d6300b209bc8ad91c1889a11248e0401b840e16c400d81c323ea30e410e8d3ea3fb06441738346a3f70a5c30d8295031a44841a3802d00320b9460681ed23f3087468b51f781ce44828fac21f0446303460481c303d947be32a91eea3e731f40948c9ca3db479c14a91250d0247b400c912123ae012c0b3511580be064488a51eda22647b4890915323ce0a5489291ab23e609c402d82170432475c61c81f7061a0d242f19169a2d2184a47fc8ff20ea23f28f6c02d23d947ce8f38295224a05b41a382e7234e43ac016801923d947c66818171197147be15d91b8a3db07b48eb51a7a34e325c0b78c98a3d705b4679816f02e2334c8858ca2a3cf0a5c30d515da2ba479a8f4c11501be036463a51e780b61b3437e809b0c1208028eac23501361a6438451a5a3aa469462851e58cf635f41fe8d7aa3c700d404051e1837a168c10051df8f861bea8eecca3190230448edc12b0229476606380c117e5)) (q (ReplayFast.packedGroup 6 0x348c0fb910b012618c464e800d029e31f409581f723da346c48888fb23922872318c1f7034211dc0f6856fa216191431c802d03864484180452d853e0d4a23bc0770d0219ec00c804f009605340c1816a859f2a1c0fb800d030643ac016815111c2024c885807703420b3c50682bb0caa1a04322863923de0b24190871d06021edc0fc88650e0a099c14b80d5050a089405c82090b9e0cd63078616859f060c8758019005a053c885823f03da327463e812b12fd024e0fb807703ae024c006818321d605440168475150e077c5064093812600320ecc3290699024e11084770c9e2fbc3e487cb0e7e08740eb81f7221601dc0d0819903060b3c8758151005a11d48f6809303be0d4c51791c906ca35ba049c1f700ee075c0c1815121d600b423a867b044211dc3278bef0f8a1f9c3f287c70fb61dfc395865d0072015c4ca89ef104e076415d831506320cd419982350126019447d447783ae07dc03b800d030643ac0a8802d150a077c50584758d0209ac134828304790b3e322863905f644e487040938e161c243e187d50d361b2404d852d08ea11dc009400d80ae07dc885807703420b4c33d86450c720b3c1a48093016605b40c6818f0602453c00680650ade2f144718631025e48746628ca304f20cdc39b87870d9e1bdc04d8523034518c602b8cfb1a1a33cc13c83370e6e1e1c367809b0886112422691af1a0515be8858d0b19821a040c6836b031e02d40598631193233ec686812b0d1231e42b78d128c63442c6858cc10d0206341b5818f016a02cc09a812f18e648746628689199615be2b086150c26170427984f7094a1052006c1f70126063c0b682cf0692442c33d897f12c624444be86d3001a18c4662400d818a25fc32e82bb0caa1c34007800d01c60364908871f033a1d0c37987d10f821f0c5f7862d0f1e17742eb856e8e1b06841698bea8da719ec4b1897f1a1a18c6292856112d9024e0d082cf0c620d2402b81f7221601dc169867b0c8a18e487580d701ce1ca44bf880f12c624444be82bb10ce2fac63c8c75022a1b8436987b1012646ac3868cf506b248e41808cef050a07640ef914f046a33ca63ac17f02fa435c18a87e90e331f6c39546d3806e0aec32a80570db61b843e987b10d621b4c386806b020a178428d8bef0f8e1f6c3ec87190e5619fc16483150632091c0ec833304692fae02b80c502e2067408a8b4da2ca1bca433c2cf0c6207dc3948911101e25fc8858681193203144338ca706d6087419091ee90cf07dc8858c9900ee06841a486450c720d6491c8301243a32741428173066607640ef914f033a328c8f486f48e531a0487580e702d601f488587288c630b3c0fb910b03421a04322863906da0bec8fb818d247205ac03e86310e53440c63986a7826a3262318c6450c7207dc88581a105f60c844bf891105760c5439487e70f8a25f432a8bef0442348a167c1f7221606843228639061a0bec17e818d05220d0a0fbc1a10d0207dc66a82cf199a300410b8cd919a20b941748cdb06d6325c0978866859f30040fb8cd50d4e088c5f582cf17522eac52d8bef05764352167c1f719aa088c6748cd9059e068410b8cd105d2325c33d86310a7613dc673840d096e337a318ccd903620c32167c1f719aa0874667822319d21a9c63a804f042e33440e18cd903e6163c0d082e9192e489c66d86310c8633942538133129e219c4ae81b1098625b20fbcc012456481c91586a718ea2fac0d086450c7207dc64b82fb06020d94666812f12fe25f448882bb05961c7c3a187d117de0884667804f03860abc0f641f7834207dc920897f0d4e2fac6688213043625f44888bef0576434c16741f7a4561a9c63a80e503421a04322863900d2490c17c8cd106ca084c10d8ccd199e33a409d804f19ca042c0b384a504c207dc30a85e90bc610c46758b4d08364672921c1a124830ba466c523f80da01fc91ec76d0e721b1291dc37d07a548de0648ce2a46b333c917c0d304c20ad2915c30d19b1489e17291390e7547a63d8870d046944ce89c8cd4963b488439f46a58d4a1db2353ccd90d4e0c32563ccd1043633a250ec97f126225e619491ee90cf25fc19489308d4f1a9c600486583960a2c11e46a78342336407b8beb10ca25fc407891112fa219c3ed87c717de175c1118221043625e466a8ccf19a2080c15786a703d9219e15d805717d6068416987190e560b2418a831903b2077c1098333066a08d4668870b05d21f0c64b86df23d121960958135192e333417483650e77334410b8cd48d4f03dc3408529809605a20d0c6810a522b1c0cc81650d021a9c56381990a52219c0b5807d0342489c8818bf8834328740c790eb01ae19ec3538529158e219c39d8865241605cc09481150db61f4c37781a11583151c29d4a1d8d4e14a456388670e76287464981291245287633d8ac115a614ac89948678e762b4c33d8ac1221606644338a1d031e48ac6624a1d8d022c74190819924720daa433d10b0d022c74190836b193a28740ef82af13511cee885886718e6442c39d9226a4530a1410352058cea47ce33f87c70fb61f62433d10b05b20cc44338c7f025225fa433c3310d022c74190819906d6219c8dc8a87245248140ef91f312fd48a61578b1c987f1edc3824ac78d4e219c58e83210d022b1c1988c3f06d633348858c9905b2) (q (ReplayFast.packedGroup 6 0x328464c8caf198a25fc0629253194601c413c809b0d961f0c3a8925505a6083c65c85f119964914664912f0446329a107c0b5016602b405380570cf60ff42168cb700620dbc1bf820f19661664934c3e50791496e2cc8208a4ab442c0c78cc524a6063465786fd194225fc651827903063264062816d00ae01c404d86cd0f621cd492a8ca70696088c19b8cc90d1249146655255a216063c6629253031a32bc37e8ca112fe328c13c8183193203140b6805700e2026c36787870f661b1c3e98765016602b492a8c9d038608242cc925b199616c42e08cc9196e32f41f892678aa2119a92dc6890c194956885818f198a494c0c68caf0dfa32844bf8ca304f2060c64c80c502da015c038809b0d9a1ec439a80a101661a040eb8221199249146658689066e0d2404982b4a48b02d405985b10c2544be88586fd194225fc651813f001a02d405980ad014e19ec8dc9229041a32740188221085a332465c85b10be2332a37ec13f001a060c0c7818d221605b405980570dfa32646578cc5018a09f4929924524aa44bc04d8c410d8e00d43e986bb042632744708ca3046201fa922d10b0dfa085c65346fd8306491437e9131818a46ac67a46fda48a44c4885818d0c8a18e40fc8301027e00340c1818f02da02d40598057042e084c6c78d9f19ea347c37e87b10dea4984561925ca4af11448835245827e00340c68213043649b49228d2724b23742922d245016649b40c182130436498c898910b031a191431c81f9060204fc006818f02da02d402b925b00e206f437e87b1158649a42f8925724ce48bc69d52698306063c68892611c1a497e30a8e0a9a23497c6884ac38cf60ca4561525780ae060c109821b24c604fc00680b3016a05b40c7913122160634322863903f20c0492d86fd0f6206f403880a70cf617c493392571bf5499e13e913122160634322863903f20c040c1816d00ae19ec228868901362b0c36587c30df608042d192611a060ff468052618dea1b840b68057025e0464290819ea4b749949348d3b1a7e18546a092671a69491693681830426086c931913122160634322863903f20c040c78a9924b64984932926b1a76491469f526d8306084c10d92632262442c0c686450c7207e4180834924b64984932926b1a360abc8f6526b8306063c934c8e11b06361430a8d871b02499e2b086890aa22b2a932ccf311c233ba931c0c50192341a930c27d226204fc0068183031e05b405a80b300ae1bf43d886f50e6a0cdc92e8d0d1a221a2492fc6151a2549760b691c4a4b744c409f800d0306063c0c6816d016a02cc02b8cfb1a4e031409788e11aea478e37e87b10dea0672898c13f001a060c0c7818d02da015c8f182d919f6373c10b8213043607f4062812f1b1e349c6e888e11aea01c492c83490c2a374c6e684510aa2026c89881a4a4b323846ba80b50166029c33d922f0c2a374c2f88dcb24af46d421651e3831a442c8f182172299478e885818f198a494c0c68caf04fa060c64c80c502da02cc02b925501361b1c3e986bb225e478c620512fa216063c6629253031a32bc13e8183193203140b680570166495404d86c70fa61bbc0aa8c73026a084c897525580e201b465190f91881494e33d8449089a32e41fe8cb6a4a308fc03f8c56a49f06340c18cfb025e03140c78dcf02da015c33d924f1912036408b84b71b920ff46e580730892026a927c18d030633ec062818f1b9e05b402b815518ae01b404d8449088611348d78dcaa29b363c16c8ca6a25f060c885816d193a32648a6912ea49b05b405080b30d0209a4677914d05691bf613b81bd00e21b3437e809b040216643028613220e3832925c28723e944ee8b286e88d33004c04d86990d2d048e3228639026a04bc6438cab01ca017c090812303220be268fcd1f1ade01e489d42e785ce1c92924ccfb06b20c3239bc0e524811cce0de8733066e0c443448ce90c2a33aa399c7330e6e1f0c3c386fb0d9e080404d859908a2441c923c2890c2548ae9158cea91c3071447052458d1218546a0524380be048a920c05f03260482915c3111b0d489e2168d94a29f017c072914e8e931f0c3a4521183de07cc8f4c1c504cd44560729114a393017c8a7c18502411d5639c8754a1f301d412c8238a1c3464c04d50d58096096c0e281eca10b1b2404d4d0b86ca0c32672c09b08ce42143634cc18512185a63ec0c5017a33c40a88c4c98eb036c06c8cd1221632825f7cd6f143b0c446c7497f80f221924b1cb1d06a5238e06982b491c301e412b823a8d4f04ac35348678de60672413c1c321f1203e6858cc08fcb037c3e4c12f17d51e3e02f8191023d1c3602b80bd0e191dfe13081668e5704ac643470d80fe01ac385d1cf0d7d18c606f81148adf146423885210a0d11d62908bce83ef03540fb435180c246e2167c18d050e0d0a0fbc18321d60084016910b00ee191431c913906020a1410483350171024e0488268801b06840fb8093059e18c423a856f06a20032383c7050e07089461f87cc86a3442c03b86810c8a18e40cc818321d60544010921b05f60c040fc886504ce0a5c06a8365050a02e410483350b9e089438387030e861f2c3e8873f0e0a2c6c19483508e0b193c5f744758c6207dc03b800d030643ac0a8802d08e91b4e3408285056a028406990eb01ce05aa318c6310126) (ReplayFast.packedGroup 6 0x1ec46a186c10dfb08e436dc23f0dd11ad60cc810d041e065c09780c502da02d405980ad00ae1a0433d82d919b631f403780df02ce1b6c0ce836b0de61bd487c87c30f6235d434d86b50dbe1b343b58277022e026c29d85470dfa01ac00983dd07820dbc1e98dc88dfb00ec6e3842f1b9a42246e541198692046436d86fc99df083c66d80df00de06640868197025e031405a80ad014e015c33d806b0d621f4c349801306de10b429d8dcb0aca0dcc1bb8dc71b9210241e94c7d8166029c0da81bd24191b6e169833f05b204bc062816d18fa067c37987c30d6a1b6c6e683dd016a02b41f583f71b9248ec6e34c7d8332083c169833f021a065c33d8ac08db71a040cc820f02ce0b4c19f82d919b604340cb851f025e031402b806b0072085c36d914c98eb2b040cf46fd86920464169833f0646353a374c03500fd1a9e2cc8612864b361c4708d4082330d240cc820f0d02059c19286a700de1a040cc820f02ce015c097816d0d4e18c410982170dbe1f0c37480df016604640a285030db6347c6cf822d032a2fba36dc0b321f248bc69d8d1b032a0c4469346a7841e02cc10b82130df9046609780c5041e05b402b867b0d4e1ec437086f50c6204640cf8ce10a8e0ff429d8cdf096e339a353c199025e031435b86db0d4d1bf691a8cd48db71b343408199041e059c062816d0166029c02b867b00761b6c1fe842f0122375c6ed8239088235dc13b809a8db700e40598d31042e1b6a353c681041e059c0b280b300ae01ac10b82130d4e34c436dd22f1b291a9e02480b5014e19ec1fe842d085e34ac04890f0864b1a040cc820f02ce04bc062810d02da015c33d8cd100de037c31886db0dc21b7c3e987b10f861ac436686e9028a0c946ac83fd085e355c6ae8d5307d600ec035432580de05b432286390a06358c0ca83011a9e482c192841d0135083e0b680b50166029c33d86450c72442c0c6818f03061bf41078d170d4e0c0463e8d4f1ac633c4937926b1a8647b411e823f006210b46ac807318ea0d2c5618d4724c243e43d88c4d0d8201fa63ac12f24de31f40ce8beb0dea31d43d88c7f0d820554454c07f18991a9e1078183031e02d4059897f24e622a488386a6915301c40398cf323ca12dc2b08d810aa222a2353d27312fe345c1078183031e06340b680570d4e35d467980c5025e44c404d86cb19de1f0c002916ca26325fc67980b501660a046c386130b8215846c08d7b0aa212dc1998b9c99df083c0c1897f19e604bc062818d1aea49cc05080b30d8e1f4c35d86ef24ba0d241a58d6f056a49ec63cc23f00fd1a9e1078183031a442c0b6805724f244c4353812f19f631e413c803501361b1c3e986bb00fe08fc122927719dd44c693c8d17041e06340b68057226200148b5811504f2459a898c183249a44c40c6924d24fa49cc09f800d02da015c04d927b046249d293ec27904de363a926d273027e00340b68057249a49e493d8233013549ee68b820f030605b402b867b0d8e1b2c36687d30f861ec437786df022a046406c8c7924c2067c293896698f3311c0aa8c78a4f3060c931524d92fe04fc006818302da015c03e80bd24ea08fc117824501361b1c3e986ef249a49de0e1847703d949d605e92731a2e083c0c6816d016a02b402b807f0e1a1afc35e83dd0f861f5436f86c90232026c25b827904f637246e985c107b149ce4bf8d17041e060c0c7818d02da028405980571b9e34346c180c5025e01c413c927301361b1c36587d30f861aec37786df24ba04541a4834b000a03646cf8c93056a055411f807f18d149ce0c7867b225e37ec1fe8def0882380a897c0b50166111c2258def1c1a44062e086129a2f345c0c782d30dfa358c8808d3b12fe360c09f800d016a02cc05680a70cf608841038e0b006249142168e0d0be237ea68bc20f0dfa060c0c6816d016a02cc05380570cf644bc63e8d4f19e204bc8e0926f24d6350c8f6823d047e00c40e2842d1a2e356403992730faa1af403f8c4d21f208746a352738d921bc404d832b033949ae37e926f2382083c0c18cf1025e06346a78c7d027e00340b680b50166015c038827901361b1c36587d30f861ac43a8926b1ab217c46b586130b32460c6ab85af1ace01ac2008d5ca4df00d401b8c4d02aa31fa936c05700760fec035526b8dfa470410780b5014e015c33d83fd085a355c1b7837f096e0f1c1f28d52a38319ec8e0512f816a02cc897910788a2110c2269107249f184c2e08deaa25f25fc107818d225e1d443a987c30f621b2c370926d24d635d4927827b1ba608849228dd0a4d749b489787510f861b2c4bf818302da015c9378cf3018a08849358d8500e6491404d92718502361a937d12f0ea21f0c365818302da015c038827924c6026a936d12f0ea21f0c36582d3030606340b68057220249b46938cef00e209e4062809aa4db25fc8808d1aa25f44bc935c97f05a6083c0c1818d02da02d405980ad014e015c33d8207006210b46818dcb1afa0314097807104f2026c36387d30dde4956191819ca25f25fc169820f027e003405980ad00ae44bc2f891011a3608841068d850b3216d48c18d7aa20302cc0569100a25f0b4c10780b3015a015c103820d038616648c1912f1bee35042da82211c1d44be2e092451a5e08846f9420f8dfa04fc0068183031e0634885816d00ae)))) (q (q (ReplayFast.packedGroup 6 0x34fc69d80c510b2110c6cc4859841e07ec69f806f023206143008cf5188205b402b86a510b134fe66a8ce98c2a33a267acd1119e9216605a80b303f6184c69d8da10b5e364c42c8d989a771854695cd3f11c20c446c24d2383f604640c882170436363c64bc6151ba131060598119030a06441078681192e09f413882771aea31046c74c97816604640c28191041e1a046a7827904e6350c6208d4683f704640c881fb15872b0c13f82811a9d2b0e6b5827d1ba507ee08c81910166029c0fd8d6b1ba62b0c6c3823d038a084c6a04ac3841e0c4467541fb8232064420e820f03f6358c6e78ce71586375a63ed16f1bf5317e9348dde958702cc053823d0e6707141098d3a83f707ec08c8185032205b402b86810cf6114462f836b0e6631f4037809b0d961f0c3a88ac31a4633c46a78d591a8e1a2464b4d238166085c68fc2131a3d325e1a58503160931f6107873a8e67317c10787330e75317e22881fb041e05b405a80a700ae19ec62f800d19a231f48a98cd3053a026c2f883fd085a1b2c8ce8cdf06de0dfc3e18cdd0ea249a263ec20f18e723841098cce98bf04640c2873318be33c4109926498bf11440fd816d00ae01bc04d86cb0f861d443998ac30d9a1ec43c286c70fa61aec08c81910166029c63e868918e6140c6be823921f208fc3748c5e98fb01bc05980a71aea08e487c823f0dd2315a639c119030a05b429985511b02083c0598681188343e40b34beb8dd23122561c0b50166029c02b867b083610b4018836f06fe08f46bb8d4315324792399c1fb0e652a662d192688e67029c05a867b023206440c2845102da015c037809b0d921f543ae8733085a0dbc1fe86cb0f861d4454c8cf11a0e34041f5917e9533046433d819108a205b402b806f01361b243ea875d0e660ff436387d30eca0c446e68dc910b315441f584608e6701bc22883111b96140c212c5f1084907ee08c818524c5046608c80b3014e32840fd8ca3047a07141098c9c83f7046465081fb1996085c10d8ca70c2a33220fdc119194209dc20e8cc524a6083c64b806f02da02cc02b867b03f632e428185f1178a1a2465791a31932031404d86c90faa1d7421241fb83f6083c64b806f02da02d405380570cf60ff42168cb706de0dfc2d18cb300760f941e4874f0ea21f543e186970d96004c04d80db018a02f46398c9902b6310220ec119041e06540c98caf192e328410b8213194e32744708311194507ee05980a7036a06f411e8ca28233191431c810d023207ec20e8ac306420c0416c827d041e05b405a8057042e084c10d8a99199a34ac66c8cd5199e0d94470923710b21ccc6694a998426085c54c8cf50622499254cc213042e0b640c48ddb01660c4468f8beb06ca1a6c54c852503522a425f5cd7311c2348a561c1fb0232043410780b3220e2b0c63e8cfb19b601bc10b82130436369c6c7836517d531f6059810d023207ec8d1821718f9107608c810d041e02cc20e910721e2336c8d18ccca20f06240ca8cfaa1e301bc20e834903f6046408680b31586085c109821b17d6468c63eccf9249233d25f5c16d014202cc02b8c7d1b1e349c6e882b511c248bc30a9259047e35d462b8dd304ee02f422891d48f771f6c3dd862c9587373c8d18d0c883b07ec08c810d041e191431c832105b20c04561920b17d634ac20e8ddb842e084c6cf8d3b11c2375e1888d82883b0b6413e818900de10746808d0702da015c33d80c907d6110404d86c71aa71f4c29d87650a8e119a20ec18900de05b402b867b07fa340c29d841d0a8e341c064809b0d8e1b2c3e987c30eca1b7c23080690c6134ae673818919992fae16c8321021a083c28f819715860ca40d48acb0a422af20fdc119021a083c05a80b3014e19ec322863919a233c48d181890602353c6b181fb0d6a140c6ac842d006208f43bfc3111a851ad61918ac283f7046467881891ac64704059810d2346353c32286390602083c668806f02da02d405380570cf607ec6a1823d047200c411f842d1ab2140c34d82af1a8e031c139915a8d3719ec5478331160907ee08c8cf1016604348d18d4f041e0c44668411982321ad40fd869b0efe0b4c3928d4a8eff046435a81fb23661f2234dc6b5032a04640fd80b50166351c30d86130d361dae1118d668d37358c0cc85af0bce35742b08d570aa212dc1f58b2c83f70654062820f02da02d405380570cf61dac3bf8beb0de61bd43e187b10d361b7c3668d2b042e07f40fd8cd51b3e01bc06f809b002611241b792269a5704bc062816d00ae000c0028117042e07f46cf809b096e110c22491af1b292fae0b680c523891dfe3b582d3032a1c946de877f0426348a3bfc20f19b201bc09780c502da015c4708d73224e09dc04d8443089211348d78db08ed7065409780c5041e05b405a80b300ae085c3f2800d0426335466788e123c6334a35ac119025e083c35a876b17d6336a3b5c6b50ed6085c08c812f018a09f410d877f17d6083c05980a70472454c0b68057001a33546748cd3037a18546718ceb088a17c404d919d0d96477c100477f8ed61ad410982170232066410786810fca33543bf8cce9a2f0abc1b54beb81be2faa35ac1190d6a1dae6a7876b189a083c66880b3014e0c446a1823d21f207148fc8d468ed7083c668806f023204bc062816d0166029c0ce86f50622) (q (ReplayFast.packedGroup 6 0x65428f816d0cf60c446208cfaa28f1b2c3e186df0d8e1f4c3778195023225fc6ba91c119e544c66bd83111b9144be8f2844b1b0d35de8d98d76a20b1d34107811912fe454c0b6805718ea37cc8828197220e0d0413d809b0d8e1b2c3e987c30dde1b7c8978cc5228e3432897c11912fe1d3463a820f220a065c883834104f637cc8a9816d0cf6140c89883fd1a0644bc65c51318e9a083c08c897f22a605b46808cb7225f04bc8945107883a0464107819722921d3405a80b3220236b2882c1190e9a25fc63a8191062232ca6f9c0b5016619ec6f992571bde44bc8784df3a20237bc2218dea9aa719ec8824d3f8e9a046405a80b3248a44046f78d011be634fc6f54cb38cf637246e783fd0a06372a63ad1e50a06360a3a6c20f023225fc8a9816d00ae1d348bf8c7519d6334c91d827b013531d663a917123721d3408c897f0cf606640c38d531aea374c9268caf096e372c2f88503171d31d68b891b922fe1d34107811912fe454c0b6805718ea32cc04d91070cf6065c91a8340996745c48dc841d041e04644bf915302da1b243ea86e7028a037c8988cae98eb45c48dc917f0e9a083c08c897f22a605b402b814318ea026c6599107832a35de6ba827b1ba532ce08c897f041e05b405a80a700ae19ec0cb834104f633cc6518d83096e140c9068d7d0dc210b43d8836f06fe1d4c1e383e51aed31d68dc816d0cf61b1c3e986ef1966147c0ca9107188331040978c7499671b2c3e186df0d8e1f4c3779171083a0464107816d00ae065c8a48cf91966451e097819d228e18c2659d17122fe046405a80b3015a029c33d8cc50a0632e421691af06fe32ca8b8d1b922fe1d34107811912fe454c0b68057021a06446208d751ba609ec04d86c90faa1d7492691711b954936107811912fe454c8bf816d00ae46e43a68dd31aea09ec04d80b5016602b4053867b249310b48d7837f1b8d48d613d8ca31b0612dc5c78607172546e68bf874d041e04644bf915302da015c8d9809b0d961b343e187b10ea21e1491d92350312061408c897f041e02d405380570cf648ac18891b91b02328c6c18d7d07d612dc216836f078d14d691583111946360c34484b70a6948ee8bf874d0232083c05a80b3015a029c33d91e3085a46bc1bf8cdca46b0c4491a5237894a13e291ac20f023225fc8a9917f02da015c3a691b301361b2c3e186df0d8e1f4c3b286ef1b0233cc1f591c124ce360a913c3eb025601aa907c12b022d483602b812f022d482e25b8cb8a3c704644bf820f23ab003414e8ceaa38b17c421351c1841e04644bf8cd302da015c0c98ca3025e495431851b982da06140c48ca31b0612dc34485030a6946ce13c9270a35f1b2c3e1875106de00c402b83e524b60f228c8c2d3040d45fe3a6811912fe083c2278ceb1b0e0d0469ac3111ba51d3608c897f041e1d3422684411c063604671819518bf0c446e6474d816a02cc309859902324914107897f22a605b405380570e9a317c70383eb22ce118a62fc74d016a02cc3098599041e04644bf915302da029c02b867b07e2459c69a8c5f22fe0f2c1e484b706de0ddc2168cb9030a340a8bfd15302da1d443e186cb013609e42318d8098bf015c05380b502da04644bf820f22a602cc30985990e9a0fc48b3917f0312360c62f8e02a2ff34d402b80a7016a05b408c897f041e454c05986130b321d341f8916719e6341c62fc27908ce026c2a386d10eaa317a69ac057014e02d40b6811912fe083c8a980b30c2616643a683f122ce19ec69a917f08ce151c62f87510f861b2c04d82790a76360a62fc0570cf60f241bb853b18bd45fe3a6820f023225fc6c0831119c534d60cc8057014e02d40b6811912fe083c8a980b30c2616643a683f122ce0c8420e80ad0a3e065c93382211a6a36d417491b8a2cf19ec3b4876d0f861ce43a886d10792026c1b7837704f2427e2168d7c99eb454c6698ce304f233be2a88ce48e9b107408c820f0e9a336c8a48cd88e9b107405a80b30c26166408c92450c020a5c0b6874d1ba2381c0c38191032a0fac67a8cc9213e382a3a6c0b50166184c2cc805707e233bc6a9916719f637340c28caf096e0f2c867874ca2cf107408c9149030e33e26a9d1071b9e061c6864cef87e202d405986130b32015c33d91670a3e06546208dcd19de0f246a9874ca2df2b042334cef800e00446775167883a04648b38dcf22db45246de516787e202d405986130b3205b402b916d0322459c84fc0df213d45b605a80a70cf637342a884670ed21f0c3a883c906de0ddc90751678332107408c820f032e44c68a48caaa24f473c3b4509f80ae04bc25b8117213e0f2a62fc0b5014e015c33d8dfb07fa10b46f7836f06fe317a878c3fd1bf5108e00884229bbf12dc8df4ddb8f8645b220ec41d0c35368609786309acf46446fb84471bfd31066e78193195d2166363809a883b0464922861e83f749f41398d748233083c0b680b3014e015c20e811903220614620885919a233c46a78d63238201bc06281fb1a8e0d2c8ad823f04721dfa0fdc119030a216467880c5041e33440378c4102da015c20e8d632382026c36387d30eca07ec30a8d671aba34fe2a8840108cd216642c81fb083a085c10d925f1b3d34ee36487d50dce0512691cda10b5e364a42ccd2303f6180408c8185041e085c109821b19ea) (ReplayFast.packedGroup 6 0x2a6600f81430d3a1f94188807b0cf602dc216837f06de09b492b817b00de015c04d86cb0f861d4454c82870c352a6600f8d4100ae32cc6a78a991b8d1f9663a87e51bcb031406380c91b9a36646e9d1391a0d1f9600f861b003e495c037817b0d3a31d46a0827b00ae026c36587c30df61b1c3e987650cf6050c1fe92710fca01bc0bd827b00ae026c6f28dd28fcb19ec1fe81190fca49ce6e4834306b236b2938d2731bd5379636387d30dde04646f28d019b9249c489c85511a01374e08c8d4f1ba60d0a6f2c6cf0f0e1ecc13d8de4a4e709ec08c80571aba37340de85a3068e0b4c10052719b920d0c89c83490346340263ac3110d393126069843a8d2b1a5421647e587d61494230469d803e046463a869d12fe35d414883470686186c16982f3069244e465187e519e51a7663a869d18920a3414192699a9e37ce10b8d8e98931a7400f8c751a82050c08c926918922b0c13a827f0686351c6e9c3591a95312603d823d038a08e411f925702f601bc02b809b0d8e1f4c35d8c489a830d046e9469d98ea19ec0a183fd003e495c0bd806f00ae361c6a18d7504fe37cc934869d1a8137ce63a8d75050e494a6a0c6df02320d1c16988ff194647f46b94c759a8231d4141801f0c3531d60a1807b0cf6350405b842d06de09b463a8df31b01350600f92691a8225fc63a926b92fe36041f5925700de05ec02b91b3219d49a606380bd019236046cc90f918c5350600f83211586050c03d925702f601bc02b809b0d8e1f4c35d8d4124d208e411e823f038a312630d90f90dd231341098c48a4d31a2400f925700de05ec1908ac300ae026c36787870f6631d46a18de58b4618326a0c07b00de04646c38239047a08fc0e28d411bca00e40418c6ea20b026c36787870f6618320a1c01f0a06050c8828d7d0622372c148828723c54996142861aa20b0a0c30d41438a0637e4064801f1bfe495c0bd806f0232015c0a18d7d04f6026c36587c30dbe49941888dcb068e186c16982f3227244146d08d02a4cb04646ac83111b960d0c931c2171b620d646ca52619b3e085c6b1525d887e015c1bb925ca4bf015c92ec3eb0791496e1ac8dbca4b309e4867c09b219e1b1a399c8650e65495606380bd18a5494e6b7924d842e350a922cd5d23f7085c6cc51e3a35e36528dcc61f1b2a16c48d7c2171ab1444685783592221451e6ab9107842e364a6e2c4430192107602b83eb08ce14841e5414380f2219420e401f8286371400f9147052a441c6e75147998a04648838dcf068e0d0c16983490f9234348928dbc9a7f438403f4695804a02e200fc01f00de19ec69f807b08ae10b41b7914704da0a546e686951965451e69f807b0cf6115c216837f087600948a3509f8482006a69fc01f0a0637140a18119220a372c14a834706860b4c1a487c91a0644946d8401f8a0619ec1888d3f0046007c01280af016208f484f4dc59b8a441c6e7829523fa36f2883c3111b0601e4432828f0e6708f43998d629b8b017c69f91af19660a5408c834323fa140c33d910700f6115c21680b906fe0acc6e2843aa35f140c02f8d3f0cf6441c03d8457085a0dbc8d7826d052a37cc6e651af8a06441c03d867b08ae10b41bf843b00be451e08c80890171441e6e5829523fa36c269fc503062234fc63a807910ca0a3c11e81c5220e44be03c828f047a00c433d84570859441e1078d589a7f0c4428181190cf634c403d8457085a00c41b7837f087634fc6f98d81051e08f26f9c06f0d2b03241f586949a7f09b413980b9047a034c6b74d319afa01e4432828f083b08f46ac81c5041f084c6984119841e1074064811919c534d64bf8d8098bf383425b8cca988319ec6ba8ca31b06361c25b868917251d364bf8c5f1b01046608c897f083a03246c0874d030e317a3a6d263083b046410780b5016619ec3a6841d19be0ff488091e2883b1d34107811912fe454c0b680b50166015c620841d030a061c0c491711be6026c36487d50dce1d7489891010cf644c41fe8d3f1a6a0c448834d3fa3ca328c8a08d82883b31043a6820f023225fc8a9816d016a02cc02b867b083a06540c991711a7e46bc1fe912f228e1b9c3ea86c92372026a8a3c14501be47ea897c0b3016a04643a6819522e2083c4bf915302da015c8979147013547ee1888cae9a7f02cc05a8119083a44048d7441d823225fc8fd8d3f016602d43a69171068209ec20e923ba29235ca8fdcd3f023210743a68df31882083c4bf915302da015c04d91fb229206441a09245247633e433d83fd041e04644bf915302da015c04d86c90faa1d7436387d30d623104655812f249a47146d8524d816a02b402b836f000e0f4c1ee806aa48b1d346d6523b823248d64bf8d72a3f71b243ea875d0dce454c0b6867b028a003c8fd83111b92374c1fe91c51b9547ee36487d50eba470621091e4a2ff0ff4883c4251b9534fe08c874d1be6083c4bf915302da02d405980571a7e441c3b681910e7245c4368c6d1013531063a6811912fe31040c3818919660c4463a5105998a140c65c4c418e9a046405a80b30cf644140ca9171188245fc8d783fd220246e618891faa35f06543a6811912fe44c28bfc97f1af644048975171a2e209e413d8dc92202374a8b8c97f1aea35ec88091b29883083c08c897f22a605b402b809b220a451c36387d30dde))) (q (ReplayFast.packedGroup 6 0x1b9c0bc86ce98f319ec6f78df70d1222f41888d7b0eff0a0c62e4425823219ec92d828900c60ff430a8c5d084a1dfc0bc801f00de015c13e809b0d921f543ae8787080210846fe478780ae433a212c17900de015c00784251a861e1c13c809a98bb01e411c87b3856202e23c3c01f00de34ea212c21b042634aa092c535003e01bc02b867b015602dc21e81251b9e37240bd83fd08b6372c5618d4101361b1c36487d30faa1aec3ae8421000e1e1c2128d748f0f340492882388d9f007c03792a0824b10f429a801f00de015c33d817918ba2b0c04d86c90faa1d7463c83fd024a0c44210929d23c9049629a8057003e317421e806f02f22b0c04d8c9d18f2046436487d50dce1b343d887850cf60ff4092929b07ba1b3c3c387b30d961f0c37d80b106de00441eb859904020cc4306412582f210f40378d631ab235ac34485330a8e15448a08cf1024a328294dc6c70fa61d9421e846298f334bc6ab4c5d82f210f405b80ab00de115c22d8de71aae09f404d86c70d921f4c3ea86bb0eba108400383111af6340411c8c7918b934be1888d7b042623846974535803e01bc02b867b0c8218e41de844107d614d492d8ac30b9a4a6c6e78d4f1a8205ec2d1809b17821b1c36587d30f861d943a884670a4e325a94dc3bd0a6a496c561844100de015c0bc8dc4a5331a245e04c9d86220c9264bc3bd078e0f2c1b7837722da46846ff453587d611041de801f00de015c33d86410c7214d46e78d4f02f6325c6a08ac30b9a168c04d8bc10d8e1b2c3e987c30eca1d4423385270795325e220801f00de115c6e583770e9e49742ce8c968e9f1d3c399c7d50eba108229ac44100de015c0bc929b1586026c36487d50dce4a8c29a80b1003e046494c453580de05e402b809b0d9a1ec43c280b70156007c09f85350e66238425b8c9d04263282951c6cb0f861d4436487d50dce05e41f58441003e01bc02b83c72543003c0a24125814a02c43228639024a06cc1b282f8a53f015c36587c30ea22fac1e3529b88ae05e4220806f00ae4a6c04d827904fa350c94ecd01086d4a6e22b80b107d6110400f811900ae1b2436587d50f861b9c3a88beb078e497c30a9299199333242ce8d63096e3282664ce0b096e332294cc12102f201bc6f2c0d702892fae1bb83111a61007e5f58de5003d4a5604d9161022d348e14a86130c3e173c2d78d230283085c6ab401f803e19ec08c81410a8949ce09f816f234e33ec91dc2f3068d45b633d8c5780f610b20a0c01f08ba186c08c80b717d6007c22c9273003e117430d8119016e2fac0a08dcd11530d0c1ac8db4828310f40378beb003e11746a088a904f6015c0a0809b0d8e1f4c3b290f89153007c22e88a90c35311e13a827f1a8d22a65f588a912fe48ec6ba48a997d6007c22e8d4108aa10f405b80ab00de046402b9295252e22a46808d751a8644e413f916d23d6463a454cbeb18ae22a489c816f188d4a5e03e8436a52b35f46e58239055e0d0a454cbeb003e11746a0843d18a2313413f88a8a52700d404086bd0faa1d9c87c52918a3e466a947c4591bd52fae5f580bd0192031c6cc928d86224a22945c061050a02e2944cc631a02360292dc6410c72496a93bc29324ed4a1e22a8119220e4912942c3f708c14a0e03d867b189310b41bf8025050a312405c510185264402883c6410c720a243099197220d4a0610b821b1a4549fe30a821b1c0d49ee22c845d1bed49e61f58df897d70c445f552778c2616c430f525b8512184c883c6150b9143fe22e8e08a1f319ec8834beb803e2fac33d81190ec12fae00f81190d3a43fc87c828102f2007c037811900ae19ec04d86c70fa61d945f5897f24b645be4bf867b22dd47ee08c9180a2df3604883c3eb22dd2fae87c828102f2007c93a88a917d6007c88381190cf6439c6ab5107823219ec873910697d70a040bc91e300de046433d8beb1a8e47ec05b8544a3f701e411e81c523f12fae02b809b0d961f0c3a885a324ba47ea454c079050623846808239047e01bc02b809b0d8e1f4c35d8beb0072084c4544beb8d8e1f4c35d806f17d549d6140806f02f2015c04d86cb0f861d4408c867b1afa350c8b6925ba1ce35ea8b6c5a324ba360287cc01f0d3a43e287fd1971acd43e66c3807910ca35ac87f83259b0e01e44328d6b04260c926e9c27304fa351a36dc28f0c2616bc30f469d8cf604640a1c45d0a89007e00f81430d3a1b6c87c8dcf18d331a46e950f9a1f201bc0bc867b07fa496c7068def089e09ec02b809b0d8e1f4c3b284631c051b6e0a1869d1b0601ec4328d6322da1b6a92dc67b07fa37bc1f58e02a2db01ec14187328d3b050c34e90f98192380a680c28321f11a7600f81431bf61a746e78d011ba7358c8b6861a9a03050c634c6db0fcb0464143925b06851a760a1869d12fe375a34ec1431bae050c6b1801f1c1a112c037817900ae0a0404d869d0db7085c6cf469d80f21b1c3e986bb028601bc14190f904721b6c6344143803e1a741888143018a03246e68dd30c35050e00f861b003e495c34e81430fca0c446a0806f02f609ec6808dcd24e345246da4d01850a015c04d86c70fa61bbc33d83fd023234046e3c0571b8b026c36387d30eca32ce1f5846298eb015c54cc09b0d961f0c3a886c70fa61d946e247e58d3a1f941888a99018e03246e682871b31) (q (ReplayFast.packedGroup 6 0x4922299c12500220a144bf8061003e04fc08c867b0a66035405c88bf0d1248aa299c6cd0f621e14008897f003e3274344853306221544679420f87d60494008828512fe018400f806f0232015c318820f19f6035405c86e780ea01ec21b420f8a3e083c677463180220a1409286130b3225fc030801f00de046402b867b0c62035405c807b117e048c199809a8c63147c1f5801f00de015c2b08631062233ca318c67b0aa2499c4599166824b0044142897f023204941909139068e452493982d305e61b9c454834100de015c6b9827b01361b2c3e186df195618c40978cf89153116c6d646e7824a004408c8285068e0bcc1a18349064244e4939914912fe007c03780570cf622a41a086e718d2115445d827b01361b1c36487d30faa1bbc3ae853b0a8e2e2c6818cb9025e06925c5c37723892bfe1e3800f06ee046c65c48bb8022452491a46e787d6007c03780570a3e1b9c13d809b0d961f0c3a891630cf622ea454c1250022452422e8dbd024a004408c8285068e0bcc22e91390ac20c84939897f003e01bc02b867b0dce22a404d8233178a2ec42938b8e9153115c092801102320a141a382f3064244e493980570d961f0c36f88a91a0632e409780df096e045a454c6c90faa1d7400f806f17791b9e2b0867b19e6328c2a884b717150496454812502f21bf422c8dc8824b22a4008897f024a35dc00f806f00ae19ec04d86c90faa1d7437388b59aea37248bf8d408dcf00444bf81251aee01bc02b809b0d921f5437388a9003e046445a83111b0611646bd48b592fe0184037831123ca45046518de5024122a60088119116a05e40bb88a9195d22d6008897f024a35dc00f806f00ae026c45a86c90faa1d7457f8dcf08aa372c5dec37708412bfe008897f024a35dc0378057013622d4188897f1b061b1c3e9876522dd22d61f581250022007c037811900ae026c36587c30ea222d46a08aff115322a46d34aff8cf632bc25b88bb971e0f2c3018b92916b0c449358010915301841749229005a049a092c01112fe117422d86fd024a44c237ec17902f6373a107c1990aa215841074125824a00444bf8d730622369a092c45708ba0294008828512fe01840378057024a026c30786150412070c37e82791ba2088469346fd9b0a088468d4125824a00441f5828500c2046436381230fa616643b2820d05d2119c2a386fd06ca06ca37eccfb1a1a326425b929e824b00444bf801f00de015c0cc8561024a026c10785511b9e09e46c1420f8cf62ed45d88233066635d2092c01107d60a1403080570d8e1b2c3e987c30eca1b7c0918599041a0b4c17492671b423312091c6cb0f861d4492e925f17d6372a008c119024a004421e8123041e496c8cb86fc841f0d0492b844f2335048e21e8441230234aa008c011024a0a1c08c88a880230044092828702320d0c89c801f0cf646042b0812319e2358c2a888b32221048e89c820f050e04641a18321003e19ec0919111117e22ec10d87e58c9e41d2091c74f02320a1c1a1834902461f923a7c119050e0d0c1ac913919f1048e037805704fe026c36387d30eca1bbc2a881a500d2499a008c12502320a1c1a18359227200440b78cf8802300440928341050e04641a183591a960464092828706860d641a4913900de015c13f809b0d8e1f4c67c86ef02460672008c119024a0a1c1a183591b6a049489c845d041e116c143811906860d640088dac841f05ec0b78d0c80230494143811906860d646a5845d024a0a1c08c834306b236f4092845701560a1c08c834306b201bc00882770e9e36c41bb820f24b91d3e2ce8615055e08e46c2420f803e01bc3a7401187d60464143834705a6015c04d86c70d961f4c3e187650ea21bec107925f00220802107c601227216749338d10824b04946e68125003e046433d820f087a151421e867b0dfa495c706844f089643c463c46fd887a19ec92d83fd1c0611246fc420f841e04948fd801f0cf6190431c80ab016e116422e845521fe4a3c6ae8df90b9a168c5de8bc10be20ca493a8aff055e08e2107c1251aba049410786fd116a32741888e0300c6007c08c867b0d1222fc69780b905063602697c13f0d02034c06a8166916b007c08c867b0c8218e42e68c79193a168c45a8bc106221a243bf8d828dfb49fc6ae420f82f204940378057015602dc1078ac301361b1c3e986bb0622360437e9288841f05e4092806f00ae115c22d8df91aba37ac1bb827d01361b2c3e187510d9e0f241f8820e8d9f1674107c6151c0d0496092820f087a47ea107c20f1a9e049408c867b0d9e151264bc76508cd1b3e00f806f08b2117422a8dc91a82372c2d183770e9e497229ac7d50eb9083e0928119041e10f42208445087e441c6a9420f824a046433d820f0a89109603c828301710c9602b83eb192d083e0bc812500de015c22c845d1586026c36387d30eca083c87c8d56841f117422c84551a5e0c44037817900ae026c36587c30ea20c9493a85a311c249741074125803e01bc02b867b0a6a049469584251b9e353c6e4817b00c60ff46e58d3b1586026c36487d50dce1d7436784209a770464144861518ba37446ba840104ee1e1a695c67b088610fc63e4425824a14d400f8119084a2b0c63c806f02f2015c04d8d2b0622018c36487d50eba007c03781190efe4702695c6c90faa) (ReplayFast.packedGroup 6 0x4ac8b5800d00ae10f422b845d08b6372c6e78a1d1b91107e367828900220464340867b083e1e1c5c7cce3167701dc0a6802101ce219659d80b88f0f1b3c20f801102321a0433d8b8f0f0e440466f8077029a4a2c0738b3a8f0f1b3c20f867b24b60ff43c38075086d1e1e33d86cf083e496c1fe8063171e0a2430a886504f201c4008811900ae441c05c86fd1a56035404d86c70fa61d945de8dfd08021e1a5dec6150d9e180484484630802382c2a88d10971f1b3c20f886504f201c4008805708820fac8fd8b8b8dfa433a367c011018a02f40648d0718c60544671441f8022117437e845b08ae10f405880ab10ca09e4038811900ae19ec04d86cb0f861b7c20f88b50d9e338c3c2910b029a32f406b80e715ff12dc9078c90916b004408c80570cf6337c885814d196e00b406b80e7191604ac08a82d324511b3e008811900ae19ec35a8ce11bf6442c0a68cb901ae039c25b920f1919107e432807104f2004422e86fd087a015c04d86c90faa1a5c22d84570156107c45a8d5d0d9e37e220fc0710022003408c80570cf6337c6ab8de7029a06f420f80d701ce004c01b8c8a916b004422e86fd08ae10f405581190cf61ad46708dfb1ab222ce885814d1972035c16c8dde90cb0a2400881190d0219ec45a886512fe360466988b300ee05340738aff25162cee06980d502d52bfe0088cd32216328c33d8077023205340738c81025600dc006805708ae117422d87551b0622a450ec41f11ff0fac25b806b078e22de35086b08e9f004408c867b19b635d403b874e90cb22d414480110232219492d861300c60ef42d78c5d23ca36046a18d8500e610fc13e8401232e1bf43c34865916a0a2400880ab08ae117422d886511521d5437e827d0d9d22d605e80c925111b3e039843d0022015c04d86cb0f861d4435a8ce30f0a1b3c8859183197922a600881190cf6337c3a78d7a90cb004408c867b19a21d3c6a147558022046433d8ce11afa1d3e8be814c8dfb05f40c08cc52216339a35ac0731b8d049602b8073231e4972008c011018e03246cc8125002203143a741258022032405e80c71b324a346e6401f842e470a008c6fd024a007c08c867b002237ac1fe8df90892466a008c011024a10f493b801f088e11346fc92871c051a6e35a869a8e9b19ec63e47339b0e01e443291228dfb049400f867b1c12113c22586db9bd60ff46fc4533a2ea368a092c011024a186a213c3fd0b99049636d8125003e004408c8295068e109c137853305a601bc6ae82f324ee32f4399878501be05dc6ef4427803e34d421346db803e1d34213469da38e35aa299c2170249109e092801f042e3572092c01f0022366200fc01f0882111421f8d2b0d3a354a091c67b22e5007e008861b003e004408c8123052a0d1c092927705ca22a2092c011041e0494691420f9b26116c8808d228247007c008812312fe49dc22d91308247007c09184270622004400f8123024a493436d9146824b116c0a041238022364c22d86db17dd007e008861b024a0fac008801f0cf618040918321052a184c30f85e70bc6173c59f8b3b167a194483a41238022049493b81190cf614cc091820f0622109e10b8d4e841f004450e41238022083c0918dd304e2353a091c20f024a01bc02b809b249a44bc14786a70245083e0088d8f1ade44bc45b41258022186c45a80b70232117409286fd2476455a092c45708ba22d44bf80b707d6004400f811900ae19ec0928343068e0d2416982e505e6083c213826f0dc608cc5c7442787d60044037805701361b2c3e187510dbe2bfc3718dbd084e482a371cd9f096e329a107c3bd1b0635f4651837711fe12dc3718755078d04961f5801100de015c0928457116a25fc008801f00de015c6ba8d6f1afa09cc10748b5802222d430d48bb9586311c87248b58022117445a817b24c122d622e801124c2004445d822d116a22fe5f682771a8d22d645d8119016e22d41a1834908ae0fac008806f00ae026c36587c30ea222fc21392631ab1109e037805701361b2c3e187510d921f543ae801f06ee49742138599046245a245fc0b700ae36541bb83c71b1612dc8fe8ca6917702dc45a80ab002201bc929823d038a22fc45d827123f122ee05b8011117522fe05b80ab02320d0c1a49253047208fc22b805701361b2c3e18751117e45a42cc821724ba356245fc0b71177347c6a348b588ae004445a9269116f004400f806f00ae374c698820f81360ddc10748b587d600440378057024b49f48674011823200444bf8285024a10f445988b7249e22ec6a0844b116922ee92b81192522375a45bc8b3087a111c45ad2831bf122ce21e8441088a10fc6a991012506379a40fce090e67116c6f54125824a004493887328f0b11747014733824a373418881251a6a0042318c09b041f1ccc364412580220a1408c867b024a083c0bc9273227214ce2a286fc841f083c45d801102320a141a18125003e19ec88882af116e08c440f420f824a004408c820f0a6618c46e791971b9118c64bf81190cf615146eb453380de015c0928011050a083c8b8809b0d921f543ae897f003e19ec3188533116918c6092801112fe4404898420f824a083c008897f23f6375c6e7420f824a0044142897f00c2007c03780570cf6083c6bb809b0d921f543ae85331aea35045c58dcb00f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc9604181190cf6151431c83330c820ef42e68ac30106004408c80570cf61bf4192841b00f610b4017836f06fe43ac66e8ceb19ce46741f2844f0d120f2446e87510f861b2c367809a864b18e41998641077a173456180830022003408c86451ace0c94454910b0f0a0c04141841d00e222d42f891a11bf632e4344845e916b19ec03b8119029a035c88580110dfa332c62f8d6b05b246fc40fc0c5017a23fa192c333077a359c00886fd1586020c006811900ae19ec32286390192207c03b910b029a1e1418080d701ce0a0c20e88b500e2026c36587c30ea21b7c192841f096e455240fc0c9077a359c0088ceb19a233842d181248f0b1a0433d8b3a8db700448ea408386660044006867b0106219437e878512fe46cc5d3881f1b0217c436d4ba7816225fc454910b0cf602ac08c814d005a035c432843d24520b4c3678e03197a360425b8071237d2a6665187c919e522a60088ce28f0b004404188650dfa02dc0558333023219ec561878519c6442c0a6802d01ae039c11e91ad0d9e0a72432c0b70156004400681190cf643fc22a8ce31bf205342f8802d047a36023c2c639066619041de85cd010600447048ce31aba380c2d1910b0d1232f422fc4b7174d107631c8641077a17346c188650f09020e21e80b7016202ac19980110232015c33d80c9083a22a437e8a9912fe46cc041910b029a00b406b80e70412117c20d83fd23ca32dc64580710256026c91486cb05a6376a22fc45f171f16d430b4a998022107445486fd06662b0c54c48a9816e02ac008800d023249ec8cb8455115217c46f34a99819210f405b80ab0232015c33d80832216053401680d701ce08f414e841b07fa47946ab8cb7191601c416c812b22bd0a7621e8011001a015c14e807101361b2c3e186df083e17c46ac8cb9158e323220fc057199632545638d6a853b10f405b80ab00ae1d546a18ca300e60b6404d916123b9020e064843d016e02ac008800d00ae19ec66f8ceb07fa0a7467088e11a0208e40398ccf188608fc04d80392326020a20ec0b7016202ac1998011001a046433d841f2216053401680e7047a46cc34e82090b32107422a8b8b0f0f0fac064843d016e02ac02b81250eaa32e46468071006e04ac884441d8666107c885869d016219ec0558119029a00b405b820924520b4c2cc823d23660fac064843d0022015c37e8a9900221bf405b80ab0cf6046420f814d005a08f48d980e701ae442c064843d00ae1e1c038809b0d8e1b2c3e987c30eca1d4436f841d198a476c6494787816e02ac33d8119083e0534016823d2366032421e80110dfa442c6c38d8319461a2425b88b118e91a7605b80ab0cf604640a6802d047a039c06b910b00220034322863906021e1c22a869d171705f46658cb9116717c4651469da366032421e8011001a015c459886500e2026c36587c30dbe1a7402b85a319963254563c2d923b522ce1de86390c821734064843d016e02ac02b81251bfe35643aa8cb9191a06f403888b28f0f442c3228639060202dc055867b02320534016823d2366039c06b83eb019210f400880570dfa22d43c38a99988201c486748ff9a26054463748b580221bf41de86390c8217348d980571c1a360c6b18cc5192601c42d181bd11670b64095915d15a11e1e8d980c900ae1e1c43280711b8921966c385a31a851e1e1de86390c8217348d980c900ae1e140388a988f0b361c6a18ca30d120b64568441f87d6032421e8011001a015c6758281083e25fc8a9829d08aa2e2a20fc01119d60ef4006867b0c8218e42e68cd10b461e1414e845519ce107c94c4785802231ca20fc01119d633442d183bd0c7219042e68281019210f402b86fd19ce1a2446e8a988667004408c86810cf60a24367833319b6373403b814d0042039c4328011243a336c33d8077023205340738c89025645ac02b843d08ae117422d8dcb1b9e37241bb88fe86670a2400881190d0219ec1998b8f06661b9c3c2841f002204640309101251642bc66f80d505621b4a20fc3330c2a107c00881190c8a18e492d8063215e1a6c180910b158d1e161de844107d6496c8fd80110dfa25fc03086cf0232015c94590af01aa0ac43698ce719ea3332199c41f0d9e004408c867b015610f422b845d0dfa22d43c38ce30f0a37e4885814d00e632f406b84b717260ccc45948b58022117437e845b087a02c405586cf0512046402b867b1152337c03882792216053404d8cb701ae039c3658c8b0f8604ac36f8115116a0b646ab47878022117437e8457087a02ac20f86cf0512046433d87870eaa33846fd807104f2442c0a68cb901ae12dc5c988b3866246fa3c3c78712fe004422e86fd087a02c405586cf0512046402b867b1166442c0a6802d01ae039c104859924ba04943a982790f62360c6518c810dc2287625b920e91671e1c4bf801108ba1bf421e86cf19a609e435a47878022117437e8457087a02ac3678289023219ec3c38d590eaa33846fd827d00e222ca3c3c01108ba1bf421e80ab0512046433d878722160534016823d143a09e413e8d42943b0ddc03983eb0d9e015c092809b0d961f0c30a875119920f1a3c3c01108ba1bf421e86cf19a209f4092859d19d1107e367828900220464340867b083e336c6e68077029a008407388650022487466d867b00ee04640a680e71912) (ReplayFast.packedGroup 6 0x10761e9843d0106048c14a86131a46111c8dc43d3802200340918083053a0c9414682950d6a0d0492985f1235d0c9633d80770232053406b802d2216020c02b8343068e468c11e834905a61ca454c807101361b1c36587d30f861bbc36f819d022a326214ec5010247020c00881190c8a18e41438343068e0d6490b82fc8107004408c80570cf6020c0918cdb243a01dc885814d0ea200b401780d701ce0a746e583fd085a372405b843d08ae11543a7823d1aee373c038817f064a026a14ec0110246487466d867b00ee04640a680e7191204ac06b8021005a020c3a8800d00e60a746a7897f1aea07ec2f88d4105260f4c20e817f1b9e107e22e9276883b015c199809a87a710f422391011b910cce02b86cb0f861b7c8c88114853b020c6f9812381060a7409181418282186a192c0570d8e1b2c3e987c30eca1b7c6598cbd15fe380a0a0c45724ed048e041867b053a0ff420d83250282048a192c083053a0c9433d807b0232191431c850122160534180802f085a1a7422a8cbd1aba382470182d90d1212dc55e43258022046422b916d005e43ac39d429d80220034192829d12fe1b6c8858b8b064a0a744bf86db0cf601dc08c814d01ce035c017802d01061d4488591b30666015c20e8de7197232346be8037025601c41e9809b087a495c2a28dfa87a7018402b86c70d961f4c3e186b10dbe01ac08a83dd05a60f4a20ec325053a25fc36d867b00ee04640a680e701ae00bc01680830ea2442c008800d0d6a46cc199805700e6107404d843d0892112c886441d802200344bf86e300c2015c36386cb0fa61f0c35886df083a17c46bd8c8123ba00dc09582d300d60f741e9c207016e0f4a20ec6c70fa61ac40308057192a37dc01b812b00d6088c1ee8e0f0b6a0f5a14ec3330106004408c867b0a02442c14e817d0dfa439c65b429d81060ccc14e91af02450a761928ac30106140403b910b0ea219ec08c814d005a035c073829d083a08b420f853308961cca20fd1ed047e01cc33d80770232053407380d70ea2442c02b809b0d8e1b2c3e987c30d761b7c20f821724de01fc626825b23f1107e02b8ca719062b1c6a3441d88be47ec20f4333864a020c008800d066625fc36d910b0ea21ad45c586db0cf601dc08c814d01ce442c8d983bd1ace015c370841d1afa32e46468071006e04ac04d86c70fa61ac493c806a883b19ec08c85452366015c039809b0d8e1f4c37786b10022003488586e30cf601dc08c814d01ce219420e92930be2440c47f834b03391b8636d867b00ee04640a680e701ae442c1de8d670022003402b86e100e6026c36587c30dbe1b8c3a685f118be483c64a474d80ae320450e8d828dc722cc66546e180ae35f465c8c8d1bf601c409584b725291ad66ca8d6f0be2368a199c3250106004428083330dfa1dfc34e88648667020c1928ac30a0219ec03b8119029a039c06b802d22161d4414e8545064a2b0c041850100ee442c3a8867b0232053401680d701ce0a741de8d6700ae1ad404d86cb0f861b7c3a6832501062b0c280910b0cf601dc08c814d01ae1d441de8d67042e0cca35ac639077a19042e680731bfe32e46fd91a1096e22aa199cd95229a329c3718073237d0a7605b823d05390c96041832524ee020c19283330a0201dc08c867b029a008401786b51a8e355c1ed85af0ed51ad604183250666140403b81190cf60534010802f042e020c6c9928107b51406008873a89fb140427e907c86670c940419277064a0ccc3bf80830ea21ad414786e123c51dfe00881190cf6151437e4751818a031c8bc92548dc30ddc22380731ba619ec03b8119029a039c06b910b00ae026c36486cb0faa1f0c34b86df24a61b843a6cca118fe46f490746e18cf601dc08c814d01ce035c02b81bd002600dc10b8c828d6b19ec03b8119029a008430980b90b3202ec2a28dd300221bf48f18447024a4912199c32500223384041801119aa046433d85450022111c0398273018e015c37e809b0d8e1f4c3b28cb319c50c9604180110232015c33d80ab016202dc21e845d08b61b3c37e83252216053401680d701ce08f40fd83331b26379c65b8c8b00e604ac04d86cb0f861b7c10b81152322355a199c083016e02ac33d8119064a0534016823d03f6039c885801108ba1bf40588333041216642d886b483f749f40fd8d6e8d6b1e1c70382231b31107636780571902328c6c08037244d0cce041924523c610f40418dd30022117437e86cf0d690c96008845d0dfa1b3c22d843d19aa33846718cdf04e61ad2041c011001a046402b867b0666020c66d921d1a8201dc0a6916b005e039c644812b064a01c413d85f11b960ff42168dc9087a11543678dcd1b9e0fac0bf9108864b020c3a782831ae9020e19981190cf6020c192897f050a1e1436d807b18910c960418011023219ec192841d00f60ff42168cdf005e053220ec32506662b0c04181190cf6191431c841d22161e1418085450506442c008800d0dfa107c22f91e50e9a356465c868905b208c415489ac88bf19ec03b8119029a039c06b910b0022003402b8073089617c46a18c81194604ac16c81150dc21ec4366809b018a02f4679815118a1107e00886fd0cf601dc08c814d01ce035c88580571b0e383420f807124ae1b843d886cd103e026a20ec0110232337c36d80630efd)) (q (ReplayFast.packedGroup 6 0x2fca19bc00d18710c9609d819e8607094c173c71d059f1edc388429d8636099208fc05f030a047a11ac76508c907ee03183da83ef06242a241b58ab605360c485428137025432286390136442c167409b812a026c392869c82471ce43b1409b8d3a4a74169809b012a0a1c1ac8343032a028489c82e7234e14cc039800d181a30d4608844904ee06f415a823f046a0a74384409ba53a02541438359068644e417391a7014e00346068c1104ee17c40da8c3c812b025434e403f80da0304125803f00fd02560a68095001a026c6148c1d00e6053c0a8910b001a30545fe91d917e62fe4139805902fa00f4091807f0d7a1f5436483251859048e006823f048647b4608409b801a30740068c29029a07dc4bf81fb0d020dac04a80732216003460a91ab17fa301402c817d0696048c5fc80d902520c0c0c78c350892026c36386cb0fa61f0c37786df034a045408b82d30a421a6a181c00d22162ff402c80730cf6067437a87b10d9a026c21e84490a8a30d2091c00d182230545f486810cf605540738bf304ce43ac1219209136a063c4e085ef0be6048c61a41f7812a442c322863906021a040a6836b0605068606c812902290536280828512fe018404a910b00ee003433d86450c7206840c1815101aa08bc0a68785029e00b421e922904120bec1b281f7056a16c42da823f1aee30946148bfd185a2fcc5fc805d00e605f4061803d1a7d06861178095066e04fc0d0850112fe02540068c29182210b42f88c3c866f140404a800d185210b461e800d12fe30442f8844b04f2442c5fe8059180a05cc039801f01361b243ea87090eba0cdc369823f084608d219bc6cd0f621cd436487d50d2e09e4006910b17fa0164602817300e60b4c03b867b06920cdc3448c35031e465c0a69239184a035c0738c0906ee2fe40dc8043002510b60068c0502e601cc142897f00c201dc33d841f0c2a10b42cc8613041202d4016814c8a0302542808151086d1a760068c188a03140411746878aa61182280c0952216191431c83010a0114ce02c805b1941140609f81a1221601dc0068c0d185230145fe805b04fa01cc0b982d9036a30f422585f1182247b44708d01047e30245f980bf007e34fa0dac07300b600341448c2d003e10fc04d86cb0f861bec2808201036a06f411e8c108a030a2400685990c26185422d8c390b3a309204ac30f045e0c4404a44fd830a02e204ac09512fe004222fc0a1014a151214ec7d50d920a72216c00d1822007c6168c25187209e421f805d06ee0fa48c5441f88b6440220ec07920f502561878095045d0d061478612812b025430d8095041e0f4c1478079047a07141a043d3801a30521a0c00d23ae3032199c6cd01350c9621f91ba861f0034600429d803e026a117c00d1839083e0068311182105060068c3c812b4a7404a41238d0e0c3c27e4119801a30a204ac00d18020044041c00d0622307200fc00d180a033461640119822003608c8083003e00341488343068e0d2416982f30022048c89c91a7012a11543c241238022050400640118106003408c8291068e0b941a1897f0d020044091836d02a244fc107801b24624692107c00d0106048c30d8119002201dc148806106861a041a382e506da06b405c845d05e6007c653817f1b3d048e0088083001a0464148834705e60b4c1a1834912fe44e43c2822f012a11741a040118106003408c8291068e0bcc4bf801f234e456436d9139083d003604181190cf6003403d829d22160534017842d016e11541a1834723460d241698094801b020c08c867b053a01dc0a6802d22f619ec14e80770232053400c802d2216048c0418011001a083c1a086b5045e054489f801b03da4692119c7b10db108be00f8011001a47ac2f891f0841f020c08c910b0cf60a541a1834723460d241698143012b19ec03b8119029a035c885801f012a1f240bf8d0c812b32640ba8cc4803f007c36780950282020c00f86cf012a0464148834705e60b4c1a1834912fe01ec33d9139041e0534199878501ae115c54c827b0681083e08c80830d9e0f4c04ac01f00f6046433d8123053a0534017842d016e10f422b88bb0649007e3678083003e0464148834705e60b941a1897f0d02107422f91f70466186c1b68151227e140404a82990035025604a8083002200346418d6f18a6083c6cc8037025608bc1f5870c8a03329c1378ca2846719ec22f80770232053406b8083068e0b4c1a183490022003489c82331531117e008800d0466334a20ec083003e0464148834705ca0d0c03080570d0219ec20e8077029a47dc06b833306da06b405c843d08be026c03880730ea9117e041811905220d1c17282d300ae1b2c3e186df08be1cac08a445f81060464148834705ca004490c43338cf601dc08c814d01ae00b40418291068e0bcc1698343069225fc030805722721e143948a99014a10f4038913501360ccc64c441d8106007c08c83d385220d1c172801119b1007e04186450c72007c1e9910b0ea20b3e167924b06b20bf21e9c0c7018a020c00891331999007e04181190cf6191431c801f04da0d0c1a3834905a60f4c03b910b029a468c17e802d01ae0d6411e88bf15310f4e041811904da0d0c0088cd104e2481c66a401f8106046433d829d00ee0534016917b07a6048c0418011001a10741a0801f0d69) (q (ReplayFast.packedGroup 6 0x822349c05b036e1a4a5f9c37d17e5351e06a83650569350e2d183ca9a7f037c6734d3b80e611243aa4d3584463f4a698c27d03024632697c0c701923e82695c6650d19349e06a8d23830e02e268fc0d51a27062405c43d988b60f62688c0df02ee0164842918d237e1a5c8ef83c5040134366e087c49a0f41dc33a4d038ad6162267dc64f23e641aa45bc8b7078d33e6281842099eb013c0854cf3850e0ad2678d12708c533be3a786e28f9701143e54ce98522081a673c0592529338e2c781f299bb15dc66dc6710c99049e0c580ed024d32de2298cb699b342c439f4cd5866241ac838868e999f02440b54ccd850e0d1a665c5690b09332623684c3092d33161d384ac997b11e43934cb988f2129a65bc38507a932ce25386430d0932be33d8684993b0ae438f82c891af1d1c37148419082235a46ec5190aad232e23c84a8908332743e388dd0e0a21042ee88ca988f17ec6234841908232743e34cab88f212aa653c329062d328e2f4859099170ecc25548ab875a12b244fc0d50aba0624848488d85720cb416f48419082322c26088ab111a137444f83b3095922ae64584c110820ea4256889f098e22aa628c3b30b29210607b884118a2328639690b12425327638c8c50993306c41b44c95871e129a649c65d21761f14837868b1923180430b4c8d8bfa17e2645c8dd1913197485d4c83851a0d0a640c7c7217531fe08484aa98fb15d42b9803298f30e3c21d4c7588f21442628c06f00e231423d9c2a90f6531ce634856098df2c741a74c69835e06a405c4c638332158262fc321069d31768f9867298a70abc30d4c519082313615d83189893071411b4c4780e601c461e4c43a3e642ea620d221217530f62b585f898730a348fa4c3580e6112c3aa4c3180ea034405c4c2d803207b2004c16f01be140c0044c2986fa10248504c25a36a315a610c04f03e5307632b81f2983300ec1f283c9116f22dc0354c1582fa0b6408a4c118186010403f4c0d832204822dbc02f01d203ac0fd85b70b7a1932563c035158d0e1e1c483870c9930261b18684980b0c7c15a4c01850e03541ae82b497fb0b9c1284bf9888a1104813901b0b5e2fce20583d497df110c3aa4beb80be064405c4be986be1a125e2c03507ee2bfa5e0c3ff177b01ac5d3c6b90e22119a5c5c03501012d3628c86da96770a2415a44fd80be13f257fc78700d52b1e35d808084c7098c342435786ae1a1245fc195117d2b0e1b883c69533067c50ec081233e1bc247fc45903f522fe14a908e916b11641ec48b38daa0412454d1d1033d21961be885988b2428240fc6bf01011f9e15d83128fc71b340e783128fc306640b147df8592434439e834c8fbb154c0cf47db8b5e07ea3ecd11f04011f561be90a088d3449c234454f8a9e12c40cf8b4d022d1f4e3aa91368f9712440824233822e44ec0a240138466004a3e1c37d03f51f0601181ec8f7f0b4c19e47bd801a1a123dcc69f0e2d1ede18e81648f6b0df420583ba8f63426c2c447ad875242b42c847a98b1e0eea3d1c74b0db11e861be83ba870719fc3a0834e87030e0c1c0864c8f3f05ec3aa4797888a118a3cac7210e2d1e360ae86848f17039409047878d66467c040478582c21a123c0c3dd09ed0bfe0af868485ef0bdc31f82fe8eff05ec894400980e600223bdc06d1a7d049622381248ef3032494247718886499a3b6c05d23c11c36036870c87db173c1f641a182e206823b5c17124191ba603686e88a7f003429f4763809e07b23aec67b212901ae02b806a8b0f19442c345898ca216220a2c06f02890f2602e83c880ff01b403f43c780ba0f1a1e6c05d07990f2e02e83ca8403016c100411b80b2046a08bc059022d045602c8114884301cc210408180da0202166c65505990b2e32a82ca85a3195416844998ca6126224ec6530939126e329849a892f194c24b42c98caa0b2233ac64f0ce919e63278678892b194c24a458b8ca2162a2c1c6510b05161632885848eb71f2c3de47598f961e7a3abc7cb0f291b863ed86e08e1f1f6c38746d78f861b5a3aac7d310b11a4e3e986928ea31f4c3d647438fa61d6a3a0c7430e811cc63a187308e3f1d0c38f47138e861c4a372c7430dc91d3e3c6878a8e9b1e343c0474b8f1a1de23a3c78d0ee11cee3c687588e731edc3d447358f6e1e82399c7b70ead1cae3db87968d3f1f9c34f47298fce1e8a392c7390f691c4639c876c8e131ce43a546fd8f621dea37ac7b10de91a5e3ea86968df71f543a3467f8fc619fa371c7e10cfd1b863ec867e8dbf1f7c33f46db8fba19fa316c7c10c591b663df862c8d3f1ee431640138d3e004a34bc69700251a4e34980128da7037c02c91448d9f018491446cd8caa47fa03cc0792155164e32b8592840f0184103420b80c2082a104c06104110836030820c847b01e411e423780f208da11cc079047108ee03c823a8953196425445138cf6144a28ac67b0a29145e33d85168a2319ec28843d580c60f52093c05f024d048602f81208b2f195c2cb45958cae1652256c6590959129e32c84a68957196425543d780c60f5a1ecc06307b1026e20d809a8d9705e437e46c9801a472a363c385212d1af60068c348d6b0034618469b801a30b22f9c00d184917c60068c208bdf00346064533801a3022280c00d180910b60068bfc884700345fc43db801a) (ReplayFast.packedGroup 6 0x9c472086151c5d0b5e0b88333243e1bd437f82d6838301847168bf5036e07040df8e2b0f221f142c785870ce6233216bc17104020b4c089830b069206920dfc1c1037e1a7a071c0611c5a017c7138bf500aa1fd445682d705b609f416c918d237e462400780e101c60f342d285a123790b6e5fa8c0485af168c13f918d23120f34007837b06f246fc16d82d7237b19cc8ddc69f0f8946e6098918f896620128b8c55b20eb38ec1f38e38980b41d445745cb8a8e172c8c78c050f0238ea602c54718093ac61f18eb0980b30148b891110cb244ca602c5cb180a45c400a8023182e39dc342831f03d93a162b585fb0b09209640990bb21b219e432d880d0b9e176c4124c058b963a121afc35f015e027c6024e938cf2101c39dc73b0f9d3a167ac8ea1185645c47428e93233b1a141af830c9d0b01841088e84a2671a1418e830c8b971e0489983ef07ca46742e58f5900c2008c82591b5a34a46be2c78c20a34b3ed41098fe2a00b085c802519d8b963d648d291af20c644ce8c7919ca0c70fbc8999062a35f46941ee9237235e413e1f2904ea35f018c82b51ad842e401a8d2c3dd08060fc427b919d816202b4031854320b1172e7ac919d0b960fc479351a3a1a20b422e5d19d00c6018477b821b1e41171e2e5863b0b8d46767ac919d00c63c6a8cecf5907ca3c5c8ce83b32342439477951a180c2084c77c519d87ba0f9478b80611df21ea41098ef2a317085c7fd5019a03a0f9480c47a9804a00543d4514d8b1e43927c7c50d086d3d667c7918b07ee10041ff915307ba02c4056806300be13dc8a68f591e3a14f409588cb1026201440186790a3a1aac8534f8fa3160ffc8a983dd22e2018c7c7910b09ee37b4342519b8c56189425d4f8f81ee462c20083ff22a60f7427b8f8f1026201433086790f8e1f1486887750ff20b2c31584baa32f04bc7c4519380c6017c797812b1dd5464632e868aa317462c8c7c4e3099622b28b9c50d22e5462e03191530f023ae28c1c091087545fe23c853ca2fb0f74277517b8652435a8bcc06300c2017c31e86470c9617341808862a2eb0ddc2104d3f82ee34fa8b9c0ad004243a28a9c3e70f02454a8b8c0b1015a19ec2a086bca2df1f1c8b5d0d10591459e0f186cc9baf375c33c5163815a027c0d991229d3f01b40398e1f085e3a7a8b0c0631c7e0fa471a4e5580c6017c72a83e91c9939be0318e6f07d239926f5c5ff1bd5457623690cca2b30c6c157836ca2af018c8ab83eb07ee3c528abc0631c6a0f7c719512380be448a357c5190d5d0e461c88698a02f0fac1fb9016a2ab0fac1f48ec8a2a744cc8a6c0631d8a0fac82c4f8f80c6017c1f58f59025e3e3a8a4c46d0929451e28e84948fbf0ae43ef4c1986e230627e0c82d03c621d27ccc06300c23a0c7cc821d1f814516031806107ce0ffc74147b98f720b228a0cdcd059144ee89d9141114e13944425141899e134c444513b900e20042658804a26f0c74657513580c6017c7628e5309663aea899c0b1015a150a898cea302623922891d11f224638c402f912982523922891c05f1cc2447e88f812f026a3b7288fcee902563cb2888c021002a042a7a4c12b1e9144367528f4d025e3e0a885c0ad013e0c740d9510980be394c73681291c79441e056809f20fe06ca881c32d218a0d34880c7410fdd43be18f809104d5333e18f8cce907b018c03083f104363f6a412d0ef1015206641e881903be078c41250ff9b0e484a87cc80d10020f0c40250f1842e084c7ce50ef80c60184873c5710b91439600a802303e51e8e33587a32199332607f8cc8a1871adc3a983eb078e001c03550b98c8e192c0ea50ad831604823afc421072a1d243af50ab88b60f5284bc0a50146184a84ac17701be046a848c38d0c99423e13b8200846705dc06f8129046541ee0cd902798de19e280dc6df0e7217d27d0c7290e2d383e0908300907b07840ef883c9c1b018410480290171160e3e387930b05382e1c98e098ad6160a6c7c6230c4a363a703c65d0ce517962b885e49c07146429285049bff0c7c1d8c09104cd0e7e1cf83b1006537f62ff81e1053e09526fdc32d069d36d632a8db49bf33a047e383e51f9137de0ff8fd29be71dd425e45e58bca16426f7c51d0ca60af41988d529bd707842c54de784ee1d526f2c1131e9933be07b8162868f33bc2ab4017868e437c00b46d98db2377e3a38494802f0c7403a8027002e01dc08581689bb718043464dd78f8e43449094dd38596374638f87d12175373e27684a69b9b1cac38e4dcb85720b2a6cfc31d00ea01dc6cf4dc98c9e0cc483a4dc786c21a126e0c1df1b6b42643664db18cae1a126d6c7c71b4743443664da18ad616121a3c0a9014e01ec1a380949b3f06c40b34d9989b6365623784969b0701ec03b8d828cdf19bc85c4d9388da132424b4d8f892e362e1658d878e3e1dca6c2c07500ee059a6c1c4790a2d16a62d4864c9b031ce43974d7d8dbe1cac2c14d7b8e7217da6bbc2691aeb005c01481f29ae7198c6b946ad8d5a0b7a6b1c71f1ac535ce16f90bb0d5b1ab43e84d6f8a4a141a385c03500d61c2c3744d6b8cc60af419190c29acf235c24a4d638fa219d2145c28b039608226aed26d223a04526acc2851a9d189e31086270975355e2fe860321dd354e2fe82310fae46dc18941d383a2074c3264d4f8386)))) (q (q (ReplayFast.packedGroup 6 0x18c61183ec86ab018c02f8e4d02e203640308e83015e02b402a819f0de645940d08c1505a60d54755473b8c8e12aa2e5c3b31c4d1016339873b080904f603183dd227613dc75c411980c6398c73483df1cc9038e08c87810b9604f407180631d6638a471985f31cca1e3471a4e3984e238f2719ce291c6e38e4719878d1cc538e61ef8e371c5238e43c68e689d37018c74e8e9b07be3a82725c05f1c960f7c7274eb187d23ac2759cc6301c538e68ab8e389c6f147c05880ad00be0094010867b085a45b487584b70a7e2292714c021002a19640858bf68b97018c03085cb1c520fdc71b8fda9c7f42042554e379c520fdc2e5800d027a018c80e8f1b0abe3d4c011830d21461d8a714c5cb001a04f408c80e300c63c546ea878118c61e347c44c638a3e318a406c5cf0baa176c406880b1c4f15c42c84e118f9a19e22e5c06901c604f41f285cb0ef712dc40245cb801a017c7a2805f196244ca211c3dd0bc601a487c413d8232008400a90fd02790f363a0834c85b719e4456413d827a108c07185cb089a0f341ee88cd00c2017c71c83f11e4e3b8477c817f05b63b3c19982171e050cce057809f17d2098c15a42db88460f744668035017a0b6c7818be900c23be4057809f00aa0ad430a823f1e5209fc3bd42db80c2085c77c413d81c6172c22683cd02320f741f583e91c7e04f41d982db0a8e13e216dc33305b6017c713817f084602bc04f80551c7a03340678e291c5e0d9415a86e5863e36c209ec5cb07d60fa408c80e300be389c25b844d1d6638fc16d805f1c4e05fc02a813d1c52033423287651a761d5471b806d085e384209ec4c103322014456813d0dca1f4433c4eb3804a00541ee83bb0b960fac21180e3015a027c2a385511c52437c0d945cb87ba233407180630be6172c78d8eb30a8e15448838eea9d67018c71a84011e423b1c02f8edf02fe110c06480551d6638f2766c71108c93b1e03080631dee09c413f8f010c2a3c8a759c06300da01cc766842f1e31172e2e581189cf308c48334ddd84263bc21e6c119079a172c78543cd879a04641f585cb1c610f3608c80630b963c1a1afc661217504660718061004604641af83cd1bba05747638e951d7e3a1c1ef8eb3235e084473c4ec78a3e0f742ae913a9bbb018c28f805f1d6e3ae4726854d0962157445343cd80c637741e68ec707fe3bce10b90029d8f018c80283cc9bbb01841f783eb1fc6085c80447bd8cea434c165435586aa0cf22d0c6b5185e1a121f6c5f30d090f8605880af004a45b4892809486bf018c1af83e11e3a0ffc78d43e187de0fac792435f80c641d471a411982320d7c0e0c0631de607041f783eb2051070680f83ff20390576031815d07da07041f38ec282330f740318119119a0f842af83eb07ca0fbc825455f9bd20de61fb8dd482330464342415d87de05720e0c06307da3b1a0aec3eb07e24182071c55f0382038c1bc85a10f7a05742b2458b9b9a162a3dec3dd07ca0fbc3de83f9919a37720e0c0e306f216842af8063004607041e68f1707f20ffc82191af1ea7084c7d84f1780c600346f68f169c830a5c10b8f988abf16841bc80e30abe39047a9806318463c5a7a9c55f1c823d4c6178f169ea7157c72083e71ea53e2e68687049ea730ac78bc78d0ac93bce0318e9d1d460f9c75043e180c630bc61183e1183d390605880ad230138ae08c83d29c370184138826f1cf930160578023047e08dc6028e170482386a602c243049639ca466c025002a196432b83ba8abf1af4619878d0abd168607185a1119a30141ef8e2a9c7b1d5411a4e2b9c56172c74d4e2b8042005487e8e2a9c5b427c0084e2b9ba217c48994dd18042005432c810a823302c4030802522da026e04d8118980b168434d8c2b22663a825fac51b1b2923362d080631d3a018c61185f322651686260837900c6018402f85a107ee0fec1f290551fb63d5c2ad8f8d025e204c40286610ce61f1c3e290d10eea466c10982cd0ff1168607183790b42130440288130cc21fe43facdd124251bfe7c483eb1f15172e25291108b43008400a90fd00c6017c2d083eb208e3d4c2ad91968b4341347aa855b025e3e2a1bcc78106f1100e2f183ba86f30de407185a107d60fc41f784030dfe418a2d0c0b1015a16842a18ec488070f941f5904a86f3172c462806306f2100c44e84dd22fa3ae482283f720a5100e3c08379016202b403185a120b245fc25343798b96231407180630046100c25283b3079a23042ed85a120b60de475c4403918a018c011889d09ba1fd420183cc8feb0f7491b46ff80c2008c8da45a18b96168446246278f8e43446e545a585b240e22d0c4d1114d100e75c81c106f346bc1098378879b018c0308fdd228a3f6a1bccfb307fe3ec20e0c1c107fe100482d41c1a0a6100c82b40e38382038c0318e350b960de20e0c0e300c638d478d840107fe0fdc8ab83dd00c638d402f8edf1e3e3c742ad8eeb025e018477b881309ea0ecc402880b0cc219cc3e387c50f261dd431382130b0d038e07183eb07e23c9c07183e507d6070478b437980d2201a0e0d1a1229a3bca071ce3d0b960f74071913b09ee38ea071c0611c5a017c7138e3100aa45c47148171237238e48ab916108820fa41ef80cd01c60f0c25a84b903820b6c16b833380da01cc708842f1c6d0b6e0308e2d04fe) (q (ReplayFast.packedGroup 6 0x130406c8055100a0f0c1df84b9096a19cc3e687c50fa230fc3a081b70372010c113825d0d2622cc377827d069a069212ece2b00c233fc70c422787ba04a446680af00c2008c10885ef1c321bfc342825d1c3506e603080551ce2385c2998333037e39d413882d6836f1fc402a81d7045638e4113411b87ba057427b811b027a0fa41f583dd119a05740e080e303720f840db82ff1c4906de466914d07c211040308685233a0d8417f831f02a6386470b8e1d060e30147098043036e033c13882d30fe634420dcc3eb1cde06e4021883c83730fac70a842f1cce0ddc1ee88cd088203640dc90a909e906e603985010666397c067854708ca1a143b390e50371046e94b815d027a07046e383eb07ba23340588061004a45b408d83b30d0a442c72e919d21ca397c1088e5a8237038c09e81c102ba030c01e83eb07ba233406c8cef1cde156c8aa84b7023533be0ae80e3027a070401280b122da030c01e83eb07ba233406c806119de45342ad811b233a12dc74b8e89042239ea677c0e300fa15848b98cee9b8f0f7427a411b804a02c48b6855b0d0a0d840a98081060e1afc1699165212a046c0bf8e5899ff0ccc73f46ff82e2036402a86ff033d339e0cf8ecd0df122ce066817108821bfc8af81a505b20d3241ed14d1cb506e603080550d2e20f445981bd037239c2459c0611cfa06dc739483d815e008c12ec25d046d1efe0b880cb19cd1dee0f685948dff1bcc37791650eaa0f0408b453d87ca0fac1f8806300c21bfc7bb8f93229a084c7b743f98ede12520fec8cd1bb105761ee815d027a07f41f583ef07ca01841fc800d038202bc2b2853d20121a146a3825f234914f603082171fc5057609e81fd07d60fbc1f2904b00c23f8c0ae80e301ee0f7405880ad0ef612dc82f853d11961ea41098fb48ef7038c0fe812b1009168645986dc83fb038c0fe813d025a463a0fec5a103fa39ac75f85a50aca201a0fec1c1027a3afc07180d90b4211040fe80611d0e01541b2835b1d2a3ab413880cf05b205f43f8915e8b43038c0e081291cd630bc35a8dc7027a038c0948e6b1d7e07f62d0844100c23a1c05780ad0046057c0a9831f1c46395c11b806d007a030c7478277037a0c4468887bf1d59070607181c103fa1dec095812d1d451dee0fe813d00be39241f78f4a83fb038c0e0813d00be07f472483eb1e9107f607181c102563a6c0fe81c101c604ac60b80f722461a7409e8ea108821dec8b1855b1d4a05fc74f868500c23a0405780550046057c18f8e1f046e030c0408de71d151dee3bd81c101c603dc0d891228ef7070407180f72246442c0958c170dab1a7434241fd8382038c0958c1701ee448c34e803d05fe387a0e0c6d500be392409e877b03fa1b5409e8ea103823a942ad915283fb1b54750813d0882038c02f8e4900aa39843f88171019a169441e916503421f4c03081fd1d0120f602f8e4902e21bcc0cf481f82a61a1236ac13d07e20fac031806120323f348158213229a3e9a2afd08305690fb60ba819e86ab05fc25b8116827b018c09e835507da405c80e43ed827a018c1aa80611f920fb410d902287db018c1aa813d00c23f2400a80230426338c7d243558abe04f41aa83ed103e453436a481f87da018c030881f235a3f8240fc4011079157e09e806306aa157c2f987a385fe10ea1f6c3dd00c60fb4466855e87f71e8c1fb83fb20ad1e8e821840120910fb603185f3015e1a1418f8d4686ab04f4071806306aa3dfc1f68f7b0f46018c67f85f306651e8e03180371da202f440f806300be3cbc06c80611eea03dc8c9803707ba1b5c109810504363db42428f910f523e241fb8f8c87db0d5409e806100c6085c7ba4355827a018c030805f06aa0fb40b88f37042e3cf21f6c13d00c601841f68ef31fb50fb609e80e3026a031401b83dd00c6018402f83f7080216940cf86f30dae1b543d182171e6e3f5c1f68fe08f47018c02f8fff200e3cf41f6c7a901b21214082435586aa018c2f983ed1b561a121f6c0e301ee02bc04f83ed06b2389a2d2c5471c410fb61ee80e3027a16941fb840106aa1e8c1f680d91c660d247144e33826a031401b806302e21f240ce82d90de6084c81a903d0dae3ebc08284850f51169609e80e300c6018402f901d1fb63d5c06c8e2906920d642d287c89c5303dc057809f1c4f333c15a4355827a0c7418f80af013e0d523e0c3291f150d5615a83550da90fb602f8063196a0fb23d1c06300c235541f6478188da1e8a36ace4100c63e641098f9e86ab00543e0413d80c6038c74e86d50f02399409e8eb70a8e018c02f8e4d0252308c2f980cd06aa1a12710c5511eb1305601e80bf01011e060318c230be6441c03187811d72017c726855b1d7605fc714478180c6017c726812d10091b56071806300be393406c80611d063a7409e8e271d7204b426285650f0238cc7558c150dba1b54031805f1c9a03640af8105007a3882719c361015e02b41a14e2780c604f4071805f1c9a389c09481111cca38a60318eb70ab63aec22180611d06308c2f980af00aa008c342815f063e388411b806d007a030c0408e8d1bcf379c35d4e2780c63adc09e854700c23a0c02f8e4d015e015401187f11c4e156c75d817f08861e040af831f1c4208dc0618e8d04ee38f2713c0631d6e04f42a38e9d01c6399406683550f03) (ReplayFast.packedGroup 6 0xbf27acc4c709ba2cb27abc5e11441359e3298d669eab079477bcef720d53d4e0cc83529e433c845194f498bb633aa78bc65f1e2d3d16300861a9e830a5c30e4f3f8bce185a79ec2b90591108e1c5909086a3178c78c85c70c3a108c1a84f39898e13645ca4f3783ca0b421c6c031003a0e32797c0b7014a3852794c56d0c0617d264ecc9d0cfd3c9e14b861e9c2b0ad4727438d871a0dfc3bd4d8f9b1e3852792c4c714ad3c8e108834c9e43180c5164f1d8bce171a78dd0d30ce53c662b885e30b253c5e2e886749e2b19546214f0388ae184a780c46f02313be684d85849def0ae48b74ef38ad617ec80d4eeb89a224fa770ce6f21753b7e08380329da33b445a084e912d13b4627184e7127d2e362938b8c9d9f0ed463f4c418cba310264ac4c119293b36327865114f53b1e1918e389d83009444c4893804a224a75fc02510dd3ae61968e38911f00944474eb38c9e19544254de78cc2379a758c02d005e08f405b8c569cf702cc05a8e7a9d5b04fc6264eab99ea43a40b44ea181ee0b2a74fc3a923053a6e07f82ca92c7258c85d4e95899a2d7261ec5fb18793a4e1868d209d1f19a4196868c9d1b00bc00e810a9d1703dc09f8168823315b432f81189d0f073c3f34e8386521c1485b87e69cff484c86987049cfb115c1478e7b847a00c462b4e359c6a1faa73ac3a90bc9385685d87c721a21dbc70a4e73a2de19e2738c7c70ce9209632e88250f4d235e46b849a96b314942938b589cdf468c3e34e0388de380a734ca27144628a45188a330efb11bc701865d0ef9399e24a84bb07be1552732c5511c79398e2928f8a9cb3033c8674e57803a07ca3bec77d0ce9395631786849c9f115c30d449d89b21272726c023015e08f2725cc4d039e1b32722cd0d2175390e1d5843a9c831c7c16546278c4e41aa3f6c7390fda1a3271ccc6f20d538de2f483a9082938d691087049c67193c3298a509c57060c05c4e29876e10ea713c6e10f8e1c12712c59d05b5388e37087c71c0d20c601288309c43135c26c8b489c3f197483c4e1d9e163ba42a88f0e9c3712746c382d0910700944414e1989ae13642618b349c2f13344a34e15892e18ac1654e138cba310a705d1f30cf137de26b84d91481379e2668c429bb3136426d89129b332a643424d43953241fa698c4e720f533563348cd48a9f05d42a744078192101a0a9c5d102a5349e06490c29a23175c6fb4d0380b634c2192c0c5064916de22d85b6824b03240924cc98a3a332267fc3f11d6133be28d8d9899d717ec7054ce1889e350a66fc0c30101334e1438d26978b030c5e24771819a1dc23b6c27b0ed91c3601a870c844f10fc11341c1831e0702668c5fb1a05301607690ac8ebb0cb486241a180b20682374c0bd0dd10036006875c908301bc33d807319c20ff466f807119a625fc668912f19d6190431c8840953302b403185f30cf602c471b85450d7923360378071189921062d185cd108122ce22c8c2884a70794129483d89da1572412d2210ce920360d885609017198433948078ba607842ff8cca8fef0a1410647f3805a00640f947a3841a0a4c93247898386082a399c67105fa1bfe32485c88b4b192c17e45a1a23a01aa2c1c45d032a15022afc1bd211d14f633586610cce2f9225cc3eb07f5108e33885710b85101e1ff868687cb11e428943818c9a0e041f0c57900650b6e32e90f50d15089e1b9842083fb16bc8554079839601e20e0c4550a1a15020dcc0d50abd057626484cf09aa2dda0a9c65f0ad2160c33a413d827a2274266889a827b136426388a6823715a42e88119a37619d2071c2171e810096012811900be393c72a813d01c6046c8a68e428237017c012811907ba0704216813d01c623348ce8e4700c208447224119804a04f402f83eb07ba038c466842d038204648ce8f3e8233009402f813d07d6018410b8f3881c7017c72583e507d63d52012c1c1027a038c1f283eb004a0f740fe80611fb2003410b919d2001038e012815d01c6070408d812907c20f7427a86590f46046208dc813004a0574260813d01c603dc1ee806300c2203440290f909ea12dc25c84ab0ce618f432387c50b9a41bc30081b8804b057426080e3071e046c01285cf02a604a44098e9302a6038c0ae81c1004a04a440985cf098204f440284b90ce61f1c3c983dd001a173c466838f0846202c6f587f721460c320a9c15d004a038c08d822702a6173c1c784c105b6101c39987cd10490b6e09e853d044f0574012811b07ba130409e80e3229a0b6c01b812b0b42089c3c488248b4304ac030855b100a12dc7f282131f6d0b6e1ee81c107c200940ae85cf02360e3c260813d080e1ccc3e685a10ab63b0425b82da8b43233488342d78a3611bc24a42278982036440384f90ab212142d0835482a704ac7344025823605740e080e305ae089c1ee88cd025613d41f08685093e13dc73480b1004a156c17f8153086e0fe62898c5687c30f84280436186b2187a199c54709ed0b5e0718129044f0f740ae8813044e13d212ec7c70a3611bc1fc422782ba130409e83dd00c6018440283b321f212dc25c880b0b8e176c30086730f8a41bc0dcc68b102d06de34590712175046e071811b025216940668171036e00f454c41b781c6046c094815d0382204c32783dd0b4a1fc40668171027a0fa422083eb119a))) (q (ReplayFast.packedGroup 6 0x486643e85d710f1485e6d68704a1834304747520f8a86144a906c6cd0e3e1f4433a87050cbe2c62905c08702cd48262408512a17b0c3485e50e58cea1c148724e358432088c74044df9c6a4642262d20b2412137c2628960a4172d944a984d31651481e9038aee925724ac263892b09c224b2904cb3709922512571c65d0ca2341c2468e26929f253c26384e112b924ae57184d5125547e620d8436a3eb47e48fa84df09922cd2903caf9099224ca8e2d1c5086d47fe26e84e9128d23ce8ff89c509d223ca8ffc4d109aa23ba2c4c6630b1147f68fe84c709c223ca8fec9d109aa23c24a7cb6109aa253a4e1c9c309ba131c4e249c393a213444e151fb95ae134457151f1997a47c28fccb6312a2134c59351f5928613144af51f393ba279c26488fc8b17162c16451f1874e10ce39384ad08f615942ae815b212610ca821c1e520852076012881ca3d708b48f551ed8cca2e928f5c41b0bf1479618682f6a3c7281c0f28a808beb15ac2fa51e188ae1a528eece771f2e085c7ce51db82263d2a8ebc29f0799475633885c4a3970cb41a651c78802301a8e2c4551849470e880868ca38314d43b351bf972a13544b45039899a139c4ac4f15857240e478a4de78c9e379a81cc4c1207212a27edc6511fb540e607b90748aef40e42c243e18aee0f828dec3a7086125c626a8970a377198c7cf51b9874212aa8dac4e7099a23ca3a1c6510e85462e8c5856e9f3f15ac2fd8f9e9c8b03348674c958cba3912620ce110b091ee69008c410fd516260f285ff0ca21ee423581e50cc60ae4164871d0e3e1cac3e88589192a42ea8a0d14119a145fe3ab90b105a20b2407b862922fe12aa8d7c38f095941de2fd907692ab133427389549f3f17747cf51ad883610c28d2c70f0e79468e2ff85fb1415468691e84609887033c231474383ca310a35dc7430d7538463958e109b43368433c4c818cc6320288ec13f2239466e2ff85fb13b541de3398da1a0ee36828cbc4e1098e255a8c9c7750f89361e1a78b1d20d9126e6c3849a8f730ae43dc4bb5976a2de234ac07b0d293a6e15c8e9aa31f147428c8b6ea31704fc0b2518583c626628bfc38f0b1145f628e89d2a2e71d74860d0c11e791fb63f6916ea2e3180c4dd516f8ad617da5b4c51d0a322da2523c51d0a32291a8b5c1e522c345046d04d7b8dbe15ac6bd515799b20b2a211c4570846315a8aac8f70226278a8a9c16502ce4536024810aa28b164402981eca0e741cc85d513b81e2490a709c64f1c2544ce20d838f0861362e2f18b8299df03fc6c58ceea15342a428b4b318cca2cc2892c0a50a85448e3f4868aa23b03dc0b247358f9a1cd42d34d8f89c2363a88bc19b06a517564e785d51411336e32b857119b5310e33f871f059218946214d6f88de35ba888c52513690c0e18182c89c53023c714510b96f2138c594510796f2139c4a950fd8572198c16e50f98a3a146c5d950f583be2752872c65f1505434e14f834c9bef37dc5208a7309ae29426fbd0d31bee138c51a50d394761374524505d96862f5c5e98b9b17a20f0c301905c9eb310a42184801804a200224ec51d093938667ac8e19212225440ae8b629eb343947ac90d296db14645b650e596b62ddc2688b22a1a72d0c2628b9aa1873f3c8c58ea295a31974331865f15a142f609082f68ef700c400e85730ef542b62668a36a15713dc25350a988aa150a52aca5514d6148452f4a558a4e149452a490ba152242c26a8a56a153139c2668908a13f061c0b24e0b8c9e382a84dc8fd099e279a84ac965099e2e42848c4e7099a138c49c4d85813a029c0d98d84a11f423c26a84e91659423e49e84d112ad3e1e7c3903f0aa2410283dc07700ea05a283ac6552179418e1418236820b041488d819ea0c34304165505b8cba374a750c46b0c563a82829c1df059141362e485c52097116c8504ea19d4212aa824c1df1e793c563318f1496d7147428c8b6aa08f054c50250458cba198c56950438e0a40f683c87c70c5245aa81cc625228140d607b84c11cdf39bc33c4b99973213544b6502b899a138c599501d8bfe054a64ec5ff19393f6e0f28fda971b14945c64e679cce185a64ec1e51939406e33885790c9940665dc85191799405e29585251735402604783b50875401e5628519157d40163278c42a00719743308b9298bb193c62e5001a2ee42ea7edc6db059b42c43ab82cd1fb616227ffd0770ce520962ea88251e513f9607b8dca9fc715c42f185909fc31b1c2e34fdd9b9a33427c4c5fb1f113f6e1c780f709553f6622b861c9faf19c41c04c9d8caa3272695c6031e52445c69549d393a614644ea46a98d5219d26efc5fd1bbd3ec630091e69a0f17ec6838e089ea70a5c7a94ddf9e52445c7d84ceb8bfe1b823ccc39319d6377c3cc4fb7a13638227dac2070b992ec628d851d17613ece32f8f149f63180c332868a9f5f11bc6b34c8185721eec6404fa78a562e527cfc1e120f13e663008f3e9f27146c28e8a60976b146c28e8bb49f23131c5ce4d8f81fe363a7c6c4d915893e262fe89b89e0733047814f7f871a3cbc62b475b89ea1572245c6530bea1e9c39c90b10eb61b7c24582ca9ef715a432f91849eeb17ec2fe89909d2b3a545b84f6f8c023d026e6cdcd05a13306660861e9ccf491c30f474b8e9e1d2c3a3866708da149c7334f6d8ce2) (q (ReplayFast.packedGroup 6 0x21bc7fa8f6520be4164828909107be2b7a7b2c4ef0d120c447b2473f89de0ca4820873f06993e1e025924903d921be81f8f87207640dc1ef8ada8e7f1cf439f90d12442322482e86cd0a4e29723bdc2950c2508267f88fef07be3fca047c1251fc6024440e8e150ef601d432b85950c8e15d4044808f24a610a4019814b0a263fe4323814b0a2613bc2a180b30412483240ec86f1039494e33d91dd0a2d3fe615a80b30a853fd67fc86891fe949461e689ae81eb051c0b2818501e90bd617a8a0e9c2b1dec04881251c293ece3828fb30fc949260e184ef241b0c348614ddf9bbe48347344b6796ce2772888d1d70fdd2236334888c9c2b02242188c57016e385256ac32315a926d60ef9111136d1df64d889b70efa26d291ac329069d48c636690d3132d48ae8698cd90d99489e3e387d121a21d041a686cd053e26623bdc091024a1dea8c9c42b086120962fe88249bbf26fc9138b1b1bbe2c5a8c7d01322e340b434490308f2b3cf43ca888ca28f0cfc1829234a2070ca434750cb8292144a848c679036e3ece3e38da31e413ace54d8aa109b22a924e5c5d713951ab632e86ad19112d9e5778b8514a20d461188e86824b024409285e31e3201340f6808906a20ad430f4351806202dc30890a106a12d4631e904c95a719c474b864c91170ca45b341cd94863bdc5534125839a08fc092861f1982238a3e4c6cd1465093e5948b5516a22d14521851d0bfa3ecc5ab4125839a08fc32b824f01a6185415a842f07660e8c05b8285050e026c342815902be04941eac4f50ac904961ea84ef1c320c34092425d864608c4569424f885e222c30d86010b1e16342e7804d00ea195c8c9815902be15842b2851f08ba130412782db0f92184c057825c8f93073411f85650982158422e851f249a18041c780750cae08ec1478023005a00c41d98089017214e424181d30cb61a2c3f4876f21223aca127c88b0c36013432b919302be158422e81590b1e163403a8ec1049e184c12ec0b305260e8c3e4424f9d82073411f86572326057c2b284c10ac2117428f924d0b9e01d4116823b051e00b401883b3011202e429c848303a6196c12787770f8e19cc5c48bad16ae2f9423690ca849f1c3c3b78ec1071e01d403e8089017214e412e824f14a60b5c535488b885e222a87ac32921a6431c18b488b8766222c182858f1c3213bc8b8488b8766222a848c7ef211f1d046b3c32921a5223e848908e849f077c14f824e9117073411f888f00f2163c2778e1911151dce0ef8224892b359c24a85fd0ee62a1438f90cd83be1b32853c32915dd2b9633c87c70ede43443f281b715ca429c16b832915f5429e52490f50d992b96292914706522b925dad18f1769371617e8c8381e21932447c88f039a163c1d184ef1c320f5c4458dc519053ace57782d716053a4605180a10685223e0e684ef1c32163c748888b861a2822437c8831d823acc012886f11162224447851d1e030ca46ab4e91847e08ec11c802d016642f2547ca5314ea290c52f851d214d28267fd8fa904823faa4d5c23115090bd61188be6839b02440e680d3056a0a2417a8616879b178478042f5812201340e680d3085e0ad4142809b05060a1c14480b7016602bc1d183b3052e0e3c03a86570b9e16342c7868502b2057c86685610aca2a3c260851f05ea00cc85c851714120f344df910313552a3e74b81d505ea00ca1e6d0250e0a2a3c3e88e910d120f32866ce1909de27a418690cc839b073430f5207939a3c062ec8a068bab17545074a09941e28344ef89f3141226b415e864f1e01073621781cca3bb05643425025a04a06da74bc2c31d2d464e9268684839b073430d49e993be046423689e8a2e33a8c7fd821d1f514336818901306523a42812c7c11d2345c44de41cd81222074812858f0b1a013403a865718a20e8c0e6924d0d0a05640af856108ba184c05982930f930bd401981d505860c1417542f5a4561512175ce9123b907368c980b7016a11741a180950d0a05640b0815f0a2a481c01684ef1c32120c866820d039a0b4c17a82eb1e963c349188ea31f0203643e45207a49e43328c9c6130526433670c84ef24912a3e5828a8f136140960488239051e186a08cca0f141a266450482bb0c9e04627e1ca0f13be273c4f48a090ce611b48c990cc9b8b05b42778e19061a3a8c8128ffb203e3f3c8148057018e01cc22382711b893a469038e909d2f0b140194e899d2e3f0c1118e889d2f086410d8e96a49f0a4c104524da17e0252839c65d20e506de32e81b6a4971a14186869c96cf0cc454b4b5996b22d9a924c30d1f9e3ea4923c2131d45049681490251f9e404c80f8ea320623d8c13f85a302f20492922c14b0a2d48ee0c883429e433c845175207843a08447404c4da0ce313450f510b918e22f429088ae925724ac9034ffd9d4e3ff410b8fd2963341a401981070951135e26b8b19221548e615d8e72a46b0ca480950f7812210da86cc64b05f1135e5ab8b8909ae2f5a58cc4dd09b22d12582c32921ed2a3e70387c70ede0b5c6e48a8e84bb2c7c58c8ae115e22c1412e90d8a463404c7fd834b1f0143c6194831296cf2d6c2958b669d233efc8788e90a457120428b522980a2042a913cb030a4a2c2a075c0e901d6193290fc187068538d671a8fbf04363a42743c6cd06523a1a90ec5d71185) (ReplayFast.packedGroup 6 0x178c20d85d5219a27a21a0c34104ba173c30d86011609163619483148683003421b800d00361df42e786790f8e178c40e807b071a10a4412851f101e1d2c1a08613087638a4149858d0b1e00cc3e481d5027e0b0c4374825a12206dc81281df1e411d2e2f1801b0b9e1d2c0eb88bb1f651d2e00d85e30836173c33c87cf09de26d441289b1135e26dc4d98b3b0e9526d68488fb30d123eea437c719136a21ba412c1df145e28844128a2c936b26d40ef8a2f144628a46f78a10936b44644cd477d8b9e19e43e3876f21a2178c3be841b08720e3c5c889b521223ecc16486890c562b924dac9b503be40925c8ca2305ae289a1e9c3d3012a2e44299477d9bbe39a40ef877c967726c428e89b690df1c6486891190d9a2842054c09d01520ad23b9c09f015e0ad212ec01b001a09747f18f19076e07b4011886e84bb003412e84368bab2a0c54389990ada08c4646425d84ba006c2a7861684bb006c2a0838d103a153c2ea87c10d4e0a5c00685cf0cf210ec71487c70f9a1f441c7858d0b1e1c643b78c3f0e820d3459d825d03f227a43b98a8e84bb315c03d8543101e1f24019813f03aa0b0c1918c4d04ba26b259dc6790fa21d041a68543117713bc18691708bab006c0068ebf0baa21be21b8f191fc60edc0f681c30052178c3518583074615c42a0865722da2d447eb8827060a13bc7e7821b1d45209e7eb830509de40ba3e4c80f0a2642e40194695a4a243347ab45d58036153c34a8616849f17542f0824e8d2b006c2e786150cf21f1c8688695146627040ef87c88d2b150434a86a709de150c186918e901f052c90447c1850608e23c0c5430a29150605b85408d9708c418946a7816644aa34ace9119e5153e84b8b3a8a83029415a401b801a195c18e801b03621a140b3816b0a9e47dc68b401b863a0d2400686570f821a1433d801b047e0abc043913f04ce07a404a897f047a44bc758841b07fa39ec727918704da050487483d3045e1b242a0844f10824764365915a8037195c18e86850cf6153c0d681a707b61a9c34a83d300360254727838d18ad006e889801b0486004234ac06d0cf60aac4709139012a08bc20d91e10d2a46cc364843d08aa1a6c30b805d0d96030c2c790850be2467c3b1c04119bd1a9e3208c508a9f195c18e86850c82153c35385948def39ec7588eaa8d6b071411d46a7863a059c0b5873f0ec51a8e32481c7228917be0c690e88b0700b4616454f9532059c0b580770e7e039c8fb8051012a0ce61bf8032837b193c711408381063bb471d812f1dc5022606c8116810f0abc13540838106394409a8f30810704a40958e6a801b022418e8657010e1a143208c510112195c18e80870d0a153c0d88083001a022432b831d0d0a06c4280854721aa0044038864306920d6441383d30bde2fb48d5805b037a160c0aa91150612469c169833923ce068c37986ef23be1d54100843d0d4d160e255858f0c3d003686a801100e2012c33d850122b20db40f6803103861cfc2f7809b061e016c13b8c57001a05bc34d801f087a39922a7c0890cae0c7404386850cf61a74041835906b60f4c28091ab0d460c3c0b284f7222a1ad48f3842d101e160c06f854f0d791a8e32181551915020e32b831d0d0a43540088071045e025413c841b0d921a6c04883b300ba11041c680830be200340ad83df03020d8600f90ce810f02241b080868a7f27ec0ef8a72854b2b4462e40879e320c741a480750cae1a143208a990d3a14cc2ca842f012a0d641ad83d30a0246ac4378165061e44540b7842d01be1e042a381a30de21bdc8a186a3028a14fc5c8823f010e099415288bf051622ea5c8d1131c591e0691b878090df10bc04a873f012208ec716436181120c741a486570096435443781b10d0a0d84280869d00223f8c041807102aa0c3c0b7830919ea00b407281ed085a08fc157805907a60dac13791ab23ce0ce48b443618b1e10bc18e86570d0a1a741b0809490df02243e0c31d0cae1a1427c87819c321ad2041d0d500960c7432b86850d3a0044041809103d9020e18e873f02ca0c3c1ad80828e7f00c4016867b21d2448405a871ba2da0252181c2fd181a0be2044c657024a0222104c6470b2904960b0924a8113195c38d830301120494255847908f6082238dc657024a022438d84f719651c6e044812502c21c3e27b84ac8a7b405c5c885271765120e53489f106a22f0a047c71b059102260448657011e13042b2830382be492a047c089024a195c04785950c821a140af83d4841310c48498560811f024402581ed0062023a0e4c6551c65046629e91ec811f022404881251fc6195c02581ed0aea16442e7808f2496012c0f6802d0906012c0f681d700fa1a040af81c90ac2196c28f8118811f012c2e781ed03ae01f433d868502be158428f82090cf6023c0e442098cb6046608c8fc3041219cc5f38a8905ea17f415d830284131f1c3e290d10eea1b3452f8a531506457452141198232424456f8a3116362c5c5778af90caa0aec2b6878082331f0488187e90fde43443a083292461023e28584308113386470a867b012204947f18657011e075c02581ed21aa15d42c885cf011210c42148f87052e185415a868501660a1c0ac815f241e32dc03e846b0a1613bc39f8119049e082417a86790f8e1c3c12a85fd24722a1a39fc4ef0e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3140ce8bf9a3a201aa5a8c839118602c40568543115a2d444508021002a204c08584f301fe3caa5f6c8392216149c29288a4976722142938898918b18bc6a148c391ce149c45648c18a3a1364800489d80c601847e484b71fa1222686882bb1d421a7a430c40f095520e641c88c485bb0af419182dc90730094444889d0bd22304430921d1186197c33a87c721a2459c41c4b9195ca075c1168264913b2184461865f243a227473848c7855e187a453c2af0c3122760128889113a231c460489d914e0094444886111862e4444e83a716a12e46012888900c6105244ec76f004a22241c781530cfa45241d3889c918f018c71b486180c6009443088890bba38dc460486180c6018401288890bce171c30088c70fca0c845c88dc910c12e46031806100be19c42a7864906011cee39d859496cf0eb42f24b51827a228426188c4960b074c11e45c18b82493a4dbc129136d10e604884388beb17ec2fa4ae58bf645ba56ac5fb1c112a3e32a8ecc8237194408d49e980b2457a004c4490011272e21f8bf88eff01bc3bf49b782e2022245bc3f7007601aa3b5c12f1a4e0fac84e876b001e001445b49b580de34fa4d8c65119d526be15682a7017126ae27a8db6917736dc342486f98de19d2413c287245920961448d1e903b455c91a47e19e1a3a8c0958f4a8f93343470347a98a4a43123bec0750ee701ec21c475b8892140c8ba47598c2218722b9c573074a16423a5c51b1f5d1b9609a81291c8d1b668a186b28dab138426e89388233197408c45bf8b7e1932351c31d036205aa34ac1950685153e33885c88a7f11e423e90e8898b15d40f48592849325fc2e2801b8c2208f2006c00d063e006c186824885eb1a7437242498cae1b520c1c18321d106e60b5816701ce33d20b1cad5163d00a6134826b055208f2006c1631fc60ecc0b185e30052006c00686570982386412485650c3e330434081b884931a1433d81afa38a15720b1c00d0492058c8fa802882c700a4006816308760ecc26241638cae058c01484c100360034373843b086e15942ae83b307463cbc0cc81af0352147c8b6830d0a7e33042e7870509be1f4430087410c360a5c1a982f48a7f38340dc80b90c3e1ea417544998462094217ad1fb098e137456c4163801a09240b141cda13627ea0b1ce190053006c0068657005207347f18f190bc615c41c7805303ae1b9c1d983a3086e185c30f8cc11e5e18043b98c69184a45b42b0858303da1a8c28f850b0a1a070c8268fd702c6196c07b849905ea42ec7708a33143e0c8c9134499836e2d9c89190d10ede1b3424c846d14b90d0688f8e61225238c20e6c0290036003421d84370766106c3ad851f0a7e173c1a081cd05eb283c5f385fd05e907360e686790f8e1e942ea84838576120a29fc53f0c2d120e0ef8e72839b07344f443418a9e0d0408c848306521996888868e8907120c577454f8cba42ec0db87c50c0241bc30b90d70b9e0ca4412453f8a9e187a17acb1f141e2a2417a829f03be2ff486644959f4217da245c2bb0b190e36194838183be48aa1a8c3b31fc50ce612087e684bb180428f8690805300a40068249876610ea014c029039209245f38a89141e2e245eb85fd0a3a3702124c029003607240068657049209747f18f190ae20e3c1db83a303ae1a8c0f68b6703860ce41c0874b0cf62d4480d84ef228d0ce64fd89bf132e0ca415d91ef0a3a386c19c808e84bb0924014801b001a0d0412e85970872075c20d835084bb07241c786650a7e0e3412e851d091618ac24a4665a3f20d421a0d20706810926006824908750d460e48b6709060d4428e83cd15023c0454243cd865248aa1a0c9bf132e281c50583290cca15b4301868d0fd21fac3f790d10eb21d043668f230b4d09262f18029003600341c7858f06820f3434a841b049214fc36c851d04bb077c528424983922d9c3a583510a3a092424a846b0c56145c164813f135609723a5cb1b14622c2c2fe86cd0a3a426234ac6950a7e1b6433e851d214e2e146958d8a8db30e340e4848b0c5612548538b851aae362a245c1df09151a560e48b6709060d4428e84950c560924164848b950a0ca46a942498e3e434433f873d04920c84869435194e60d445e942498bfa2a14743832904923b4a241cb1b14622c5c2fe82bb0cca15b4301848a879b07244ee89fb132e281c505851d057619942b686d908da279a1a0c00d068210da1c6c1df14610e065b390f9092a11bc2418b028683006c7bf4339827e03dc3f0425d9c9643d4518424f80f60ce2014c25d003600341a083cd049e00a421b41cd8bc2273a014cf191fc60edc0f681c300521a8c2c181d7074615c47608657071a3f8433d8b510702336c41385bd060a0734277901f07d240a2127c3cd06820974006824f0e9627a21e6c34104ba006c00683cd1e321ad421b8f191fc60edc0f681c30052008c3518583074615c432b838d1fc219ec5a88601104e336c32681b720e60c142de84ef03023fac7e7901f1ff63b5c814807104f2016c22083e90182433a1e6c77d079a006c64487d10e821f1c8688d670d291df600d834109de0c34817474b89de403476c824b04863ee435a8ff6879b0f344e5438d871a3f6462b4341801a173c2f186790f8e43443b783410e9610e44f4838f219a2a3a3a5c5cf0cf21f1c86883410f4a) (ReplayFast.packedGroup 6 0x18f486c423d851e08f2336c66d03fe0b7246dd0670646480a46ad1011bf523460ef81e114f523264648a1b03be2692464c1e303c2260a462c03900d5230e898813b025e3d2a45ec31d02cd229601a806a9137106c2884315857a0c52372c193239911ce23986e51c5d22667e482d9201d1c2638486c48fbb03343ee486388a60e140fd468787ce1a1a430c05900b60b82428c293041915de42886210aed214681e86749073148446e48378caa3202416c43f08c507d602981f49053080c0f647b9899a1ee2345c65f0c061a2a3fac7f511ea136447847ff93ba27ec26d88fc8feb139c27089d48f0747f48f945318a6205148a187828fb341a425347958ad61cac39c8b910b091b6618d8d168cb719446bd46098cd21e522cdc5a30b36408a2abc03701b603140a286d900d512d60bf84b101110dde2238377078d11ce09a812f1db50ade679873c84132a646e8907e837f3f3c16c9012827b19646a140e390722a640df84c101c6155c1af87c520de04f4428920109e61964194907f105904f610487d9027a06fc07185570cb6130441c835f0f8a41bc3e390d10cc2018c030805f09e613dc18482b70a4e48040db83210c020c048bc86490b9a1fd436680f703c623241d684aa856f236c36681e316ce2342104c7d9027a06fc07185570cb6130441c835f0f8e434433080b1015a150c27984f706120adc3fa86cd01ee075c0f188d1075a082461642b789820d7c3e2877520de1f1c86886610c9e018c030805f0a4e48040db83210c020a043048301056e12d42d18ceb1eb612ec0be847320aa03243ff812b05951ffe3f889e88b4303140d080370b411f6609e81bf01c6155c3ec865a896b018c030805f1fbe3cec2cf84b50d3d196e260883906be1f148378025016202b42a1805f0ffe196c44c84f3102e044c7a68bed08f2322a3ffc4c11072009433080b1015a150c030805f0ffe21b444c84f305fa192c62687f48fff0d7c3e2906f004a018c030805f0a4e48040db90211fa20c843008c2505ee218c78e885a8cb701842938bb32401155e07181bf098220cc2ab80f7105222ba2abc1bf01c6009444288af016202b42a187ff1072130440284f3117a32240cc87cf0e9e155c28c865b11491ffe012888517da13cc32dc4791859038e456884b1026038c08980b1015a150c41c805f11861f647a640e3906e204c0df80b1015a150c09e883900c2017c4618b5109ee21ac44d88bd0cb61ffc7298f3b1e9a0d9407147ff917a018402f812b1d4a0d6c1b283011d12192c4308ec88cb722f4473866700c6018402f8f1f1df6196c1ad87ff060122f602f9109117a3bbc0978ee4917b04ac09a8f32913720e4056809f00be06cc43e910903363bbc0958f32906f374407b883911ce212c909871720de48041948d4310f91ffe03180610c92484c38b906f0d1618042d185cd11a91f6616983088cb7017c32d8de510d5196e42588e700c2017c17b82fd06420adc8309200837f196c05880ad0a8620e4031806100be20dc3ff864f0cba22f464487c520de226c2939201226a41647f38f5d211a34ac13e84b5184a03640be812b022a06fc3ec489b8ffe20dc45e865d0cb602c40568543106623145f688cb11362014606c0ff0fe92316012806300c2017c82c8fe71eba3b1479581b7192a309422783cb01b205f40958753213a045a45ec8c50fff20e445e87ff115922f641b865b016202b42a188ad1072018c02f8527226a3d74846812b102520de32d8851115e20e402f8817099e020c0cc88e706be1f1c3e7876f0e9e332445188cb17da237445e465b81ee196c42888af106e239c4578bfd8cc21fd241bc839099e205a32dc021002a042c41c865b106620dc4564bb3981a3f4241bc65d01ee32cc3fa465b8cb62fb405880ad0a8620dc05880ad0a8644d441c809f00c2017c5d98813099e3f9c7ae812f1f2a06cc1b2821720152ece031805f1e9a40b42599020906f20dc3338bfd107120de89a86671072017c4258837099a14647ae87f9025e400232dc839016202b42a184790a26196c5d9913519b6212c266805f1eba053c6cc87f899b711e441c8cdb1b1536660978f949b171c9c4494cdb8cce2ff626680f70fe92ece07b8833115a2314414c2bb20b5196e41c8479004a1c9c5d9413d9072196c09e8828918b336c41c48298cb620a44564871a20248d2414c8390fff133c409465b918a196c3ff80b1015a150c43e8839013e204c0d9819b061a3e0a3ffc65b118620e232dc8c50cb6362c438465b8ffe2fb43ff8bfd0c7a147c289813f1072196c85d87c70e3243446cc8527105136666468329115d362e41c87ff17fa149c32d90bb0f8e43444144bfd8ffe20e45fe8832905318bc8668829063e366269fc0d908e612f23ffc8c50ffe027c05681b30162017c2a18d3f060e443269fcd3f015a23140308021192a0c8485e47ff9a7e23143ff8d578652325269fc8c5013e02b40d988390cb602c403088810a86205c0cd8f791cda085c4b14d2b80c2017c7f382d91eb9349e1d384f69a1b0c8464a4cf38e323232675c0631d76168c7654cdf86120da209ec4cd004a221431e813c99b71334659c4e71009323615d8314991713341af87c70ede434466488a32426313607b8c2d874e12aa09ec4c10e4e04f2612c5a31c49303602f82d91e992ff62938850833b)) (q (ReplayFast.packedGroup 6 0x2241aa827904ee09ec44e8dab1b4a370c22d8cd28397072c2b2865901ea070c8a682af19ee31dc08d81cb0a8e36cc6e38135018a11a446241cb8386046c07a8659055e453463b80fd1b6e196427941c3855e095c2e080c903861d442e080c903861a0c08d81d704d200e432c82af047e0c3412b807f0d7e462411082131b7e352430a8d59039616d46e185990bce36ac2228d69079613544d541c3855e0de41ee8659055e0ffc18689aa823718345a881c30c1a0abc12b85c10c1a2d4432b8d75023603d415882a9055e08fc21d80c90cb21c2c37486c5061a48a463b87110256118c654843d09f91d4611f870a8b830abc1bcc30d1b65095e1868c5482370aa4157811b018a02f4676922f1889046e3a8811b07ba095c1308d291a661e8471d425787ba070c69983eb086e1b1c69641c387ba3aac21d411b81ea0aa4157823f023634cc682922f0b821c2c630411b8ea203d4157823f0c1a3a4c08d8cfd18b21704386411b855e0de432b805303e6070c011825701ea0abc2e086570cb21a0c157823f02ce1c346278c4b02361da48ef821b18d6315430a87b5060a31b462d82d30ed9046e3b8846318ce10f40c7811a96a30abc74948b7887e33c23a8cc790c1b0abc1308e928b83196409a8cf518ed0de61868cf68237195c34182b10f66109403a8d7681eb0abc186837901ea039464786570fe6348401682a9055e0d0c08d4379816a03d407280e70cae1fcc6908c8f0042009c01682a90236334c34182078122059a08dc62f0c6e0bec10382131a9103d601080270c6e1a0c31a82b1055203d43068751191e0abc18686570fe6348408d8db30192035c0178019005a19641548dd107760de42e0460d81da2d440c282af061a335c34182a90c191d4664782af061a31dc34182a9025604d46548cf701da061466b860d82d209646b88343062236922e0c2211b7d16d62e08b8e86f310f432b86150bd632c41bc86b1118a084c45b83eb1aa216d46ea43798cae17ac2e7843d22a21d441098c1906f2114c21843798b3218cc3178fb505a6045404b817f02fa18343e48d6907d60de26b4c6571692078c5204c198b32378c6b48c190b6a37d2658c599196216d41098c9e9ba3323c01c843d07ba33c40354c77861a321208dc2b105520abc08d40f581ea02e208dc4c10042009c08d85650aba347c22a90f6978303245e0411b8c6e1a0c31a8c7701ea06ca07ec11b01f931de32b87f318ee046c7494c8f855e1b5208dc659191e046c26184cd14a1046e6478ecb0235323e32b8c8f0236131c0f18bcc991f195c32c84c3099a37ea63bc65701fa374463d8c8f18ee154c8a541fb88b607ea766c4c7165d3b2e2638a729d9348f42314ec5888249626acc28b1ab209a23d0c04d0f413aae32b865900a63aaa760c00f078d39de73b8ea79f563f4c1098ea69cef3b0410d82151ced3b067cb82211d0138d671a8ffc922f0ca448b4ebba42628ea598c66716613ad61f583df1d693aae1dd837f086d07d61dd803103e93a9602880e5021502ae055800c892f11b426384969d4341ac85b90669d1313b42b24e7b87661df246ac4ed11551e0646a875c815701ec03a83a90869029e05580a700f601dc3c04e718ca23bca736c63f0c92170a40ecf7d025e3d0a1fdc2bb10390fc62e783f107f51bfe31f86fe9cd70cb474c473b87661cea720cad51a0e1e6c3128e409cd309a41358e4d9c9a1092732cfff15a9394e33e8d2b8bba34aa728c4290a6e1442723c329238648d244fc657113d38be61b8e2f1c0938ee1f58d2c9c67196427a4e2f87d637c265ac3eb1bd932c665d8cb51962032460c4dd18cb237445224e2d8192031c6cb4e0d8882118a6fdc1e316fd358e3318d631e7937466ec8a569af729b40f0898e928f078c0ef89f4913f09840f746298c520b22361c1df0cae19640f189d6890f07844c4411b8cae19645b881e3149103f608d80fd09c2139c09c81370cb2305c186848716b503f609c81370cb2227c7068a5101fa1b543618c028e2b07cc0e28dfe8d870d2432c8a510cae2dfc0f18c17180e0d6c1b28c1b0d86054486a8bff0622303a361cc1304e6195c32c8a5116fe078c60381ef047e2fc4060807f0e2a1b0a44fc4870dab0c3460b44878362300a08dc95f121219644a38d7b1bf637442608491090e13644ab86d5100a227c08d895a913f179c44f4d7b8cae2562163c5ff1af5046e2b4865f0cea046c3e382c70f26161a3a2c6a10e8938a606488b69c4b17ec7db486f8cc621ba711cb7f1c422f3270ac4dd1c29386e5a08e21164938562718b708f43195c32c87a09c1b136c07f8a729c13244c0f289749bf703dc341907a9bdf209430b489f8c3e227c2b24dd19bde19646e88b629bdf195c6f78a5d01fe257a6f7c5dd1bcb13844ac4ddf92f603fc5404dd18cae19642ee8b5c86330aec11883189b83078c90b485190a21fdc30c4d998cb2420a3f1c2bb0fc5142e0f08e8487170e2c2858c569b170be417e81911b8a04826bdc1e50aed34ae0f185769a2f0ecc2534cf38bc6185a412c45d104933ae340826507a5336e4c9823114fd068e2a881a2996719742ff9042991719646574c818a4a4642082c0d902e20412626c71b06fe0252612c65d1a0d2fb67a484dd1ffd2ece02884a697230cc415e831296a31a0c0b248f1974a25ec2648b8291bb) (q (ReplayFast.packedGroup 6 0x952081c46d0cc2136428e90bb11821f1c3e287cf0ede1dd43a78497229212f469f8555008a05c40948103019a1b5c43343bb945e019453888711ba90e2e18e8c8a85b70c740328a710a3a14645278c8b14cd0b5610181d4844b0af433742018cce0ca40ec91010d1d076e2378d95223a141a0ddc1b904d504563278e2680cf13548ed406580ce28fc032855d0ac213040cc8a87150a0454517800d065229e42ed9026822b01944064067950a2a1c0dd8065108a212408a861f0c2e3304260860100ce296c0ed8a670a5606da0edc67b0ac2035405c84570a2a144431a881e83772a1c2e78a8503761cac3e68e07098204520ddc5e714fe17a453c8807132a04540acc40f23050456032855c81c32c7491a406780ca06a42b0406580ca0d4452d406585b62a140ac86170b9e202c3e2877520de1f3461f87c70c360a5c327851f00ce0e2c29c8a67150e296c238865d21ae12ec25e844f00c9019e16d8a8502b2185c2e7880b0f8a1dd483787cd187e1f1c30d82970c9e147c21e853714b6299c543866108e2435c25d84bd00cb05f414085cf1086211c0338a7f0b3e168c1e287bb0452089407082d5007206ec34c869700ca1b7408a406782fa0a042e78843108e16642f385e30c1628fc53c87af0e4a477c3688067045608a40ed82d904010e2e54281590c2e173c40587d10e82186c14b8845109242bc51781d9150d0d8e2f4800c85b72a140ac86170b9e147c16d4159950a147c3008159098206dc543415994b6212442285651bde173c3008a850a3e056452784c705b70b6c543415988ba05621a8ca8509aa24420acca850a3e211442481590c2e37bc3008565098213b451f8a871cce0b6c2ed835114f105662e78a5b06c613041c583b30b9e1304276838b093e0e3c542880b0f8a1dd43e387931222156c330851f108a212453c83bb0a1210dc0ac8a6708e212f40868341061a37ac4ca86d9011622fc6294159886e05646454509871e2a142e7880b0f8e1e4c28f88451092354429c8a8705b6180430d87b31bd626521c5c43b08620e2c255850902c2322a284c431071612ac20d843b150a202c3e392330cb2147c5338c5708e21424018918302c208ec3428a8700220c443e443638aca0d8c218838b094d0d8e0cc8a8514b6198428f83a7147e13440fb8c8b150e0b6c300861b052e0d8c4b18a2e9017202c52d4eef8bd23bb676c8d59075215d40f6804b0875230e18d88c29b271e4c3b785850cfa364a772c153071e3c5c3e388890f8937366e68584903b207474c4ea99f0a3d3c0978ea89dc717ec2ff89bc9dc305d40b987c89db719443298b249db30ea46514ed796ca13844b04937926e13448ff4937926e13542708b20926f24dc26389389bdf37bc30f43bb894a0eea769c1ff02260b8272cc4451cb13b2e7b98f35025e3a02755c6631cc3193c902462983c618a272fc2bd0f751b7e02083950e120202314c6550dbe19fc395871f0c5139762ff81e50f264344314c6290b0938ee1948e13191232543e8854b1c75396e2738c889c771d0491a4e179b5a32226fdc63b0b89378e266835e82b3056428b4dd594b628bc6e8c3292401371e5ab8b45099a2cda6c0d0af024535de018904c9aeb1354442476b88821daa6b4c171033d155e09a85568b170aec2c54d598752165a2e8c5d10cbe46a26a8c45506fd0eee0288e8d07750e1e1c390a09a770c8c1988ae09a4704dc3ee911b0f9533e62248cf88a53013c2944d138bee36041894d058636322a67ec5dd169532d629e8bd6996314e48654b5b96b632c472f82131ee132c610e82111cb92d6e7b48e5b042e3d9a26dc1e3057646a21bfc37f18ad05760ae84db09c2139c5ad4b6380f6115468944db82ba2e6c0ae84db16c525264a4896f12a2130c4af47e18fc232c476e81391c9132c6099812d1c6125266589197129132c626c8e16994318f432582fa99330c7464c48c3855e0d9a0e5c8c30395323e3238ca299070f740064c79a0922922453c601114d1ab619882bd022613543564c6d84622e42633c6011e820d3262cc38f2305313e27b84a8989739d40064c198bba2f3a5b6c1950a851bb687c8b6d16ed18ee324863b05f11bae22181810ea91b0614a8d22884341fc15a437981963062134c26906620de2091c31d06d5001e22180c30a06051437686eb02461b04210800701012fbe0668bee849f01341274c4587ba1b1a60cc275231907f61be81fc971f05d469d45bf8b7216fa5a8c5b11a9d26b62d183c89357031409d806a926b0f7c561492781aa13f248bc0ef190523160b982730ea9222e038827923191ffe07681208feb033c233476d88aa0e2a2d6cca1191916a62d685a883fb102c0fe4751a1a63364829470b89c2139c5b8468786522c4a306cacf06462c522e0c32906622a4a2dac5b513360cc44e045b586520c8c4d6437984d20c8c49a4269922e249a0e5cf811cc204cc79641639116058a0e1d06b159d046e3fa87fe81fb0d2c7ce4089855e022436a40f588821a1a044c2af061a070c12c8075023603d432c82a9055e072c0ad8c771ae24724654808901fa095e2798db68113095c2a3812b007236cc06480891b6e15745e08d1f0882018c6d542578a8e04ac01c843d1b6603245e080891b6d08d665a8e008113015c2a3855b1b76110c11a8dbb02fe036403891510eaa) (ReplayFast.packedGroup 6 0x84242810b0fc20d040cc84c120d61f1c8688e9b1066044c6b541bf905620cc17b906d064231ba056c025037e228447383fb068a21ac05688ac868b018402f8574815b109405780ad05a60cb41a285a2837f0094212805f0e2606fc0e583fb89da038a0dfc025015e02b404f806100be06cc27683fb05a60d1439381bf1e951c9e05780ad07f60b4c1a2842509aa017c4578e6b065a04cc7a143fb815a027c02f8025036613b43f080f703321094393882b07f621b2393c0ad013e017c01281b309da01842bac5750e4d1c4e030805f0042005408588a30fc20d0432e84c1033242ec75c87d110ba1d0462f82f68bb311b40898df2804b20c438988931002176407b802500be072c2608bfd11091c4e4498025084a0664400871310b620c46ba906b0fa21d0477b835303ae0a5c2cd471380be018417b8321004a361c442462b894a48a22ecc05f068220022d1c05f0b463d0c25990128b47018c030805f11323d422cdc06105d5109675f842510f2179c2cd8063002a008c71b81f28b370c340308e76884b0c3403180610bb210942cd8fa51f2e168c7d6459b9d7e166c2f48fc0884b00540118ebf084a166e2cc9219061a176403180610b35176643e805f061a01842ec832105ee215c300865f0b323afc90c862b0bd221d40ff89b70ad21cd2315c05f061a01842ec832105ee215c688887c8bb318042ec887d0fca22022ecc5992431174e0d6920a897312e45ec85df169d12e62ec85d316910fa61f48ec3209e415a146c28d145d0fa625c83e91d790b2e40382cb0c56235a29ac1130c11143e4a38d7a80ef01dc715448194aa3754530447f8e26126222bd23f08c910962f481f2879719844aa4377a0d212aa0aec15d12910a3e33d864d04ff120423f803281db1114233405b8aca06242ae400b80163c3c785805b01d9086e037879e80b738c402d840d04363c4202dc28f1dfe38c4064844307ba3c342a684610ed21d948e7837701aa38c4064806300b6086c788840b16a23c147898e2904fe30d43f087551e1206140388453084a3bf21bbc16d02fe05ec76e87ff1dcd0a3e10b8e3081db3c2c1ee8f071c620a3c07682171dfd03b6064844307ba118c02d87690ece1d948c4853506ee12dc76e91c9004e03b4773806f02f61d54136827f124e3c4c22b875b1e110dde1ee8ac307963c142ce840f1e210a3e71880c908863c34257854d210e11843b482172312473c77f8ce106ee01ac7898f090fc20a2403d8457124d002e00582711dfe09dc77e8e3111c23772005cf0b1c3a3c3c22183dd1dd2033423087650ed2473c8c4817500b62e3c3aa8f090006002c1478f13135a3c1c2878f11043638c2287c3dd081a38c44d58f0c851f01bc77380711dfa002c7878f0b08860f746438c85051e3c1c1e384b7180a3b72147c28f07fa143c43185bd16092e3e21f80cd171e325a5a8c6151dfe38c45a882171de92d461498223043a3c445a88ef09bab29d42958a569b8b3e9c5e748399b5a19ca2b7d06b20e23a3a238c52108e215bc41c84bd027e066408681969b8307848c2459ba066166c7e94abb94be131c529491b88ba186a264c91b09922494263891c899313242708aba9237246c55484d5156136560c8818506d21a9a1cdc39b232535be038826f231934fe4478b43099e250a533c5e914ce13141cf4c43911e257c59a84e517352fd60c7845521d600bc8b64b398c7e19242e24b1da34628042fe8bdc84bf3c642f1825f0c3d2bae1c385cc95c7345c3238c50957b04fc15b4317845a0c5a543c6511c492a1678d9212936f197c2eb86748f7f0ca453f421f843e0762291c5251aad0ade15b834e86ff115c1bf423386460af48358e391ae61f1c3e8812902ea03644db87190e8245948338315069a1bcc038826f0466032c3df8523033d209e413834294ff0d3c53ccb1d0e09299e533859094e317742f08adc94cf31f40f585968523328414885748f6b014c2c787b494b743fc5fa4a4f96e217ec5ba4a3f95d6180c57640e181c2322213ec27d04f23ef2306c1d712f117062e0860c945f18fc31b86450c962c123c7c0ef0f1d0926324863f0c8a192c0e98248939711c429584ba932b0cc490049558cc6197455e49378a7a2f1a05fc16f017d14160cd85048aaf05bc2ab40f5819a03d21f4c3e91d6912662fe8498926b17746e04911888a310a452c4ed23e121c610b8d3490cf110449a4849817a229214ec2af053912d609684b4908f062c88748458bfe3f6a421c5fb15c5207e1628dc48fdb17ec3f6480b8bf64582403c65321311ebe21e89ca8e4b17f48b542538bfe094a36ec9552129021e18d80868daf24dc8fa46d18a8e45f234bc51b1add1a26161901a8cdf0214721460b96562cfc2938b388bb71b1c21b45a5809e432205fc0bf033d089e2248551044e47043bc459f851e31222bac63d0b4906060c08689220915ce084810707c115561d48430841b0a441064505a46a2c7472d43bba35a141216dc323044901960328a7105b628bc488819b07762a1a284c3b30ae61644323857509563b3c76f43518bd2187a16dc06514e20b6c52d8527150d0b6e52d835105b60c845428c95150d0b6e1a885090db2265416d8a850cc240142ff8a790a6f3bbc006450983320d4416d806514e22a148bb835e8a0f071411e4497855e484404343c5859e)))) (q (q (ReplayFast.packedGroup 6 0x17ec19884e70cba193c48285890d5e23bc682893a8a6314c45a0456f863a15bc64487c520de1cd419886770a621ea418a833119121f1c38c8a391c2e3d543f381d70c12271a39acaa319162a8464487c520de1f1c54f87d9190226c43008c53133915be3278b4b154e2d145aa86630bf615ac85d87c71cbe11ac5218f551e2a273c28c8d05167d135e070856f09ae1cd470d89351bed1cd6070856f09ae19dc64487c520de14c44ca8935146d19de64487c520de2d044ca8b2e89af2d2c26b8a4303c63bda305c5fb0f2915be07080c7154e2a8c54d8eb31542322428e87c70ade0c844d8899d0db2066432e8aa1153623042938a9c8adf201455340fb898242ca070c0c70362038407d810f0add1826116829c8adf06c440b40fb8cc62d2c0d880fb021f13042b240fb8bba290c0f1883881c32a9c3ff8aa2818f08ec063810f01f615bc05680e08a0b182c292852b1659038615e906b01c21dfc6b987c7025214148688eba81f7031c11d80fb021e0cfc30489290d5a2b62304c67710320c1c6d38d990e6a201c477893903ca18242589172900f0af435689c503ca20aa33bc93f0d5a2cba087cae1128a043c26a8b36821f0af43318d731d8e04a46e98a4281f7031c11d8807104a03ec087856f95b61ee456c410f821e2c8c3dc8b20821f043c26c8531926a28ea087c2bd0cc641ac66a856f01c235cc3bf87c708a205d409485050d5a043c38c86770a62163207dcb2515ba2d0407d85050efd209606388070cc6209456b8a210f2224a2415c6090262023a3bfc2bd20d633542b780e11ae61f1c3e884510e321d045c8858d03b209bc3bf48258dae206666a8c6301c1205e87d8cd4900f201c5944813863e081a403ca430cc625143c8c4e11819031e551833f04762a9c0638659060e369c8418790818f19745098a9b018e303448c480595421ee454e4315866241bc8db90c50a3e201418a46af8a4a1aba402c13f07c91dfe065877e900706c4091480196ae0af43348b49164e3b6c237851b20fa15ac5a947ff926a284a063c0c7153508ee11d8d3b151508ee1918329154d074e0e9823a8ffb11641c347f98ad2197c3278ee48fe3175c5a347d99542146454f4791942626743ec81e51b591ca63c8872915c91f66552891920da2a723e9c23118791ece32c864d0846127c218479f83be078451e479b85761c9204fc09f02d11d6e2e891ee8e6b290448284d5146d1c9e5a4893f09aa2cba389cf3d1b96075c360c0f7199e3d4c87746ab9b4201922e8c5d11481024e18f80928d27191c3258aea8ba307944e645a5831a427a1bbccc90d56378a005c00b06ed01de0058076851f002c147427f801609fa2d1c00b0b49166e0058a668ae7002c2b94575801637ba284c00b0a1115660058b628977002c63943e180160f8223fc00b1b01093e005824e88e7002c360442580162b4a1fdc00b18f90fb600587d8873f002c4d7437b801620921a7c00b16310d160058e968657002c7eb42d980160e7a158c00b1a3d0aa60058cd28413002c3d941db801630c20dfc00b18d1060e00588be827b002c85740b9801602e2019c00b0065042e005906882030d3411682971bfd03ee7108b4081c70c8c1c040b181623a12063c4c7153902c623f879a815f075c14e40ad9a7e310a04fc18302d5020e1d084a68053002c04890ef05520ac4667816900ee43dc2148029005a060a031c20323a9017e48b812080470dc41ca40218576174200ac31d2331002e011889300c6008c00a813d0015005644184e1001613d400a81b101c5005602f8021002a042c041406380462002030c2111815008e071800b1532018402f8023055e231c2e780c70412428c2cd86370c5e0c2418081b1101a0c845ad851f020203ea011ca99015e027c03080150046018c18481ed1cee166c2f488191a421082031c00b016202bc030805f00c618dc31780ad06020d6430f861b0bce184a080c06100be11cc0808c9f042e2fea080c12f02522fda07dc8131f16205a063c00b06362a6400a8023183a1a12056c06100be18dc31782fc80c7350c005405583361562005c30d0015009618f826480170094031800b00aa200c07184ed0826002c0128055074e200a02ac05500161fe204cc51b03b501560058025084a02b407180fb02020f74030805f0a8e06fc2608813100a19841af846d0fa21d0402a851f0656031c04c889d1e69026603586b70dea1fc4031805f068a0264226819f1e8e0b641a740c7818a031c4b1434580d61adc8e786f51a060fb41a7432b80c6017c72484b71d390156260835f0fa21d043e287750cc21fc42a38061097612f402a834f069a05c4065819f0de61bbc8e7916500d606847408ef7106e0dec34940558fe2151c030805f00aa0c840be82d905ee3a0444e87fd0ab60cac7b98fcd018a11043e941bf8a8e0f7440981bf10090b66030805f06420b6417b87fc837f017c33084c71e963a8c0df8171018a2fe40cf41bf80c2258c14b90c2815b12140058021002a02b40df88050216131c78641bf8016204a056c4c110262ff4402400b804a1094031805f00420054056848502161f841a091630ab6002c42588ad01fe3b7478384b71e1d002e02f80150042121408587e10682156c0308345037e03fc0058ef4837f017c00a8021090a042c1a0819900c206fa1a2c05f002a) (q (ReplayFast.packedGroup 6 0x28489242219d3208847d141a18ce2173c0d08cab095a12ac30b86430c8e192c3d940638af2018a0eac31b092d068632c801b0dce173c46381d503423544660861f0c2e0acc0c18288834307540d0801b0cb2173c171855d0a0a223c35e902d17d2187a171c1d50b9e006c46381a1102e197432c84c119121f1483783a11982187c30b82b30c02183c3468c5706420a2604a842083ab173c0d08817119613040ea851f1925075600d880d09ed018e1018063083a07520d0ccc50512068400d85cf118e07bc32c867105c60cec32c86e70b9e0e741d7849f084a0cd48b69113027a33aa144ccc503421964338828905c732ac8de84ab1e7e190c32584228513196433886e70b9e0e741d7849f068a193419a8c4c843f17744bb41a18c8e30b2070c6590cf611e43264085874e104200dc0e10036438c30780850342065400d90e301c2021430781a103260c3433882f705f6107c37385cf0cee0e7420a41a18a8a0a242a1408581c2006c871830d0cb21b9c2e7808503420b8c10182ed043e0bc2171c1a121c61844042830d0b9e48ec39941a18dce19c4070801b21c6183c3088085061a0f3c20f8e9117d619dc17e40858036068423c90cb01c2438c17181a10dce183c30882030109087e08583af08290686070801b21c6183c308875b05c6107c3fe860105e6130485d81a10f8e1f143e787d124661dd43a78741043e30641de84710bba2eea1dec6e701720e9c86d42f38b9e105a178c69d0b7d0b8e070801b21c6183c18686710b9e0be417b88dd0dfe30141e783f9237909e632c810b084909260ec8b06810b203c05c80850cde10ac019421f836e12042958527043e2bea10ac5dd170103ae07585dd1d29072e5ac919081d7177479c401b81c219c42e7801b01d6183c1e885c70b8613cc2af40eb81d6006c07085cf042a0574279824905e20b8c7a585430312063c7b1806f01be40a420b82e31f020334176901305e23d2c0be82d3083e40c42228281039627a2124c01b09e6057410a80eb01c2173c2af830d1b6e2db43388510842b03ac00d8b6d0a86064c8f240eb8036038433885cf09e603ac30783d10b8e157c2e141a18656145440c40eb8ffa006c0ae90bb0fa21d043e2877509e60c346db80e10b32173c10a80eb04920bc41768feb1e96404c038827900b20684809902d2052110c2e7861d2062463c14b8181100203341a940eb8b9e03ac0d0c41f082d03ae3388db91b6e173c2af864d08d640a481683dd05a61b9c2e1861d077a12fc17982a91e963e043b8876922ca068478680eb245210622afc5bb082d085600d84f3061a05748148db91b6e40b407083dd0ce2166416985cf1f9e08542e2881f0c22362c1248feb0abe1c04388877110563e0210acfcf0ce2192431d82fd032204843f982151f5112fe3fe867105f6463c08684bf06550b162ee8a028037038487187fd0c22183c300854707ba19c42e7830d104a080c20f85b91062147c3ef84c10ab606dc195801b0d2a1a9428882c505e215f420a9229068115f64a989770afa2452352ccf71b4a36ac6d98d7102e60174066844108ce01c413c86a49063438c308860f0dce12ea3fec65d0ff9209618690e30c22209416288310d2a0bdc0c990bc9063438c308830d104a0b142b0882ba43e472417b4825861a438c308867105f248ec17e48198bba2bd2400c5dd16291ff6330832b8bba2e8a070c32b0c92192c40c80e10dce0c3427b90ab07422002195c7fd102e180440c832b0a3e223c0db47fd9032038453885cf0ffa192c59c8e6d05da0b8c363882508b214ec2a1818f0a2d209640b8c750a0a0ca480a47fd90320384338832b09ee196437385cf061a223c6dc87ff0ffa170a3ffc6470ae612a2195c81901c21964373830d09ee223c4128db90a0a203c23c8cb90ffe0caa412c30d09ee223c816481994e21f7c26090e30c02205c28ac32920e5144618682fb0326460402f40858a2a052404280b88a0b141440b4085886e1444042827e81c303848718601102e41cc1948a7081c317842ee80e08a0b178428248178bc233f2403c0890d4d20167ba8064900319643ff869d08491ffe5d984a88fc717842ee8e1a8fbf1b9c2e7855d0aea15923ecc4e9166d1ea63d4890709aa29123d4c4c709c224223caced70eff131c26a89528eb720f4744828903ed171e30783d10b8d1cd639a8b9d09ce258239ac4cd12e115f623684c70c9e0d7c2be87c68d5f14ac8bd457da1a20aec366857d0f75040e29381028cef192c1a283af18fd174626a84c712950a1e3388286851313b465e4287850e0a246fd45898d9a33640ec421f843e385a005c107001515be29384cd036d14d614b8321100504160948104811f023c0638b490ca22a945ab83310cd20c7429a8b430ade2d4c2fd86af19162cf22b7cb4914822c9c28e856f139a17442ff8db48adf0abc5ab83311bfe43bc11681d70fc514d604785318612005224dc51b08de126c909408f818e2d5c5a48aa506620cfc2988a4115be023c4a183071b4e36642e88535166914c62fd8b5289af3694841408f818e29045ab8adf067e2a9415e83311692224444a8801167a19ec1838da52022420c4e685d10eb61f7c860808f02de0a6c72c40e19d9a2c9200ac1b1002a326466681950ac1031e06380e109ae15bc6e390650a621334597902b0ad6) (ReplayFast.packedGroup 6 0x28aa399ce850e37078c0f089848e17005433186730f8a1c843858af5145624bc08982b90b820b7a385c0150d4d1c0634e90dc8d4f19cc3e387a50d4d1bfe118860315c91b4607f8dd6877b0ef453a46a78bf641dc2b58e650d4b075c1c784388d3f1e9438c801520ee15ac73281d7071e10e41594105819a04122e9c067239a48540c2839c89730b6c4864287850a0a1a014c31f00510c6e18d85d2803f007c25c40ed819e03b234bc6671395068e06681a28d2b03143b542ed8bd20bb233bc2ef0f1d19be23d91b8877714641dd465b8caa2222326c6510db5136e2ee84da8c7709d472c4623819623122ecc17517dd001e0bd800685e30bc447841a382ea068a284ce7b0a1117461d391828b8f39e44744439812647ac21c45c3a35e2b522dfcbed0c461e622ddc4e909a225722dcc1bf02c91226327856b1a0e122434f45b597aa14745c3457d970214745e7456f955a1474562451193ea14744eb449f9762127a282c4c10aca057226bc2fd09ae08c45d844d78462127a25fc24115c9128e5b48b70893f2dac5ba422586620892240c4f3205d11c681c91be886b29bc28e8a4c87eb490c90a847d095106860d084d9099a2aa21e8c4d91e490dde4bb8921065a24ba195c86308290bb61d68596818f0e9c21d4015802a031c74f85cf0036231c19f8511060a369c26b41ab971a06aa16cd10709b23e42162c0890d090ace0328a25131639e450b4221960e147457441a1923e1384555410f85b2328a00ac015018e173c7764015821e005406385cf0429043e00a81a104420acc00a85cf1922043a159c22100362034859851f09820c246868c9884430054159421f87fa105210ac3772379072e38582ec802b005406383a7237a2d9c00d85cf082a0ff41c5833f0a220c2c0f78220802b031c73a801481d7195c83f4015802a1304075855d0aca42cc28f819900361324495878107e903ae0758015802a006c37385cf0c2e3304300860f09760f2c28f90bb036e1f1410a832b07a2176410f4063961a14745784015802a072c03185110b9e41cc64487c70fa21c643a08c67003620643dc8505152231b458441cb9832147410a40638dce005406385cf1e7e187c84086010c1e04f40d3831d0036018c8658b6d19bd018e00d83cb21761f1483787c724662ed40e590730662127a00ac0c71cea0b14031801487eb1dfc19543d1803611c200ac2c500360c2437385cf0c2e3304300860f0976147c00a81b707a22002162c0c71cea3cfc30083f50cc610d41628c19042a136485d8cfb0f8e0cd44024435818e39d479f860101d612fc1fac01b07ea10d4240855f0cb6128a1e8c01b0b9e0f442af83cb20090f46331900520d61f1c3e2906f0ade0a5c30e86011d1e0f444d885fb141915be83587d10e821f1c8e5834d07a226c42da418188a206022afc55f134a17ec4d4455f8bfa17fc56645159dc63e24588448187ea08c42404511803617742e045058bba27d225fc33120e5128e5678ac509b2384a24fc01b0bba2b3c55f8ac52322380c2818696892f466c4eb85fd16f9120600d85dd134911c62ee8ace886b006c2ee8aac87eb006c2ee8acc818f00342f0801b018d0fc61f88cff1d5e0fd475b44178cba1a32208c5cf118d0f4658a8bdf140608c475043cf8cc60ae407f84e11ba504a66e5888d02523ae21dcc627159d0e9627484dd12950cd6868904885fb1b444e9851b13d5012e025804f02d50ad6059805e84f315c4873837d2099097e1d2825e84c73ca428f889a84bf15c41dc82788037006c2e7825f0036173c19a86171982187c13182b51cea425a131c5cf00361eb419a425f8cae185c30f825f1e060abc21b924d04c5097e30f82af0c2e195c7f18f190c1e097c1d1868505fa1c6a1dec329145107ee0fd8616875f38dc025886308690e767518f0d026a3e021bbcf030c2d0cd6006801a85fb45b4413861f086e098435342f799121f443a087c70e320ca470b833903b10bce2e88de516b90bc61788b5f09aa2532178c4e1098e256a176c96909b2252a031c4c10fbd006e00d801f00c6177417685d70fbe13b45cf8b7b0cc21e4453b410f8cba17742eb8b0f0652391c8398199021d0b8e018801d03e106862ee81a080c7006c87186010bba0684171856f00c50bb62eb8972856717742eb82b285c7175c5cf42b3973e2f2453b897306ee2dea0d5cdc5175d06862eb8bda80c7175c5e44051834e0da200fc5dd0bc21fc200dc01f0b9e006c02881a101ee2034859851f0982018c29c86170c0206dc10a85dd05c5007e2e7801b0342231c03180b30472007a031c01b0dce173c30b861f0c1e04f2028c01b0b9e231c0d08cc10472185c307861f056606ac00f833b03de18040ae806305e2205a00fc5cf0c2e183c30f82b303560cec0b686e700a210ec218815502b60e2c86f83fd045e1a6c2f885f30022210400f83f500ba3b12028c6590ce2014425183a1189a0d145f485bf05f106ae37385cf027a1d6405c41a180361b9c2e78cc10c3e185c159860f017206840d58561031e1eda0d0c01b0b9e330430f82b30dce185c30780b90c02068417688170fc60bc60db851f0a0a420486542ed8036173c660861f05661b9c30b860f01720cec46381ef0342018e33886e70b9e13cc20b83cf083e10641d5834500c60c0408e803285c72eec52d8a7c8513))) (q (ReplayFast.packedGroup 6 0x132c4af43c392de134c5cd4375816e46c21a9c55d0862016c3b043418aba15942f38574866b13a4268895886471e4c3d28ad5226617d2183ccdd07c21092176cc3d15ca0dcc225875e85c3232c6938caa85bf19842668c5c85b7267c28e89a28163078414f80b085673e34556423b8cea4884326422b8ad6341c3528e84826f128c5b4851b175d04c609884dd09a22912098ca37098e28d206ec0c900d501a64c4851d131d019e1e88a45099a2922009c8630825002e033800b0026248c26a8ab88027002c009806712ba253c2dd84cd128222944b6401380ce138426a800b0cc6130400a8b6107ea19d43e390d109820c1c0328dcb01ee1f82005c06700161324009800b00ce2474266891f09a2229448c401380ce002c26480670016135427484e7156a229454e400b8026019c00a800b0f061ea43318675066a1f1a009c06700d2004c00a812d098203746b181d715c5004e09880690016019c00a8137114a004c77589588027198c00a86750f8e1c6400985c6826301a400588ed237624ba034c06700d20054098412d89820eb464784a68027198c33a87c721a2372c6b187c50e420ae4430801281bb241426889088017019c096800b0f52005411d822a8027010c33a87c70f4a193c2b58c471a0e07743dd80dd06ea004c3e5423b8cc61a9c33a400b8cc6005433a87c721a2130411d87fb0566002c48642b3802a19d43e387a50bf615ac68386a520f108ee32c8dcb01ee12a43219082826f242c33186750f8e43443c984c11b9603dc256888f0b860eb4238412d802a019c115823b025904c633186750f8a1c8415e832305be04c4437412d8f52198c33a87d10e821f1439087c721a20ae479e8dcb025a04dc170821106a508ee03384e909aa198c00a822b0cea1f1439087c721a2130415982db05da08ec4378131057a0b7a176c8d505da03dc6e5883485db0eb446a8dcf0212191c1f681e90b290b6e27384e909aa2cb426088ab1fca242a159c06709d2005415988a5011d0ace27384d50cc619d43e390d10f2613044858b951b9603dc2e1422b80ce08ac49583070cb2420c19f82691b4d08ae033892b00d3019c27384d500d22bcc0dfc8a5001901a615e806709d213543318015011e01a403384e709aa2bca034caf50cea1f1c327856b1a0e1eec1c781be80cf00540338069152a248c15989a904560192159c06700ca019c0348015124619e43e390d110d2459c3688acd00162aba034c067002a198c33987c721a201a415982db11f50ace033806912620bb4032406980d2005433186730f8a1c843e390d100ce019400a832305650bb600a871280d3005433186730f8e43440338069137a0b6e824806480d3019c43d80150cc619cc3e390d100d22c4400580651d362bb2034c067002a198c33987c721a201940f18f3c80cf019c034801505b623ac33c87c721a2433448042db80ce01a400a82db08d6248216dc2db120101a61a0806700d108ae33c87d10e821f3461f822a80d3120c00a86790fa21d0403482ed0cf21f443a087cd187e0f0c115c29f0a5a077c11581351cdd0f0e368899e80d3005424084830cf21f443a0806905db260c14f81d9143d01a633c87c721a21b3433c87c50f8e075c0ef82ed1e32269c4ce865f0ada01a432d89a1071e0f0c20244839422266c00a84828903120433c87c70f9a1f443c990d1187e1d044648e85134a286c14f852d05a204d4115448194220b6c5494341868211ae74f800c8683019c00a839d0682286c3688aac868319e43e387a50f260d021cec30b063e1c021a0c5fb0ad6310417ac6a515a90b6e2b585fb03c63102159c6631e7a1aa410890fc837f11ac6e740a98bd23562033c4b90cc60c2c00a86730f8e434438c806705ea0b6c0eb85831e7a0e7467a84810b8e02a400a86630ce61f1c38c830b09ea174c15940a98bd2187c66080a90a8206fc92183408903005433186730f8e1c644c28c6d14650e7618586b500190b6e25c801506160bd433186730f8a1c8478c839d0e16120427a82db1f52491c14f8fcf0fee3fea240c4b906160bd478c848085b719b447c82db13c9120600a86630ce61f1439087c70e3243442408903056628b415e8ed289030ae482489b311da3b4c4dd439d9e3217a4428869e823f1a748414067802a198c33987c70e3212e4185859b00ce1ccc0eb85831ac6171c27b8cf5090213e43f0811f073913de00a86630ce61f1c38c830b0d6a0acc27b877e8d6b1ad400a85e916ce3fb43c48d1119b51cce25c830b0e161204006420b8212041c1fd40678b3612e400a86630ce61f1c868830b00ce075c35a8f3d130a08c47f68feb0bd213da033c59b09720c2c78c870b090213e47d492471f9e082c03c87f7005a282492188ed00ce26ca240c01509011c2e25c873b18a204240838e7b07f5166e25c831f1b0a0054005830b001a12062f48480801700342f482ed0b360eb426281eb00151a7e2f48ea689731a7c38580150cc619cc3e287210e6612e452c47338d3e1c2c00a86630ce61f1439087c721a20ae4389905322aa223450147138cc619cc353c7c721a21f443a087128d3f1c2c00a86630ce61f1439087c70e321dac34f86a70e651a7e2fd869e8eff0c2c2e9476b8cc619cc3adc7c70f26078c742473385b6171a385c0150cc619cc3e3879321a21c2c39989b92092) (q (ReplayFast.packedGroup 6 0x13142c881eb071e172c1d18b21051e2cac24d80ff127109e61e9823f04f10f4e54e8f1903ae28dc59a83a1802a358a1b0cb330ad617ec1738b3684f72ccc51b827b165e15ac2fd81e3166e2cd4173c0151c3d09ee13d86710ae2178c78c85c5166e075c0fc861d052e2cd400a870684f733cc59782a5166908160ef820389320b9c86641f196ae0ca456f41818e3628ac0ef89b88283275c0ef8a4a82171a7c1528671013502de2bb86aa8137196404d867b08f20e2c6c18ecf001602dc21283a1232502de04d8d830cf619641c5800b0bde11e42b380b68137026c32385670dce1ffc05bc57309560e3c2608e1115aa150c2c3409b816e3b3c2bd82a5021606040a0809521ee07c434e83d305ca026a0c0c6e7016e3b3c1528659084a0e843378785087505061fe841b0b320604102897f066e16c430d80110d361a74364814100e20b94174805d089e09ec117842d02fa080c8c183e11a8e0d82101c41b0d9201746a8842f0d7a0f6c061816a83030ff42bd854f0b9a179c73e860f0c2a315c6ff83a105c614cc1f085f48217196401886890406042c62b83fd0c1e1732085c09521ee444c0c040b78cb215ec321864b20121b9c152810b0406109c8de80b6884f108c21340b7a0121b9c08586430cb243dc05b818183de060234fc01b0549120e00d848288eb101400481ab88ea06ac5d141fb83f61052349c015022919b6558851d159111ee30f861b0b9e11ea32dc1e505764502328c23111f90f662d783d88c9b10fc3bc444d87be38321aad1510d4212dc2268ec106a9191601d806b1c5203147bb4475835611d2128c29f04a118e602b805d1d391886228844f2041174e70488fc8b933f242268fd08b07006c3f243fb8bce17221d7c4c1216605720ddc31f0375082e1d6820b0b210af618f8d991916174a0e7c1cf05a10a4614882bc815339d41d480a91db2160c1d783fa84f319c47f185e31e3209e4029882887770e3c1dd43b78cc2197c5cb43a387460edc1a243038ce20c0a309cb850a3a2f4a2fac1e303c2261a243c1e3090d17be23c86890105174e29d86bc8b4b078c4c9454383c60192280c1e103c601a21dac1e303c226321a7c5010d3614cc2f786bc867707840f188e882132f5c28e8b8880a30c7419d80508107020c1a783b5021212b229fca730a3a2942294caef0a3a2c2a240c7e91bb511ce5398dd914a110ce23c848085db08c417643f193fa14744ef43039eda039418143ed94ea147452943cb95da147458443758e8a008a1aec1d701ee00a216ac6450c6e420a046c08d05a90d0e05980b50c250af61a18ca0854b0024005421f9f26291c52441cd874e38fa010c5cd081a1712004c0150011005e8968368801315ec004801701220c7415780871a0a37fc0e282d503e5005e004831d002e06c486e908100421a741ad8365012a393c62640218956056c06390aa802f14c42e9831d00120a9407b80210796073433987c70f26005c1c58ad521020e3c85591bd0bce087a152c1650b4a0a9429f83a7189d00861e581cd0ce61f1c3c9802103ae17d2152c2a502c9073627381cd0f36242a152c53f0955005e542806480130c740048091002e0a941ae921b1bfe43bc8418c39038a14a460e42a58866002200bc017001106b6617870d18c9005e04888bd055e1b6461c8dfe801300242988621057a06b400b82a506ea0d74239861a857b046c0d08067057a1c92152c1a70a62005c18e83090a860aac09e82a50c1e3cfc27c8db911750a960d38531002e18842fd81ad0af62b4433987c70f261e9456a838f08620fb420d83f1054918860329045058e23ec3c889da87db3d6405c436d8c723952004d081063a0c241b4836d22260dd466685a5032a06340c88e8d07f2454c34e802d0d0a0fb467b8d711b76335c6548c171b5e352413b80c5001100867428065058e00822fac31d06120da4106869d0d0a34846a48213182d17c607291528bdf154428745d3863a337a2e3c1b101223e3c45e45c38062395a2bcd213223a323223dc601064510ce18488c2868313b4219423b8c9e08ec3108d7c83a71b9c1a041818af2074a041c47b0105038607087b282d70a040c040e782d6039c2f742b38566382a010c0211409129e6cf8e51094d16ce6178d9b043a34da16fc2df14bd139e5cc84cd09ce25722d3cf451901166e3008dc88aeb24343568a588907120c730456d80361c144d887c6886732e42194543863a0c241b345418a82135426889448a831f644b0420b8c8e082c25542d58032042404f41d385860b5205bc67100f208e420e81d3016e1a4a29ec91b0a8514b6207856489ef19ec07544e589ca138c85644578186115a272ca5709a228ea26bc5e90b2d073626b81cc84a309448d290d289c31ca474244d7a36a23d426a89e0821f0fec08744cb8ca21ec2264c68717c1128e2518bdc89730cd439344838c42120a254c5690b4d004e0098430894f32c405c44a384622802159ceab0565127e70d8e151c45120e3288ef888eb11d45dd4481a152144a202c53d196a24dc2908bac87e304dc26b8c3d093d0fa62188cb707d10f0e1f88e80815b02b444783c287eb3f3c0998f3487e33f241f58fcc87db1b3c674836a83eb163c0fa43878b660e1a0d2c0c503490fa61f883e887c31a6c2f883df0be50f465d08bb90a562f821e1c3c309ca) (ReplayFast.packedGroup 6 0x144283813706520e040a44137816201a4290410980d20f2a058c051047e02c400d810902d214dc09b82310c2502c6028823f0a6e02c20a0cf6f03b102c6058806900a216d430981410e0a14743e8908f15d9050603480510b6a184c1a88b08816301a4028814100c602c42be414180d201440a081690cba1c147cf87d1211e08820b4c069065214a20a0c051028208c409b414180d2014432e87051f3e1f448eb8220826f01a4028867d0a520b6c0f08250814f0bc4034c0a700d20c74028823f037604dc00d8169195e07bc0a08d3d0bce0f4c27c8d368283014411f85010a1e14740a04137814e00240dd806900a219ec18e8db10ade15f40e78601002a04dc63691b71e7e1f1424f8e06839f014419880a7082e1fa409b871918d906ee0b480a7002a06ec2be8e5307d906ee8408069014e1c143e387c521a21e9483781bb00ca098c21a41bba19a01420b4c4f700d1029e053853e8293286428e8a14814f01a433d80eb014e0b6a09bcbcb0a3a2df2053c05103ca029c2e7879b0c25029e18e8069195e014411f8613046204dc30c87c1014d04de028823f0c2608c420e80a783de3462034c6ed043e01440ef8015242e2ed2028c0510dda01a42358451026d01460b482a300d20244235831d014e073c31b862f00a205246ff90ef227a06ec4bf87f3034e383a0a4c091063a0ab41b282070372052487b84291cd10146048831d00a20a9c1cf842921ed0a9e89e8366839f44dc151416982d20a8c034846b0dda002409b4169854601a423581690afa0024084416980d20a8c16080090cda19a43098331039e173c0b4813f22321cc43f788a70d19073e33e8069039e0a8c004866d172208b416541cf8ad61cb439787570e720bd474241698cda01a404882a3063a081c18d816901ee0b1417e82a71bfe43bc11681d70a7e073c5c842fd8ab243da160c2a300d211ac16d856f002a19740e586730f8e1c6416042c58546420428942c18cf60c7419887c90a3e2e4488c822d027e37fc10385130c6a3022034c2fd0cf6159c15180691ca603ac28842bf82d208b475642a385820afc15142c185460e44160831f058a0fc40eb90ef011232bc228c67d08a10b1633e8451063e19ec162867d0aee019a228cd2b043d0b160eb82c521dd0fc633e80b6862f0c7c38287bf06521f1c3e881990e321d04103831706990e4623582c104420b6c1c883f114d90c5e14b813f062e37fa1f8c46b0396082615d86791bae39cc10487d0872314742a742db96fe14745e642c1802a0afe294831f0a7e08bc084427f84fe491401942a38ace2cec1f883290cba15cc2bc82db0b06006c228870514fe1f1c3e287d10a9605d424a87930e82208c41089d50c0e180c1a6849b0546312c28884891a0e3a1416082bf008e0e422bcc2d3001515ce2b38b3b0652002c2b8c01b1f15159e4ee851d13f5153e235831f044215f41178a4a8a432a3428e8a908a0f2acc28e8aca89b715ac33e87ed0c4a344a267d0ef0a0e37fa262c3290201126e4fb851d13b112564fc851d13b5098e33e82630d150d4653c8d6685e3288c28e8a2885c3024404342cb855e37fa104c1d70e821b02080c20901ee484c38b90d1236e1cf408087e68413024418f8ccf02d2066455e411997ca2a0408c8b1705e20a5c1048e87045a37fc170420985e20a5c10491e317b20d44006420982322c5c19484950fce1cc4165820917a112560eb82f1052e08b41208025140d0bc608c8b1706520d342c4873d0e321f9c11681d701260b86503823117c50b2e08c8b170fde37445d2422f86520244117873d21a21c649098e8b191908be91a81d903320a5c10390ef027e1832104c20902322c5c1948be4841f194c1654209841e046485f8208841f0c7c08c820f045e1a12107c30d1b49082630d8119162e02245f28329041202d44139083061a369a104c119162e2f94194829703b21cf4868871911b2082418f81a90af22a02105c00d037f17a4105411995022f9410792130e3e0aec0df8b830ca60c741708bbf0cf62e9408c846d0c5a36c45ec856b17c50b8610781bf17060bc452d41bf841e0b840df8bd115020aec83a851907162efa0dfca81057606c40df8bd917c6078c4058e89003d0b865f185fd0bf6281c2358bd8841f25ec18e80f71502377c32a8b83041e2f441708bbf174a133c1a38495039a1c3a1a3c5210a321b8c1a3874d0332462a24ac3b317b217ec5f142e181ee377c5c182e1041f03dc3518091041e281a1e2c32904a1083e5408be30576083c39690b120a5083e15d823106320c4c09f8321041d012e0d8831d010e012c0ea420f900606c418e816501ee059c03e8297055e281c0ef820f05a22f6438e85ff0789083e6d8830f1a02083a227c6550dc110b60b182a50b810a4e2d882931a9d109e01b8bc0884b0dcc67c86bb0101037e378914301be051427d853a87b711742b043d380ce072c163811a8747012c0f64361867223440f1899686732344500429d86721aa20f5ca3703d60034597427b8bfa08c424a921284f30a7c10241eb83d62cdc59884db166907ae13c81eb166e2cbc13d860116662cd432e801506c21f9433a81d70f8e1e94572822d053a0ca456c428f803632ca13cc9c5146e07ac5978b3704f232cc59a42798bba2cd20f5c5e3146e0f4c33885710cae221c13c89c50b26))))) (q (q (q (ReplayFast.packedGroup 6 0x453c02b8f3507ea103403f863b07b23f5203fc11103d501a677a80211ee60dc422083c90046219c1cb866b0ad2453c6c9814f1e6a1e747b081770c7612a2031c0211ee635246a5813902563f3c79a80631f92103405891c9005e03c42d583d680c70dc41cb857b0fe6472202fd1c91e69013e22284431faa0dec7e840219d02066409a8ecb1dea039409b8fd10042013c9218121180a0c0c05a8f610f86218c7e38fcb0a06089c7e6404f833204ec7e781351dea3b2c031806901ca18ac7e38df9009e453421d404f9f920dc47b080c5090a013c36f8ed4809f06447e280b302c2017c02781c505d609646ca40698332038a031c199180a3b2a010c19902763f3c09b8fd1026a3bd476580e5018a35246a5863f0c92018c76a803500d20bbc1618fc50c563f1c01085c9056a08847e88175018a3f1401a805700be01b411b823d047e3f5403f828121c100866028f61084a3f2c43186c7004208f402f4069833204d477a92151d95018e0cc81351dea3b2c04b921503163d840c88fc501660b0c027805f86223ef2027c23704b2096c17540038006018c76a400380be3f440018f731f9a154422181cf017611843b3919f010200d474040038006029405080a303b6035476a8fbf00d2013c35f80a1014602940ed8ed51d0200d405d807e809f013c77a80a1014602940ed8ed51d02000c0e791cf109204ac0588f34809f028405180a503b63b54740803501aa000c31f864b039e3f3404e8d491a9603a402780d1038e168c1b78e3503e607b42bd858f047e3f1c6088709072d034606a82ea809f035402782ea816303bc8e440a7a3421d8a04bcecb01de0482031cfcd00be3f4422180030176034c0688e811f7e3dcc02b80630cee3f141a582730346094437740639f9a017c7e880d11ee615440698fbf1d02073c05d80a51e6a3b2c6b486f30dde1be48e783550e2219140318fc901da3f1c5f985af1fa9017e86d805f1d01022e07a8fc880bf022c7b98fcd014a017c04b8f3502e2029c7e7855301623f241be90a10816018c35b86f5064902c62598694814f022c7b980971e6a05c402f805700063f3405d88b31f92110408480d3009a3efc05891cf1ade3ef40e880a700e601bc7e58f6101e6093a053c00301163dcc4598fc90212034c7df8057012e3cd40b88fcd088202ec02f804d0162473c6b78fbd014e0a347e240b180060bac03181c719c5029e0458f7311663f2408480d31f7e3f3422080971e6a05c402f80570696188c37781a50a8e0a2204bc00301de490202fc08b0006192431f80a11a92352c02f8eca8117000c324863f014a02846a48d4b1d02022c02f81b507e9022e05280a30142076c76a8e81039e2124359919f016101a611f824b04863e5c7de81c7046d018e74081cf10920a9a001cfcd014e3f2422080691daa022c7e78e8101a23dcc0698fbf012e073c05281691356000c0318fc50aca2db2031c0570c46018a0b4cfcd014e3f2422080691daa022c7e78e8101a23dcc35c8711080d029e0538fc700d23b5406980a506fa42842058e34814f022c7e78e8100d23b540688f7302763f342a980d31f7e025c0e7838f02d2191435c871101da19347ea8fcb070a1b1c47f85af083101a6740808b1f9e0284034809d014a025c05180a71ee60ac47df8e81039e087c386406987ea04e403440a79d0200d40458fcf039e26ac359919f014d022e0458ed505323f247408fcd0882073c05d8ec90161042676a8e81006a042435f80a681170a6404b81cf0176034c0688e811f7e04dc0b48fc7009a0704175806b044600dc7e98ef5081e129404581f483833f3414c8fc90882073c05d8cf082d33a047e481cf017600ec151806b0d621ae48e787111f9a03447b980d31f7e110402e81cf017635246a5882d08ce3f2c2a381c11ec201bc0b7862306f235bc7e28fd502d23ef209bcf73026e3a02151ce8101a634d47df4299812e02946a48d4b05320a8c153ced501a638d2151c097116601f421d4299881a0e1c45a4097812e3f4405080a3014a3f342a88f7303b63b5406a8fbf043e028405180a51f9a15447b981db1daa3a0422181cf01763b24374421f847e092c121821f1f2d081e8a78f34821306640e780a1239e042204bc207012e3b540698fbf04ea09bc7ea8fbd0116167c17540979fa23f3422181cf012e1afc36291cf0e220a8c7df80d51ee63a0442482a7026a3bd204bcfd1040e3a0404b81cf01760a647df80d51ee60ab477a81351152212214cc2990dd10ab67e68443039e02ec5d382a7839e0284424878b1d95081e7e68fd10886081c76a80d301a23efc1518e8100ae3dcc7e68443039e02ec3b282a70436088476542a780ae1da43b291cf0bb2000c03542a3839e1fd47e642079f9a3f4422181cf017601b41038f3500b205fc67242079f9a3f4422180bb1d02015c1038251843608866028f60843f31247de4207839e3f3405d8c96839f3f3405283dd039e3f3c1f983e71f8e1f547e441cf878602940e78c291f8d073e7e681bb87ee3a020b4c28d0eda16a484b41498b3e3ef209bcecb026a1cdc77a41099092038e765813500d102c601a80a781760202034c78b1de9018e3b2840680a302c4031805100d208c414f88da80c7018c053406980ca018e02880b100d2038c031810918da1cb485890cc81c7014407180b18162) (ReplayFast.packedGroup 6 0x3a02013c0531f8e010403d800700063f347408057019238a4358805f00c63f2422988630d8e10347e980691e6a009c05c855900ee05b40c38fd11ec235747e28443065e086a013c003000e01ec0208fcd00c63f2422988630d8e10340348f3500a63f1c7408e29239e02cc7e68e810192015c00180271f8a05f43ac804f1c9a222c7de4027852a009a034c185239a01b427e4063800e014c7e38e811c521ae438880c900a611347e3405f80023bd406b80d900bd014e217804d807a3b52020c03d1daa10bc7e3805300023bd47e780411ec2036c0b78d231f9901067e68fcf007a3b542178fc700023bd4248804500823cd40a88f730aa60412020c041009a3f42020cfcd007a3b547e780070a9a05447b98175019a067c37c871100821dc2026c50d108d00ee22c86c707ba151401d818f032a1be47b08fc50e220c447e68fbd1cfa11842228fd480830f9c6228fc8807b01047e78fcd00023bd401e804d1f9610fc04e8062809b01346228e8100023bd401e8007000901360208fcf1f9a000477a803d1f920f9c034404180023bd401e80071d0200147e680071d022f147e380c307ba0f0c2008c4506fa3f4c3d78b8b0d8a1c4419984648047008c1be85471f9a000477a80071d0200dc0648041214210f40268fd308022ef2026cfcd00460df402086c71f96428422c8fd100e6412c7ea843d21e6166474080c900023bd401b80570a8e1ed40b590891f8a1d9c8cf82eb00fe3b54026840280ff000477a8457182a08fc6008f7280833f3474080c900023bd401b8547000e000c1ee840900d61ac435b86b90dce454437a87110082119c21e84450f8602e43088fd480833f3c2a380011dea00ec7e88563096a061479a403b800e064c0c48f351ad23dca011c5471f9a001c7e3803b004605b47408e2901921adc37a804108863f442ad819f1ee501060038fcd1d0238a435c87110a8e1de2011c03b1f8e151c7e680410ab63f4422180231d01010601d8fc70a8e3f3400380031ee603347408e2900821adc7e586f500f6114c36388630172103403691cd1ad23cd2036c2871c69010671491270c9900fe22c850d0a8900ee7e38fcd0a8e001c7408e2900fe1ae420c87110c9a3f2c2f388628047001c052400180023b540b0803e800300047b08157007d00060118f731d0200d405e80010a8e001c50e80be8047008c7e38001029e06a40d88f61040e3a0405e805700da3f3401d8fd301020104220843f1f923f2c20586c681033a0405e8ac6808305dc00391510eaa1b4c136832f05a60cf47e2403b806a001c20080048047001c7408bc51f99003e0338472800b212405e8786800301047e38fcd0076008c0028ea51e6a0004220843f1f923f2c205807b009e38d2000c0a31fa200140508fcf000212cc7e4845902990006002800f1f9200040bb8084801f028c7e881891f9a001c00184591d021b9c06480b904da26d4042400181423f3c7e6803b07ba001c000800f0d620374740400f8d4245441e3800f022d00167408fcd1ee6028c7e880a11f9e00ec1ee800701023b540aa8f6102de1f7400280df1e69020606680070101001674080a31fa202847e78fcd00760f7400381551ec205bc3ee86f30de21be48e791430e2226ac002814509f6429404540a38046028c79a80e5008248a47e340a381423f3c25880a31f99029671486b90e221de2051c54d000e255a020c0a31ee601047e640a39d023f340508fcf0aa6033401d83dd000e11a471440a1804613ca040c03515fd0106740800702b62f1476a403b8076008c70c8fce807713c4011c0071f9a008c7e78041013a24f40408fc900760df47e680231f9e01042a688591fa100ee7408fcd00463f3c02080811f923f1c65c803b00ff001c71486b90e22193403f409d87fe3a02042c14f1ec102060118fcf1f9a0f9c020808103d501060118fcf1f9a12141ee8085074e3f1c65c80a11f920204020809d1da902860038e811c521ae4388803b0c9a3f2c43185af1faa11143bc409d80460e9c65c8fc707ba3f3c7e68485000e02747e48e811c521adc37e803b09d502761d38fc707ba008c7e78fcd090a001c43387530dfa13ac2a9815b1ee50106433804106e90216011808500460e9c65c83fd0861025e43191bc810312bc2598fd10e6e3cd201dc5530a9a3dcc8458fd080473f3424284a509423f1c0408e810376001c6a48d4b019200ec71486b30d721bec3888023072a0e647e4836f06e610347e58fd300f6218c3cb857f1faa3e5c2db85bd0b4502067e684a51f8e06ec24280071d0200ec71486b30df6008c1ca8fc906e601fe3638fca8043101415281aa800f3f34003802100a73dcc0af803f9a92352c342402785521872003c0211ee6001c79a8e8102563bd46a48d4b0f19001e0298007078600847b9914f1dea3b540c28121004e013c01e8062800f00847b9914f1dea3b546028f61030a048406b803f1f8e001c204807f1f9d001e43286c71fa2001c7e5407f82723a02029c2eb007e3f1c7408fbf10e2014c2c7871503dd01a6220806381863b24040403f83763b541c7803f0ee600847b9804f01863b243b1403f9d023b547df803f0e923a047df8ed500c600fe35f87690dd200fc488823f04863e5c0a48fd480c73efc7408057008201b40108f73231221c411182eb043a018c77a80691f92)) (q (ReplayFast.packedGroup 6 0x4c03b848505e501de2428015129e123c24684851086390455d406981ba01dc0568015114a03c427480f3071e460c03482c711e503ce056807701ba229407884e909a219f40a9810b12b503c606c84d503d5037603b84c1015a229406e84b880ef01dc077c4c105e61b5c009c3a91cea004a03bc94f002a01dc246851b2006341a03bc0ad098201dc04881ae80ef01dc4e88b650cba3e7a03bc0ad0982198403b838f06a503b62688ba281cb017c25c405b817e1f1c0568661098e130400a8077071e1b9c2ae81d308f6016c7ac83230a3e0a5c09e8201147d02b6056805101ca130400a80ed09aa0e9c662918301ee03044f082c7057611c43de8e75076d03b6028801512ae198433a87c7198a434407b80e9a42601b2072c4c10a32138c26681eb197a1b72071c0ff041d037e03280151d0903761d98d17095a10ec32181611b61036e00d867481b3036400680bc81b301b44a28935128502862fe80a0809f013c382403582561682002c0350009023618f808c81af1a0439f83a308ee11ac0f940d387ba0fa2068d06d03d503262fd822a817f006c38240bd947a2d2c5a4808f0036485c0eb80bd15ba0b843cf89c8817b2d2c5a4865d011e006c33a87d10e821f1c38c921703ae0ca474181d9053a08b414b80251391012e048804a809f485c73f87c703ae03dc027406781820314539803d143200241848a6d118e178c53781ff00cd00f653980c5007a02fc05e8a6c817f11ac060403d94e6006c060883b14ea1c143e3876f017e3f8c78c85e3071e07a419b825f0079019e461820d000100f601e805114ae019c8a440c594e600540648065018a29bc51d80c108d61394536810b00a216fc01e40c9818229d452b866700ca032453685fb0ad629cc00a870500fe0b9c3e3838f03ae1e9421c40c9818a39d453740c5818a175c53940c594e6002c2cc8a7321ca1f443a08a7514520ef42c18fb10699030653980c100d629b4061c3630f5a0032035c06b017903064c780c314ea01ac537883b0016006c08a80510416030453640c38bfa0192035c0c3131e29b453a865d00d5030e7f1898f14ea019400a85fd07520ecc0288df7037902f653780bd1ef6075c170857b0a1d03062878f7a817f29cc00d8a7514da02f433881150136014205ec5fb00c901160f2856b0bfa0aec11886cd1c96450438e8717008a0b3c39c91b704a612642fb85f90fce0304140844b02f2465205dccb9206a32aa053c0c3014d02e600a811881630d846da40a5814a20540df8975016217fc2e888fc816302944af84ed12de02c44c08527057902c60528815037e01b4276896f0ba602c44b285191b6902c627680a512de257c40a81bf12ea02c4499806d0ba611e48bf87eb1ba22602058c8fd00da25bc18e897d01620e2c4b240b18ad60aec28c865509820d1c2508844814b005403180a501622564260806d17fa03dc0e640a58162256405284c10cf21f14837892f1ba225da031c5e916ce0eb403140b1874e130433c87c70216460c0368e5d11f623e42fd87f8814b13b40528969101206fa052c4ed12ae198426080150ce61f1c4b680a512d63e6419140a589da25b400a89570cc2130433987c70f263a1456a85810ff201b6489806900be2432034c06d00d22452036c065002a24540528705055e11ec3e34069922602c4487865d00fe01a42f38905072601b2058c06512260a940588903122a180c02040b1922a244c78b87c70f4a01942b585fb002a197c83c81d7014a180c30485f6814b244c32e806b11d1028e0a1861a80bf0d8c02f800c814308c41e2409d8652006c2b88c630f7d024e5078329137d022e6e08a0303be29f2042c3611a41008e19d80228103485489d84aa80ff019403bc0151a0d01ce32c83dd0d0a10c436383e080db042c483406b9f3e0192034c00b002a240c48a87050fa21d040a0804080c7328c20a838903f5017e2aa83a90bca0caa029c52b15f9013e38c803f863e024415f8092807b00f44ea803f08d62dc201fcb77007e0a92026c5ed00830ca42c1403f96ee006c0288b79022a00f44ea846b149d00f601e8ae700a200fc5b885ff03c22ddc2418008807f2de45bb803f00361c143e390d1219a292201fcb77155600fc78c81d70742292201fcb7715562dcc4db87c721a231e201ec29f1492077c2c48b788077049c372913b0a25009e0f0898a804723dc0ef890c800f058c7be400180023dcc6a48d4b007a0bfc76a400388ba1dea000c0011f9a154406680031f9611240ba800719cd00060018fcb000210fc7e6400180463f3c0008ef5000e3f342a984271d01008e7e8802307863f447e680231f92001c0008ef51d0200dc062806b0d721c440018fcb088e118a011c0031f96001c4598fc71f9a033401183dd1d0222dc714402388b24284000866f004613c2001c04d004e3dcc0018fd102ea3f34020800380063f240138f731f9a03340008ef50d8e00fc1ee8f611d02155c27d8ac1007501060138f73019a001c7e88041009d00fe0c7803e8007009c7b980691ec205bc037805f00c63f340298fc700f6000c8c1806d04da02e40ca8fc5050209f420e8fd480db0f7c220805d1c8901a66a48d4b23b9017e7e680271ee60334003805e80c73f340138f73019a001c22a805f9fa201040ba804f8aa2067a020c0531f8e001c37991cf1c52) (q (ReplayFast.packedGroup 6 0x4f40b8c08906c104f604486570cb207bc0428e9306ca04f4282861707b613cc69b416b80d204d43c58c7a82d30c3467b86d5026a05243c58c7682a71a0c31a8369032a06346dd851302a5055e32b813a82a7195c23a40698cae196409a812f18e201a464d4149829232a20a7c0450e0603ba0a5c12f186d021632b81ef0109052660b812f19ed05161fb8de0828309a46d2413b885a369206cc0910cf6036c0ac81ae817b0ca41c140ad85761222037d21306ba1b3200cc00d017a00641528019001a01ba047c17301a101fe237852507760b5a037c0bd00fe036200cca41003227340378adf03e20402037c019139a0abc00c89cd099e186a00cc06f001a290411f8019167a02f42ff81e51b6a146c5938659063a1a140f7853280df2b7c52081f1070100665208019139a003405e81e50bfe2d5c36690d10e7a36d40478051071601ba047c019139a003405e81e50d9a434439e8717236e0aec5ab806f0032273444b81b1011e11e46588e5116a611fc19086ca811f06c41ea401996ae0034047801914820c7c048822f15be0abc89e82d506da37fc056812112fe0c0200cca41005e00640168b57112e0c7c048822f0296203c13f816715be171c22a814c824f0a9409341378a861b32096c0df145504ae06580f481cf0c7407388bc822f143c08b412780a20aca08bc6cd00cd04563ad80ee8223288c577805f15d224d4578410981de1f1c082c64f0dc101ae03586ea81f701ac31d40f580d61a62075c06b1c79034603590ce817f01ac3aa407f81a203d40758a4300ca02fc32e87c700fe0e3c2fa87a50ad617ec21c40eb83c603460758da30f8e0342075ca43017e03ac3e340f583ae03ac3e380ee81d71e4c86886cd01bd02de02f85ea815f15840c1861a80a7014c58a405b978e29ac02d805f1775016e02d89f3002a0b1a02dc05b08d62eea02dc0af167e016c2e88b6e815f02bc5e385e10cf21f1c8688c831776459c53540af92ce134c5c9405b94d62f1c7298d8f12cd011602d8815008a082c4ba404580da016c05b8933057601144b7897d0caa17ec2b5838b2102259428c86db108a0b3447e81d705c1016e0368045015e0aec4be88fd0bfa02dc499805b0836014432a8d530642025407585d31b6902be02d841b21ed016e057822d00b625f4036846b12ea30f40f187a70eae316466840af816e24cc02d80af00b611ac4be89750bf601140288db500d9016e47e806d03be01b44be88fd0bfa01140288db4808b01ac02d80b7126625f4036881105c223f407d8975008a03d207dc97d016e24cc02d82e111fa17f418e86571b6232bc320896518a216544a8838f01f61d2a07ac06d016e24cc02d82e111fa25f42e982d10ca21c7438b82bb059e46dc24c85350625016e05b893300b603d407b80910d4503d602d897d00be25d42b585fb03ae02dc499806d08223732078c06b0089036e8c190f706fe185a05bc0b7130100fe07b803e816f01b419482bb0ea2040447e4071855e133c629406f9ace2b7a035c06b00de1f1c03880db0cc202fc458407180de1f1c391806b016e01c4078866305ba236c10c867481e301bc3e3806b01e2041433a40f1802a01aa037c0f10e3202dc0378071194e214a078c719119902de08480b701e201ac03780710222002405f80f48223017c084806f00e2392c41f410980be01ac05b81090012234c03580f1002a1c12084c0f100d602fc08481e310a5042603580f1017e017c46941058cc2217a077c01b01dd03d6725885281e3017c3e387a50e3203d462380f081eb233441f40f1919a019205bc0b701e221dc0f1882e81e320bc23581df103503be0098678816f20bc03780711c95020e86381d880d7237c426805f119e311c3d587311199003e00780f50bfe08fc152801b01e20b1c0358083071e03bc28c8a6b197213046e080b681070a9400d82c710aa19642ff901d04762a0c28c8a6b0cf611e43448083098219e43e3879315aa0192078c2a500360b1c07a800f0bfe08fc033806d1466213c429890b1a6219e43e387d10f261e943a0911705420a6c0858a83203a03bc28c80650baa03c4193860506e618c207ac0f50012006c32e85ff1cc2041407a8009051e08fc007806b017e1f1c3d280650a321bfc0858a64820b03d41c5800e81eb003c07a82a5051e02fc3e387c50f4a41bc08280c50a32289c23c806504c6042c51641058ada0a9207ac69f0cba19d43e2906f0bfe3984659806701e738ec2a4917a801f01442ff800f05b21d0c00780510bfe019c6f38a5e801f01442ff80f3001e384a079c0510bfe0a3c64e81a11c2503c603284bf01bd03be08a82de81cb2a5c492819b159103768f4826a800f0cfc00340ad834e048a03bcc85190e1a12023c047004e2962023c1e3008d01a63f98cf480b7017c0f7404783be278a009c013008e016c238812d111d016e009805b01c9004e00985bb01e2139c02dc8a5008d004e2fd801300b61a4c39a405b8bf6011c0098015022a2a1c1c783410a81011e0098015129e017c17985fb0c521ea2009c01500d201dc06e80ef098202b400a806900ee03743ca87050f8e1e943c986d72166002c32e83dd002613ec33e8d071d0a08ac02d804705da274206ec4c108f232e465e8d17071e03c42a08c25066901de03484c1129e16ec65e80f08027130426e84c703d6) (ReplayFast.packedGroup 6 0x1430d845d08be14ec0fb81430326011c00286570c5e18dc34180af06d60c34180813a806f009c01b850d031e00140514037806e01a486a8436806f009c01680350c6618bc02383fb07ba001432b868300b2180400180571826308c6058c2718360174138844700c200dc0f78c2b04ce00e40a8808f180500de013851f000a1a0c6038265006d01a6023802280af015c01680350c6618bc02383fb004e016400183dd000a38b403482171aaa356c6a6844104e603440be8c05193d01a601680350c6618bc02383fb004e016400183dd000a365c6c88d8d1ada3514220827701a205f46028ca480c3167405c4059800a186a000cd89042e0002023c035005a0f74013851f000a1a0c30f861b0b9e179c14986010f460a2c1328037180e34cc68e8d2d1a5e34646908057088209bc17482e5193634940be80d0806f195c1b084df011500d6002861f0c36195c030841f0b86008a016c035006e006401683ef07fe37a2016c0370032001430f861b18560f9c1f98c2303fa307a013c00500d2011c013802d1b3636dc65f830905d2085c6af402d800a01a4716805700b20f74023865909e6151c2b0802d1952329465d8cc3061a110c1ad8467195a1d94139806a805b001430f85e70c36195c8e4802d0fe6493c0114069800a187c02c83dd008e009c32c8c13185630cc5fd8c2f0072110c2068c2300ba13cc6028c170a8e2ffc8e9846702f6306c3b28273017d01660138037800a186c30f865907b200dc00c865909ea08d2023c027000a186c300861f0b9e195c02381d703de0a4c02c80690cae2e8400286831752138411683b080d3195c0348a591c2e2e8a034c10d0c0201a483982a501de001434187cd0c162eaa034c62f0c6e0c8418082a480b3001430f861b0cae011c2e18061052601646198d9d042e358202cc4b700b1018622d87da80b300146c88c23042e3552023c027000a186c300861f0cae1a0c02380230b620a2c20f826500b20d8404581b7096e364410e8c2280b334e425b8d2c808f001430d861f008e16c40114047800a187c32b85eb00b2009c30d868300460a2c20f826500c2103c0238c071a6634e468e8d191a5a34a4716817f088635bc8c48866808f195c0234061800a16ca01cc0051c5a033c60940278982157432c815c8047008c0138c07042e3452013c21d00c1008e0028c131a3a084c6a24005804e008c00286570cb202240f78c0706c2270c01bc4f5185d009e0028027006b1b1c01a85da804f008c00280190cae19640138de908020ffc6f88ded09de022430a854703de37d46968037088a00e422b4027800a006432c83eb00f1008e32b823f03de08fc0118037004e001432b86150bd6173c00c86330c5e19645f88c2b180e30ec1b084450116305c03485cd18460a1402e83e711c6351c6178359180613bc60d80cd1dc2151c14080ea806f001400c803718c20fac2ed8c5a806f001403b8037000a006432c8de900f30fbc27a8e0080ef001400c865907d60ffc03484f51bd901a600280378d8e00d63d08430804f001400c80271c0a31ac7178c370f420512013c0050032195c00a8361238e34ca011c035047e008c0138283000a195c32c80371a8e15940288e191a6e09347058360806f021400280190cb234846db84dd0d8604c201ac0051c65009e00286570c6618bc2e7801f20c601e46bb4023800a01f42ed80230032009c1f58d7f048a34ca013cc0f048a301a011cd2d048a35e2002c6e7004600d401380d5100e0c3436a81b30c2a370c0028c55113e3a4c1098001050a022485a4005861a0f740348db7006e0012034c54707ba1034207855b0c4236cc0538da8806f1a0c09981391952453c03b40278cb20d9408e4023806a04d42e783dd052e18bc31b80e9061a0c241a48359004633b46038d2502e6009c0a7819d03f200dc180813d18f5009e676806902d5008e01a865702e204d4074830901de1f143ba87c724661dbc186865900460d641a486570c5e18dc3418635028e1ea4097808b0cba052c0f08027090e11b408180670a5a203486d851f097a026408681491319052e32e80ef0f8a1dd43e392330ede0d2432b862f0c6e1a0c32c863514b2292c236810300ce14b440690db0a3e12f404c810d14c605261808285094d051e32c85cf0cae078c179812f0d86022c07f8e7e825f05646678d09185e04f40978cbe80470f7432b8659008a01b401181e303be056404882f3035903a632b80e91a42022401141358d06196444f81b881d304d4074413d8d06196460285f0826b305c67b86830cb2052409a818b0be201da074ccf70d06305c0a481350f1601da01ac0351a1603a409e411d83620ebc12b4035827a00d4074c0151b7d00d608e813d07ba0c341848359003603bc68787c70f9a434461f8147198e00d40a580e8828f0c2432b82e9024235943f98d3d042630da08ec13d07ba201c0d3811d02a500d618482d3052e18bc31b8cc7060200d40fc8228823b0c2407787cd187e1f1c868801b1a1e0b4c4038359052e18bc31b86830cb204748a9818b198e0c040a581f901d200d4114411d8612006c68786570fe6051c08e88131a7a331c0a5802282a702d405986831b7e0da400d81950976054a09ec13d100e069c09e80450cae02240f7808506c2301c034cced06121a0c32c8069031604748a9413d8cae)))) (q (q (ReplayFast.packedGroup 6 0x424a025c04b1331000e08582a501de1f148379221003601242bd8003130a2664402810501e60302001c57b0c9e015c02a8005169a1fe400140578bf624d450640558f26014c1c78cb91956130407b8dd680a72b54823404b854a02744c240498f8e03bc152403185c21a7433d831d08d600c404a83fd0096012400c8053085e0f82029c04b063a025433d80dd04ce3ac4610809e80970c741b2826101ae059a024c67b000e024437b8dfe806319ec1ad809101cd0096235804a801f003c0128048801f0094589803114f601145e682bb00b600146778b7f011a003a018ca7b004a2c4c02d9019163a02c2012ca7b00620d245f084c905762e841e8866704021a3c14b87e921a21c6436690f103ae08b41208025140100c65f0805b00622c4a024cb1300962c4c500805917ba128c53d833903de081468d82972226200a018ca7b06921a1c1c08031140100fe041848a80770014018c67b004100be366921303ae00fa016caf9125a00bc0168af4805f00bc439820a805f002c51280ef0f8e434408880ff242500b65128af90016005408a8af68003000465740218002420a00ec0010d11005e0008684800f0e9c1a08063000e005c00e853b0042073419f802e802f031c016800702c2056c0aa801d074e020400b402f861610b480a4017a1ba14ec0cb80170616002c02b402d803a001c29d833f21be1af420282a5035600ae1b18508800f174400340178612005a003ccbd09da02941d38cab003a00ec06381550716056c219800b0616058c19f800701663d0c072823902263fa45d4823113cd00761d3918300d200041d384d7003a360c1cd8cab018e01241a291bd0852056c65e80a50982229423c867b07ba05541fc851f0e6e10cc0168289016605b411c8421020e0e2c183830d042a025c1a186391d5220742e7802b06c23d7c1888f9a805703bc3e387cf0fa243443a78741022e00ac0c0911701f60152015c0bb1ed603f4790401d914a01ac06391bd07fa38dc0f7801d02b601b200ec001018e46f400e8c57016a01d41d3805300c201ac255863d0c8600ac30d8357233a0bea015c30d0521007633780c702b60074017802b006201ac452810f05c601b603680010c3614ec1a7919c80db1a740b090dc80d700041d3806b00de01dc0364079969a045a03bc0c7237a18542f38e4f02b61dec091406f800201bc09280c680df0e9c25684ab0c7a190c323864b01c101b61d3841507fa46f2035c4ab0c7a190c3258423237901a677781ee80c3192c1a280490955015e2028dbc80a71e2c090847d0955011e0ec824121e100d61528027804e011c01a80191526170457a8b1509a20d7c64a87c5062a014a023c019008e015c0308a7d140603b40ef8ef680c3015c023801900c215d419682b90ea101864c888f7057213a4356905b0466355a02bc04700322b3c4d28a1b00ae0bda023c035004e0e7201ac02700320e9401a8a7d004e00641d2803500da009c00c83a5006a286c0138019074a00d403087c520de011c75c875d0332066c28f85610189011e0138019074a28ac01ac0610f8a1c843e390d1006a19740238791155a04a4088404780c21f443a087c50e421f1c868892106ee24bc79e90fd0422472a01acacf12ee0f3c5c040278012006419a802700d2011c01a8009140601841dc87c7063a06c407b871902ca04fc18c8bde804f00d4023806919121f1c013862701ee1c6418e81b102ca04fc88c40278012269418e81b1002a009c56640698012016c0238ed100d22b3c803855f1c2501a60048035008e016c0028ed100c21f1c910864f00d22d340358a030bfa2f7a035c52519a901a68688f3d0e322f3c4fa8b912232335412384ff089d018664481c280b719ec02cc00120fd015e2688ab6809f2b3c0458d62808f0004184811e806b00640048a1b14fa178438287c70e3200d44c88c6d00c900d60048a7d14360abc2cd861a805b2db40c68512801f02440ea400580b600b4007800b001e0014023803501de1f1c3c9801b15aa0e3c3d291ad0fa5011e02f8005006a08c4007801b005a2bf47418a62800b001400780ef0f8e43440378047000a11ac5314047800a00d400780ef0f8e1e943c9801b0cba0322002c00f00be00144f64035806a003c07787d10e8200b45808d6713dd00d601a800f007303bc3e38037a1a201ba01ac00f003600b418b8a26805b00dc007802d001203bc3e387a50f26006c02d865d019200d201bc00f005a0024002805a806b24d4032400581de1f1c3c9801b0af60ed4742800501bd00b60618a63001e016c01689ed03be005490b402d80b6003c00a804e804f1c143e387191cfe447418c400f801e017c5dc400f801e009c03889f0804f2f0c45c8a69004715ac0f280f10f36080c912827a801f016c5818329001e27c40808a68801f29a402d838d160500164f7828f176d000e5e4800f13ed000601b8027000a18d430d80030a2e00040ca81428003008c002868306d6011c36a830d0001008e31a80370006145c01380050c3611740fb4003800a186c01680350c6618bc02383fb004e000c002802d006a011c01c80270cae1a0c02c853900ae156c209842f075648440114059804e001430d845d008e18bc31b8683029a14f41b5819306020c140ab4057808e001431786370d060dac186816905f2050201cc07b004e) (q (ReplayFast.packedGroup 6 0xaec6da80250036011c01d402580a201d46da81c90dc61d1c3eb91b7089e1cf415d80272292130c08d80470049009e01380470029012e03a800f0002014402580e30089012e03b8028800300a4000804b009e01dc01d404f8002006c025802900ae0e02000c029001e01e400b801100260ca402c800100f6147c02786670cc901ee02f80030ac206640af9235086e1cf420d800d0f4a1f4a02cc05f00b101e6014800f039201d403c87170e3e4344837873d0cfe146c020802100f60ca491a81d903320a5c2b0825d0c3501ee02f80030062196c0064079a42603fc0224029809a0aec088800f00be000c014851b0082008401c81e522820032014c1c900ea19fc38f804d24261b3486680f703ae00a401c400f801e01e462c803880f3003c026838f219a1c7439c843100be106c00187d30019003e007801b00960aec19480770ea200ea03bc4c50035003e1c7800f00ee017c0014077887601f40088013002e0ca486991a51bf9003e62c838f00ea01dc02f8003008a03fc168800d0e3a15ac007872b0b0a00c42e78f270b1101de0eb805b06c6165a000c51b000101d602f80030bf60032039c0f901e901be009804d006a005a02cc01100260034001856b0bf601642654005827e001200cc3bf003101b61e0801880d7177c00c406987c60062033c4d30031001628b800480cb10ac00240418cf60012008c071009a005c194846b151e010400886e10fd201940278667017a318c347406588d62a3c00b807100821b843f4804d0652019c900804e802301c402680170652019430080110cf6001428c80670122186c02791c50ac244e4911406580e201342358a8f0006005c0208065000a0ca40108d41001a01a426d822d1bfe185406d406986521b843eb90ed1ce21fa48db86250d22140c2c640658cf6004611f8010808300342fe85fb002611ac0014035847e016c05040118042004a000c0010009003e0f285fb1fba3cdc1c7871d08761cac167807d1d0a09542e78f26801b004400680410652003c01a800d00820044194800d00820e04032400f82020192001c003001d0116001804480c7000c04940618006046202dc00306c1016600188d080af000c8534055800621fa029c00311c9013e0018a5c809b000c518404b80062942020c003163500f60018a968077000c4ee4039800626fa01ac003141500c60018a0e805f000c58f402780062eb2012c00317ad006e0018b88802f000c54440158006279a009c003132d00460018be6801b01c4001831d00ca282c29b800f03ca07bc005c533002d002623c80048007000c00680ab015211ac001c013063a002401281b10016005400b85610a3e000c7c58321100602543e08bf500220c44187400381de1f1c86880031406433453e40138036002c07787c70e32434400480150006004c01080d9005e010453e40138006001407787d10e821f1483787c721a2009c00986af1ace278a00dc00b01de1f1c86880030cf60084000831d004e006c009402797be280c01c8b148027000c4dc90cd1455002e0048531001500260138013006a03bc3e390d10e320024017803c8013004c01a80270076075c0048030808300d407787c70e324344001802f062e28aa01dc013004e02440438031806a03bc3e2906f0f8e1c648688003005e29f45158dd114b1004e0138003002a004c0188007012200a4043843b01ee002c1c780ef0f8e1dbc24e8ae9062e2e02018c013004e00540018bcf0e0a1f443a08003012243bc04382970491004e01381d7008203bc3e390d10062009c0eb8041001200ec07787c703ae43443c9801300961b34291812c8097000c00a8a7d04122c52004c0ef0f8a41bc3e390d10006005400482af00b600c400281cb0b4e29f45c086d112ed0106038800a804f193c01380510082002c07787c700961b82020c02700a2016c002804101de04243e38805092e43443b792330d9a045c04584d900fd01060018015024e20142af804f1ac60cc4731850e804f000c0208007004d0106001864f01de1f1c3e2922121a241bc08b8041063a0e2c00b8005169a20148668a0313fe169c64087c10bda0042020c0ef0f8e434408b80070032138c020804b900a145407787c70e32434400190cd0576280c4ff804d21e101060018015008228ac58a8181242d01060018e3b17be280c01cc27914f900c6366803c801300c46cc40038006002401c82a4803703bc3e8874103b23ec40204009854a006c07787c70f26019456a838f01be075c3d285fb000615ac21c40038096000c00480ef0f8e434409b80648097000c00480ef0f8e1e4c00d857b1d0a022c0018009003603bc3e387930a16012c0028003001203bc3e385fb21a248842bd864f00f2000c004801b01de1f1c3c98e8515aa0e3c3be831d06da005c025847b101a10c419182ab212611545fa86030b72169404d8e8c8097016c001404987ca0012001c57b0092434400185fb026e2012001c0030092014c32786e100a20a9400d80ef0f8a01548688793009602749098a0d13be124c56a40558c9e3b8c4e08985137a0444370865d0159014e02482a5003639743c9850b00c9000e152801b00921e4c08580070032000c72e806515aa0e3c05b80d28007001c00c810b054a006c02487930006012c02b805300aa0e3c21d843100e6057c0b085610cde) (ReplayFast.packedGroup 3 0xc34380401180823662007c001000e003c15d800300220794006914100d2202a00cc061003e332a00bc06b0b150046005800f000600040318039002a00c402280070026199c02e806d00320044347868d0a3e14ac2978275009204fc4bc82b70b5a07740f380cb00e5004e100803f0a3e14ac09f804880231fa43f790d10e321d0436692130fce323491a81dd008603e4137816f0255003e00780110025003e00b800b009a00d4006400b80e2017c005400180be0004038800b83de016c18e800a800300a4000800f0022004c00b81c900ea0144370873d1acd003e01480010096003c0e4807500a21f5c8db844f0e7a))) (q (ReplayFast.packedGroup 2 0x3c005802d005e001401b80450eee019c34b8010800b002c15d802f000200b402a8007001e000c01c85ff03ca011416480670e3a1c5c3958721236e1dd41128697007a01040048ecf002e0e3c255810700320074019800d00ca001418c40198032000a00bc00b007207942ff8016801f003c18f80010016) (q (ReplayFast.packedGroup 1 0x8c0064005800e001400080030652002400a866700260a5c006861b08f61202004c00303ca0f32003c001000e02442ed800f0be60082002c001000e) (ReplayFast.packedGroup 0 0x200ac003800d0006002c0374003800e001401880530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37762 : (runProg 6 (evenMask 217) (s37762,get4 s37762 0) p37762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h124 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s37762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u76 76),(R Z7707 u104 104),(R u1 Z3 1)⟩,⟨Z943,(R Z5301 u124 124),Z943,Z943⟩,⟨Z1837,(R Z5968 u68 68),Z1837,Z1837⟩,⟨Z2825,(R Z6674 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4466 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5410 u90 90) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6124,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3199 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z460,(R (R Z4784 u76 76) u90 90),Z460,Z460⟩,⟨Z1393,(R Z5628 u117 117),Z1393,Z1393⟩,⟨Z2306,Z6324,Z2306,Z2306⟩,⟨Z3506,Z7121,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5778 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,(R Z6476 u104 104),Z2579,Z2579⟩,⟨Z3739,(R Z7449 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4225,(R Z7751 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z5340 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1893 u38 38),(R Z6000 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6724 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4582 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5447,Z1196,Z1196⟩,⟨Z2166,Z6184,Z2166,Z2166⟩,⟨Z3324,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4807 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R Z5663 u107 107),Z1553,Z1553⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,⟨Z3572,Z7156,Z3572,Z3572⟩⟩,⟨⟨(R Z781 u14 14),(R Z5213 u107 107),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u102 Z1743 102),(R (R Z5805 u107 107) u124 124),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2629,Z6528,Z2629,Z2629⟩,⟨Z3789,(R Z7517 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4295 u90 90),Z7791,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5361 u90 90) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R Z6747 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5484 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2242,Z6220,Z2242,Z2242⟩,⟨Z3376,(R (R Z6875 u68 68) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4845 u76 76) u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5687,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6400,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,Z7245,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z827 1),(R Z5246 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R Z5831 u127 127),Z1770,Z1770⟩,⟨Z2658,(R Z6564 u28 28),Z2658,Z2658⟩,⟨Z3841,Z7581,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4342,(R Z7844 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5390 u90 90),Z1114,Z1114⟩,⟨(R Z2052 u38 38),(R Z6082 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3021 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4718 u117 117) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1365 u28 28),(R Z5597 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,Z6272,Z2258,Z2258⟩,⟨Z3427,(R Z7048 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1644,(R (R Z5757 u107 107) u117 117),Z1644,Z1644⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6438,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3666,(R Z7322 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u20 Z877 20),(R Z5278 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,(R (R Z5862 u124 124) u127 127),Z1820,Z1820⟩,⟨(R u20 Z2686 20),Z6622,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3878,Z7616,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4024 u76 76),(R Z7723 u104 104),(R u1 Z11 1)⟩,⟨(R Z966 u84 84),(R Z5306 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R Z5976 u68 68),Z1846,Z1846⟩,⟨Z2842,(R Z6688 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4486,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2141,Z6136,Z2141,Z2141⟩,⟨Z3231,(R Z6815 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5634 u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2321 u61 61),Z6334,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3519,(R Z7131 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R Z5198 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5788 u124 124) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,(R Z6494 u28 28),Z2585,Z2585⟩,⟨Z3760,Z7461,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4250 u127 127),(R (R Z7759 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5345 u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u102 Z1899 102),(R Z6008 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),(R Z6733 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R Z5464 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u110 110),(R Z6194 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3333,(R (R Z6847 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4826 u76 76),Z547,Z547⟩,⟨(R u29 Z1557 29),(R Z5671 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2412,Z6370,Z2412,Z2412⟩,⟨Z3589,(R Z7166 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z788 78),(R Z5218 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u102 Z1750 102),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2640,(R Z6538 u28 28),Z2640,Z2640⟩,⟨Z3806,(R Z7527 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4300 u90 90) u117 117),Z7801,(R u65 Z66 65)⟩,⟨Z1086,(R Z5375 u90 90),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4674,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5492 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2246,Z6228,Z2246,Z2246⟩,⟨Z3384,(R Z6881 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z629 78),(R Z4861 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,(R Z5696 u124 124),Z1606,Z1606⟩,⟨Z2455,(R Z6410 u28 28),Z2455,Z2455⟩,⟨Z3635,(R (R Z7252 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),Z5252,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5838,Z1788,Z1788⟩,⟨Z2663,Z6576,Z2663,Z2663⟩,⟨Z3860,(R Z7590 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4356 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1127 u118 118),(R (R Z5395 u90 90) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6092,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3031 57),(R (R Z6788 u68 68) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4768 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5611,Z1375,Z1375⟩,⟨Z2262,Z6288,Z2262,Z2262⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4883 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1655 u128 128),Z5762,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2509 57),Z6446,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,Z7400,Z3691,Z3691⟩⟩,⟨⟨Z897,(R (R Z5284 u107 107) u127 127),Z897,Z897⟩,⟨Z1824,(R Z5874 u68 68),Z1824,Z1824⟩,⟨(R u120 Z2704 120),(R Z6634 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3882,(R Z7643 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4041 u76 76) u124 124),(R (R Z7736 u28 28) u104 104),(R u1 Z17 1)⟩,⟨(R u20 Z971 20),(R Z5314 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1865 u104 104),(R Z5984 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2858 120),(R Z6713 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4505 u124 124),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1172 71),Z5436,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z6152 u104 104),Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6829 u28 28) u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R (R (R Z4795 u76 76) u90 90) u117 117),Z500,Z500⟩,⟨(R u29 Z1461 29),(R Z5639 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2342 u110 110),Z6344,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3531,(R Z7135 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z5202 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1720,(R (R Z5794 u107 107) u124 124),Z1720,Z1720⟩,⟨(R Z2607 u118 118),Z6506,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3775,Z7472,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4266 u90 90),(R Z7765 u28 28),(R u65 Z33 65)⟩,⟨(R u29 Z1032 29),(R (R Z5350 u90 90) u124 124),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6016 u68 68),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2950 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4619 u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R Z5471 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨Z3351,(R (R Z6858 u68 68) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z553,(R (R Z4834 u76 76) u117 117),Z553,Z553⟩,⟨(R u29 Z1566 29),(R Z5675 u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2423,Z6380,Z2423,Z2423⟩,⟨Z3596,Z7198,Z3596,Z3596⟩⟩,⟨⟨(R u78 Z800 78),Z5237,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1754,(R Z5819 u117 117),Z1754,Z1754⟩,⟨Z2646,(R Z6548 u28 28),Z2646,Z2646⟩,⟨Z3823,(R Z7547 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4310 u90 90) u127 127),Z7812,(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z5380 u90 90) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z6056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6760 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4690 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5502 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,Z6244,Z2250,Z2250⟩,⟨Z3390,Z6939,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4866 u76 76) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5701 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2463,Z6418,Z2463,Z2463⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R Z5268 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5845 u124 124),Z1797,Z1797⟩,⟨Z2668,Z6596,Z2668,Z2668⟩,⟨Z3864,(R Z7594 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6102,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z6793 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4774 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5616 u127 127),Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u107 107),Z6300,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3470,(R Z7085 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4888 u76 76) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5768,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6454 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7412,Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R Z5290 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1828,(R Z5954 u68 68),Z1828,Z1828⟩,⟨Z2735,Z6646,Z2735,Z2735⟩,⟨(R Z3895 u76 76),Z7669,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4190 u90 90),(R (R Z7743 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z5320 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5992 u28 28) u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6718 u68 68),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4510 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1183 20),(R Z5442 u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2160,Z6176,Z2160,Z2160⟩,⟨Z3320,(R (R Z6839 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z518,(R Z4801 u76 76),Z518,Z518⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5646 u127 127),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u62 Z2351 62),Z6354,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3564,Z7152,Z3564,Z3564⟩⟩,⟨⟨Z758,(R (R Z5207 u90 90) u127 127),Z758,Z758⟩,⟨(R Z1738 u38 38),(R (R Z5798 u107 107) u117 117),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2613,(R Z6516 u104 104),Z2613,Z2613⟩,⟨Z3782,Z7494,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4286 u90 90),(R Z7777 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5355 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6024 u68 68),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),(R (R Z6743 u68 68) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4641 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R (R Z5477 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,Z6212,Z2209,Z2209⟩,⟨Z3359,(R Z6865 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z561,(R (R Z4840 u76 76) u107 107),Z561,Z561⟩,⟨Z1584,Z5680,Z1584,Z1584⟩,⟨Z2431,Z6390,Z2431,Z2431⟩,⟨Z3613,(R Z7222 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5826 u124 124),Z1758,Z1758⟩,⟨Z2652,(R Z6556 u28 28),Z2652,Z2652⟩,⟨Z3833,Z7562,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,Z7827,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5384 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6776 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4704 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5589 u107 107),Z1358,Z1358⟩,⟨Z2254,(R Z6256 u28 28),Z2254,Z2254⟩,⟨Z3417,Z7032,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4870 u76 76) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1637,(R Z5753 u107 107),Z1637,Z1637⟩,⟨(R Z2479 u64 64),Z6428,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3658,Z7274,Z3658,Z3658⟩⟩,⟨⟨(R u20 Z866 20),Z5272,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1816 u107 107),(R Z5855 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2676 20),(R Z6610 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3874,(R Z7607 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6112,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6802 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z443,(R Z4779 u76 76),Z443,Z443⟩,⟨Z1389,(R (R Z5623 u107 107) u124 124),Z1389,Z1389⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6312 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3475,(R Z7102 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4894 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5773 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),Z6466,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7420,Z3722,Z3722⟩⟩,⟨⟨Z917,(R Z5294 u117 117),Z917,Z917⟩,⟨Z1833,(R Z5960 u68 68),Z1833,Z1833⟩,⟨(R Z2744 u61 61),(R Z6656 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7684,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4010 u76 76),(R Z7713 u104 104),(R u1 Z4 1)⟩,⟨Z958,(R Z5302 u127 127),Z958,Z958⟩,⟨Z1838,(R Z5970 u68 68),Z1838,Z1838⟩,⟨Z2836,(R Z6680 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R Z270 u38 38),Z4474,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),Z6128,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3206 126),(R Z6811 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4786 u76 76) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5630 u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6328,Z2310,Z2310⟩,⟨Z3510,(R Z7123 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z733 71),(R Z5193 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5781 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z6484,Z2581,Z2581⟩,⟨Z3752,(R Z7450 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4227,(R Z7752 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),(R Z5342 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1894 u38 38),(R Z6002 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2940 57),(R Z6727 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4586 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1199 20),Z5448,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2171,Z6188,Z2171,Z2171⟩,⟨Z3326,(R (R Z6844 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4809 u76 76) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u29 Z1554 29),Z5665,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2403,(R Z6364 u28 28),Z2403,Z2403⟩,⟨Z3574,Z7157,Z3574,Z3574⟩⟩,⟨⟨(R Z782 u14 14),Z5215,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1744 102),(R (R Z5806 u107 107) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2632,Z6532,Z2632,Z2632⟩,⟨Z3801,(R Z7522 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4297 u90 90) u117 117),(R Z7798 u104 104),(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5362 u90 90) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6750 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4654,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5487 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6222,Z2243,Z2243⟩,⟨Z3378,(R (R Z6876 u68 68) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4847 u76 76) u124 124),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5691 u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6404,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3620,(R Z7248 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),Z5248,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5833 u117 117) u124 124),Z1773,Z1773⟩,⟨Z2660,(R Z6566 u28 28),Z2660,Z2660⟩,⟨Z3854,Z7585,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4350,Z7849,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R Z5391 u90 90),Z1116,Z1116⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6084 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6785 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4719 u117 117) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,(R Z5608 u107 107),Z1369,Z1369⟩,⟨Z2259,(R Z6276 u104 104),Z2259,Z2259⟩,⟨Z3430,Z7049,Z3430,Z3430⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4879 u76 76) u117 117),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1646,(R (R Z5759 u107 107) u124 124),Z1646,Z1646⟩,⟨(R (R Z2505 u104 104) u128 128),Z6440,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3670,(R Z7358 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u20 Z879 20),(R Z5279 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1821,(R (R Z5864 u117 117) u124 124),Z1821,Z1821⟩,⟨(R u120 Z2693 120),Z6626,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3879,(R Z7623 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u76 76),Z7727,(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z5308 u117 117) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R Z5978 u68 68),Z1847,Z1847⟩,⟨(R Z2848 u56 56),Z6704,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4494,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1167 71),Z5431,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2143,Z6144,Z2143,Z2143⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6819 u28 28) u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4792 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5636 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2332,Z6336,Z2332,Z2332⟩,⟨Z3521,(R (R Z7132 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5199 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5789 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2586,(R Z6496 u28 28),Z2586,Z2586⟩,⟨Z3762,(R Z7463 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4254 u90 90),(R (R Z7761 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5346 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1902 102),(R (R Z6010 u68 68) u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),(R Z6734 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4603 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),Z5466,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2187 u110 110),(R Z6196 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3337,(R Z6849 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4828 u76 76),Z548,Z548⟩,⟨Z1558,(R Z5672 u107 107),Z1558,Z1558⟩,⟨Z2413,Z6372,Z2413,Z2413⟩,⟨Z3591,Z7167,Z3591,Z3591⟩⟩,⟨⟨Z794,(R Z5220 u124 124),Z794,Z794⟩,⟨(R u102 Z1751 102),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2642,(R Z6542 u28 28),Z2642,Z2642⟩,⟨Z3809,(R Z7529 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4306 u90 90) u124 124),(R Z7808 u104 104),(R u65 Z67 65)⟩,⟨Z1088,(R Z5376 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6756 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4675,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5493 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,⟨Z3385,(R Z6882 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z632 78),(R Z4862 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1614,(R Z5697 u127 127),Z1614,Z1614⟩,⟨Z2458,(R Z6412 u28 28),Z2458,Z2458⟩,⟨Z3641,(R Z7253 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5839 u117 117),Z1790,Z1790⟩,⟨Z2664,Z6580,Z2664,Z2664⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R Z4362 u124 124),Z163,Z163⟩,⟨(R Z1128 u118 118),(R (R Z5396 u90 90) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6789 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4769 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2264,Z6292,Z2264,Z2264⟩,⟨Z3446,Z7075,Z3446,Z3446⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4884 u76 76),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1656 u128 128),(R Z5764 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3692,(R Z7401 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z909,Z5285,Z909,Z909⟩,⟨Z1825,Z5890,Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6636 u104 104),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3883,(R Z7648 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4042 u76 76) u124 124),(R Z7737 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z5315 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5986 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6715 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4506 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5437,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,Z6160,Z2154,Z2154⟩,⟨Z3317,(R (R Z6834 u68 68) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R (R Z4797 u76 76) u90 90) u124 124),Z503,Z503⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5641 u124 124),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6348,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3534,(R Z7136 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z5203 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R (R Z5795 u107 107) u127 127),Z1726,Z1726⟩,⟨(R Z2608 u118 118),Z6508,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3776,(R Z7481 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4278 u90 90) u107 107),(R Z7768 u28 28),(R u65 Z34 65)⟩,⟨(R u29 Z1038 29),(R (R Z5351 u90 90) u127 127),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6018 u68 68),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2951 121),(R Z6740 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4624,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),(R Z5472 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2198,Z6204,Z2198,Z2198⟩,⟨Z3352,(R Z6859 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z555,(R (R Z4836 u76 76) u124 124),Z555,Z555⟩,⟨(R u29 Z1568 29),(R (R Z5676 u107 107) u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2425,(R Z6382 u104 104),Z2425,Z2425⟩,⟨Z3609,Z7199,Z3609,Z3609⟩⟩,⟨⟨(R Z809 u76 76),(R Z5238 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1755 102),(R Z5821 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2647,(R (R Z6550 u28 28) u104 104),Z2647,Z2647⟩,⟨Z3824,Z7548,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4311 u90 90) u127 127),(R Z7823 u104 104),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R Z5381 u90 90) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z6060,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6761 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4691 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5505 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2251,Z6248,Z2251,Z2251⟩,⟨Z3412,Z6950,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4867 u76 76) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5703 u117 117) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6420,Z2472,Z2472⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),Z5269,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R (R Z5848 u117 117) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2670 20),Z6600,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3866,(R Z7595 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4436 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5401 u90 90) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z6104,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3092 u64 64),(R Z6794 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4775 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5618 u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6304,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3471,(R Z7090 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4889 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5769,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6456 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R Z7413 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5291 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,(R Z5956 u68 68),Z1829,Z1829⟩,⟨Z2738,Z6648,Z2738,Z2738⟩,⟨Z3907,(R Z7678 u104 104),Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4203,(R Z7748 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z980 20),(R Z5321 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,(R Z5994 u68 68),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6719 u68 68),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4554 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5444,Z1184,Z1184⟩,⟨Z2161,Z6178,Z2161,Z2161⟩,⟨Z3321,(R (R Z6840 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4803 u76 76),Z519,Z519⟩,⟨(R u126 Z1541 126),(R (R Z5648 u117 117) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z6356,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3566,(R Z7153 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z777,Z5209,Z777,Z777⟩,⟨(R u102 Z1739 102),(R (R Z5800 u107 107) u124 124),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2620,Z6518,Z2620,Z2620⟩,⟨Z3783,(R Z7502 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u90 90),Z7778,(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5356 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6026 u68 68),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z6744 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4644 u124 124),Z334,Z334⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5479 u107 107) u124 124),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2210,(R Z6214 u104 104),Z2210,Z2210⟩,⟨Z3372,(R Z6866 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z564,(R Z4841 u76 76),Z564,Z564⟩,⟨Z1585,Z5681,Z1585,Z1585⟩,⟨(R (R Z2448 u107 107) u127 127),Z6392,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3614,Z7224,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z819 1),Z5242,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,(R Z5827 u127 127),Z1762,Z1762⟩,⟨Z2655,(R Z6558 u28 28),Z2655,Z2655⟩,⟨Z3835,Z7563,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4322,Z7828,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z6779 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z5591,Z1361,Z1361⟩,⟨Z2255,Z6260,Z2255,Z2255⟩,⟨Z3422,Z7042,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4871 u76 76) u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1638,(R Z5754 u107 107),Z1638,Z1638⟩,⟨Z2487,(R Z6430 u104 104),Z2487,Z2487⟩,⟨Z3661,Z7275,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z868 20),(R Z5273 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1817 u107 107),(R Z5856 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,(R Z6612 u104 104),Z2680,Z2680⟩,⟨Z3875,(R Z7613 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5406 u90 90) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6803 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4780 u76 76) u117 117),Z450,Z450⟩,⟨Z1390,Z5625,Z1390,Z1390⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4896 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5774,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3729,Z7437,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z919 20),(R Z5296 u124 124),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1834,(R Z5962 u68 68),Z1834,Z1834⟩,⟨(R u62 Z2777 62),Z6664,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7693 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u76 76) u107 107),Z7714,(R u1 Z5 1)⟩,⟨Z961,(R Z5303 u117 117),Z961,Z961⟩,⟨Z1842,(R Z5972 u68 68),Z1842,Z1842⟩,⟨Z2837,(R Z6682 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u102 Z286 102),(R Z4478 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z6813 u68 68) u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4787 u76 76) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5631 u127 127),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2316 u61 61),(R Z6330 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3512,(R Z7129 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z736 71),(R Z5195 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5784 u117 117) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6488,Z2582,Z2582⟩,⟨Z3754,(R Z7452 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4230,(R Z7755 u28 28),(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5343 u90 90) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1895 u38 38),(R Z6004 u68 68),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6729 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R Z5452 u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2177,Z6190,Z2177,Z2177⟩,⟨Z3328,(R (R Z6845 u28 28) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4811 u76 76) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u29 Z1555 29),Z5666,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨Z3575,(R Z7163 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z783,Z5216,Z783,Z783⟩,⟨Z1746,(R (R Z5809 u107 107) u124 124),Z1746,Z1746⟩,⟨Z2633,(R Z6534 u28 28),Z2633,Z2633⟩,⟨Z3803,(R Z7524 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4298 u90 90) u117 117),Z7799,(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5373 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6042,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),(R Z6751 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4666 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨Z3380,(R Z6878 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4848 u76 76) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1604 u127 127),(R Z5692 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6406,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3632,(R Z7249 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R Z5249 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,(R (R Z5834 u117 117) u127 127),Z1779,Z1779⟩,⟨Z2661,(R Z6568 u28 28),Z2661,Z2661⟩,⟨Z3858,(R Z7588 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4353 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1124 u118 118),(R Z5392 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6086,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),(R Z6786 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4729 u124 124) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5609,Z1372,Z1372⟩,⟨Z2260,Z6280,Z2260,Z2260⟩,⟨Z3439,Z7050,Z3439,Z3439⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4881 u76 76) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1649,(R (R Z5760 u107 107) u127 127),Z1649,Z1649⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6442,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3689,Z7394,Z3689,Z3689⟩⟩,⟨⟨Z882,(R Z5280 u107 107),Z882,Z882⟩,⟨Z1822,(R (R Z5868 u124 124) u127 127),Z1822,Z1822⟩,⟨Z2695,Z6628,Z2695,Z2695⟩,⟨Z3880,(R Z7624 u104 104),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u76 76),Z7728,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z5309 u117 117) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1852,(R Z5980 u68 68),Z1852,Z1852⟩,⟨(R Z2850 u56 56),Z6708,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z290 78),Z4495,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),Z5433,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z6148,Z2147,Z2147⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6822 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4793 u76 76) u90 90),Z493,Z493⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5637 u127 127),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2336,Z6340,Z2336,Z2336⟩,⟨Z3522,(R Z7133 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R Z5200 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5790 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6498,Z2589,Z2589⟩,⟨Z3763,(R Z7469 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4262 u90 90),(R Z7763 u28 28),(R u65 Z31 65)⟩,⟨Z1023,(R Z5347 u90 90),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R (R Z6012 u68 68) u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6735 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4614 u107 107) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5467,Z1222,Z1222⟩,⟨(R Z2188 u110 110),Z6198,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3339,(R Z6852 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z550,(R (R Z4829 u76 76) u107 107),Z550,Z550⟩,⟨Z1560,(R Z5673 u107 107),Z1560,Z1560⟩,⟨Z2415,Z6374,Z2415,Z2415⟩,⟨Z3593,(R Z7192 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z798 78),(R Z5221 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1752,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1752,Z1752⟩,⟨Z2644,(R Z6544 u28 28),Z2644,Z2644⟩,⟨Z3818,(R Z7530 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4307 u90 90) u124 124),(R Z7809 u104 104),(R u65 Z68 65)⟩,⟨Z1095,(R Z5377 u90 90),Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),(R Z6757 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4686 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),(R Z5495 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2248,Z6236,Z2248,Z2248⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩,⟨⟨(R Z651 u93 93),(R Z4863 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6414,Z2459,Z2459⟩,⟨Z3642,(R Z7254 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R Z5256 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5841 u124 124),Z1791,Z1791⟩,⟨Z2665,(R Z6584 u104 104),Z2665,Z2665⟩,⟨Z3862,(R (R Z7592 u28 28) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5397 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6098,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z6790 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4771 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5613 u117 117),Z1378,Z1378⟩,⟨Z2279,Z6294,Z2279,Z2279⟩,⟨Z3449,Z7078,Z3449,Z3449⟩⟩,⟨⟨Z705,(R (R Z4885 u76 76) u117 117),Z705,Z705⟩,⟨(R Z1658 u128 128),(R Z5766 u124 124),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2518 57),Z6450,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7404,Z3696,Z3696⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5286,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1826,Z5902,Z1826,Z1826⟩,⟨Z2723,Z6638,Z2723,Z2723⟩,⟨Z3884,(R Z7650 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4044 u76 76) u124 124),(R Z7738 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R Z5317 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5988 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u120 Z2911 120),(R Z6716 u68 68),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4507 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5439 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6168,Z2157,Z2157⟩,⟨Z3318,(R Z6835 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z514,(R (R (R Z4798 u76 76) u90 90) u127 127),Z514,Z514⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5642 u127 127),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2345 u110 110),Z6350,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5204 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u38 38),(R Z5796 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2611 u118 118),Z6512,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3778,Z7483,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4280 u90 90) u107 107),Z7769,(R u1 Z36 1)⟩,⟨Z1046,(R Z5353 u90 90),Z1046,Z1046⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6020 u68 68),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R Z6741 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4630,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5474 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨Z3353,(R Z6861 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z557,(R (R Z4837 u76 76) u127 127),Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R Z5678 u107 107) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2427,(R Z6384 u104 104),Z2427,Z2427⟩,⟨Z3610,(R Z7217 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨(R u102 Z1756 102),(R Z5822 u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2649,(R (R Z6552 u28 28) u104 104),Z2649,Z2649⟩,⟨Z3825,(R Z7557 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4312 u90 90) u127 127),(R Z7824 u104 104),Z88⟩,⟨(R Z1102 u30 30),(R (R Z5382 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6062 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6762 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4702 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1353,(R (R Z5508 u124 124) u127 127),Z1353,Z1353⟩,⟨Z2252,Z6252,Z2252,Z2252⟩,⟨Z3413,(R Z6961 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4868 u76 76) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1633,(R (R Z5704 u117 117) u127 127),Z1633,Z1633⟩,⟨(R Z2475 u64 64),Z6422,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3651,(R Z7267 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z859,Z5270,Z859,Z859⟩,⟨Z1814,(R (R Z5849 u117 117) u127 127),Z1814,Z1814⟩,⟨Z2674,Z6602,Z2674,Z2674⟩,⟨Z3868,(R Z7596 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4446,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z6108,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6795 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R Z4777 u76 76),Z436,Z436⟩,⟨Z1387,(R Z5619 u107 107),Z1387,Z1387⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6308,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4892 u76 76) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R Z5770 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6460,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7416,Z3716,Z3716⟩⟩,⟨⟨(R Z915 u90 90),Z5292,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1830,(R Z5957 u68 68),Z1830,Z1830⟩,⟨(R Z2740 u61 61),Z6650,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨(R Z3939 u107 107),Z7682,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4206,(R (R Z7749 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R (R Z5323 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1885,(R Z5996 u68 68),Z1885,Z1885⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6720 u68 68),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),(R Z5445 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2162,Z6180,Z2162,Z2162⟩,⟨Z3322,(R (R Z6841 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨Z531,(R (R Z4804 u76 76) u107 107),Z531,Z531⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5649 u117 117) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2360 62),Z6358,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩,⟨⟨(R Z779 u14 14),Z5210,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1740,(R (R Z5801 u107 107) u127 127),Z1740,Z1740⟩,⟨Z2623,Z6522,Z2623,Z2623⟩,⟨Z3786,(R Z7512 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4290 u90 90),Z7780,(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5357 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z6028 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z6745 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4646 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5480 u107 107) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2212,(R Z6216 u104 104),Z2212,Z2212⟩,⟨Z3373,(R Z6867 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z572 u28 28),(R Z4842 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1600 u93 93),(R Z5685 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2449 u107 107),Z6394,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z7241,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5828 u117 117),Z1765,Z1765⟩,⟨Z2656,(R Z6560 u28 28),Z2656,Z2656⟩,⟨Z3837,(R Z7568 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,Z7829,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z6076,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z6780 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4707 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),Z5592,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨Z3424,(R Z7043 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1640,(R Z5755 u107 107),Z1640,Z1640⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6432 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3663,Z7287,Z3663,Z3663⟩⟩,⟨⟨Z873,(R Z5275 u124 124),Z873,Z873⟩,⟨Z1818,(R (R Z5858 u117 117) u124 124),Z1818,Z1818⟩,⟨(R u20 Z2681 20),Z6614,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3876,Z7614,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,(R Z4462 u124 124),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6116,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3191 62),(R Z6806 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z454,(R (R Z4782 u76 76) u124 124),Z454,Z454⟩,⟨Z1391,Z5626,Z1391,Z1391⟩,⟨Z2297,Z6318,Z2297,Z2297⟩,⟨Z3503,(R Z7108 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5775 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2564,Z6472,Z2564,Z2564⟩,⟨Z3733,(R Z7444 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z922 20),(R Z5297 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1835,(R Z5964 u68 68),Z1835,Z1835⟩,⟨(R u62 Z2781 62),Z6668,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3990 u76 76),(R Z7695 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4022 u76 76),Z7716,(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5305 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1844,(R Z5974 u68 68),Z1844,Z1844⟩,⟨Z2840,(R Z6684 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z287 78),(R Z4480 u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z6132 u28 28),Z2140,Z2140⟩,⟨Z3230,(R Z6814 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4789 u76 76) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5632,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2318 u61 61),(R Z6332 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3515,(R Z7130 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z739 71),(R Z5196 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,Z6492,Z2584,Z2584⟩,⟨Z3756,Z7457,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4239 u117 117),(R Z7758 u28 28),(R u65 Z28 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5344 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1897,(R Z6006 u68 68),Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R Z6731 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R Z5453 u127 127),Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z6192,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3331,(R (R Z6846 u28 28) u68 68),Z3331,Z3331⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4812 u76 76) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u29 Z1556 29),(R Z5670 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2407,Z6368,Z2407,Z2407⟩,⟨Z3579,(R Z7165 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z787 78),Z5217,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u102 Z1749 102),(R (R Z5810 u107 107) u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2635,(R Z6536 u28 28),Z2635,Z2635⟩,⟨Z3805,(R (R Z7526 u28 28) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4299 u90 90) u117 117),Z7800,(R u1 Z45 1)⟩,⟨Z1083,(R Z5374 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1990 7),Z6044,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6753 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4670 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,(R Z5490 u117 117),Z1296,Z1296⟩,⟨Z2245,Z6226,Z2245,Z2245⟩,⟨Z3382,(R Z6879 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4859 u76 76) u107 107),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5693,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨Z3633,(R Z7250 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),Z5250,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5837 u124 124) u127 127),Z1787,Z1787⟩,⟨Z2662,Z6572,Z2662,Z2662⟩,⟨Z3859,(R Z7589 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4354 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1126 u118 118),(R (R Z5393 u90 90) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u56 56),Z6090,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3030 57),(R Z6787 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4730 u124 124) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5610,Z1373,Z1373⟩,⟨Z2261,Z6284,Z2261,Z2261⟩,⟨Z3443,(R Z7058 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4882 u76 76) u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1654 u128 128),Z5761,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z6444,Z2507,Z2507⟩,⟨Z3690,Z7398,Z3690,Z3690⟩⟩,⟨⟨Z884,(R (R Z5283 u107 107) u124 124),Z884,Z884⟩,⟨Z1823,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1823,Z1823⟩,⟨(R u120 Z2698 120),Z6632,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3881,Z7627,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4035 u76 76) u117 117),(R Z7734 u28 28),(R u1 Z16 1)⟩,⟨Z969,(R (R Z5312 u124 124) u127 127),Z969,Z969⟩,⟨Z1858,(R Z5982 u68 68),Z1858,Z1858⟩,⟨(R u120 Z2857 120),Z6712,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4498 u117 117),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1171 71),Z5435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,(R Z6150 u104 104),Z2149,Z2149⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6825 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4794 u76 76) u90 90),Z496,Z496⟩,⟨(R u29 Z1458 29),Z5638,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,⟨Z3528,(R Z7134 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z5201 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5792 u107 107) u117 117),Z1712,Z1712⟩,⟨Z2602,Z6500,Z2602,Z2602⟩,⟨Z3769,Z7470,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u90 90),(R Z7764 u28 28),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5348 u90 90) u117 117),Z1027,Z1027⟩,⟨(R u102 Z1957 102),(R Z6014 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2949 121),(R Z6737 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4618 u107 107) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1223 120),(R Z5469 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,Z6200,Z2194,Z2194⟩,⟨Z3341,(R Z6856 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z551,(R Z4832 u76 76),Z551,Z551⟩,⟨(R u29 Z1564 29),(R Z5674 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2420,Z6376,Z2420,Z2420⟩,⟨Z3594,Z7195,Z3594,Z3594⟩⟩,⟨⟨(R u78 Z799 78),Z5235,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1753,Z5817,Z1753,Z1753⟩,⟨Z2645,(R Z6546 u28 28),Z2645,Z2645⟩,⟨Z3821,Z7532,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4309 u90 90) u127 127),(R Z7810 u104 104),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R Z5378 u90 90) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z6054,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6759 u68 68) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4687 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1313 u30 30),(R Z5498 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2249,Z6240,Z2249,Z2249⟩,⟨Z3388,(R Z6896 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4864 u76 76) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5700 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z6416,Z2461,Z2461⟩,⟨Z3644,(R Z7256 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R Z5257 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1794,(R Z5842 u127 127),Z1794,Z1794⟩,⟨Z2666,Z6592,Z2666,Z2666⟩,⟨Z3863,(R Z7593 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4422,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5398 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6791 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5615 u124 124),Z1379,Z1379⟩,⟨(R (R Z2289 u107 107) u124 124),Z6296,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3469,Z7079,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4887 u76 76) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5767 u127 127),Z1659,Z1659⟩,⟨Z2530,Z6452,Z2530,Z2530⟩,⟨Z3708,(R Z7406 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5288 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5918,Z1827,Z1827⟩,⟨Z2729,Z6644,Z2729,Z2729⟩,⟨Z3886,Z7663,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4046 u76 76) u127 127),(R Z7741 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),(R (R Z5318 u90 90) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5990 u28 28) u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6717 u68 68),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4508 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5441 u124 124),Z1182,Z1182⟩,⟨Z2159,Z6172,Z2159,Z2159⟩,⟨Z3319,(R Z6836 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z515,(R Z4800 u76 76),Z515,Z515⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5645 u124 124),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6352,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3563,(R Z7147 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z754,(R (R Z5206 u90 90) u124 124),Z754,Z754⟩,⟨(R Z1735 u38 38),(R Z5797 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2612 u118 118),(R Z6514 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4282 u90 90),Z7772,(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R (R Z5354 u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z6022 u68 68),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),(R Z6742 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4636 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨Z2207,Z6208,Z2207,Z2207⟩,⟨Z3355,(R (R Z6864 u68 68) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z559,(R Z4839 u76 76),Z559,Z559⟩,⟨Z1578,(R (R Z5679 u107 107) u127 127),Z1578,Z1578⟩,⟨Z2429,Z6386,Z2429,Z2429⟩,⟨Z3611,Z7220,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1757 102),(R Z5824 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2651,(R Z6554 u28 28),Z2651,Z2651⟩,⟨Z3830,(R Z7558 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R Z7825 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5383 u90 90) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6775 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4703 u124 124),Z387,Z387⟩,⟨Z1355,Z5588,Z1355,Z1355⟩,⟨Z2253,(R Z6254 u28 28),Z2253,Z2253⟩,⟨Z3415,(R Z6997 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4869 u76 76) u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1634,(R (R Z5707 u124 124) u127 127),Z1634,Z1634⟩,⟨(R Z2477 u64 64),Z6424,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3656,(R Z7273 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z864,Z5271,Z864,Z864⟩,⟨(R Z1815 u107 107),(R (R Z5852 u124 124) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2675 20),Z6604,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3873,Z7605,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4447,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5403 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6796 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨Z1388,(R (R Z5621 u107 107) u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6310 u28 28),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3473,Z7100,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4893 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5772 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6464,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,(R Z7418 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5293,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,(R Z5958 u68 68),Z1831,Z1831⟩,⟨(R Z2741 u61 61),Z6652,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨(R Z3982 u76 76),Z7683,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4224,(R Z7750 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z983 20),(R (R Z5326 u90 90) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1888,(R Z5998 u68 68),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z6721 u28 28) u68 68),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4571,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),Z5446,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2164,Z6182,Z2164,Z2164⟩,⟨Z3323,(R (R Z6842 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z540 u76 76),(R Z4806 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5652 u124 124) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3570,Z7155,Z3570,Z3570⟩⟩,⟨⟨(R Z780 u14 14),Z5212,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1741,(R Z5802 u107 107),Z1741,Z1741⟩,⟨Z2625,Z6524,Z2625,Z2625⟩,⟨Z3787,Z7515,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4291 u90 90),(R Z7787 u104 104),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5359 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6032,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R Z6746 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4648 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5482,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2213,Z6218,Z2213,Z2213⟩,⟨Z3375,(R (R Z6874 u68 68) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4843 u76 76),Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5686 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6396,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3616,(R Z7243 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z5245 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R Z5830 u124 124),Z1767,Z1767⟩,⟨Z2657,(R Z6562 u28 28),Z2657,Z2657⟩,⟨Z3840,(R Z7578 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4335 u107 107),(R Z7843 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1113,Z1113⟩,⟨(R Z2024 u104 104),Z6080,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),(R Z6782 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4715 u117 117) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5596 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,Z6268,Z2257,Z2257⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1643,(R Z5756 u107 107),Z1643,Z1643⟩,⟨(R (R Z2503 u110 110) u128 128),Z6434,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3665,(R Z7310 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z875 20),(R Z5276 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,(R (R Z5859 u117 117) u127 127),Z1819,Z1819⟩,⟨(R u20 Z2682 20),Z6620,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3877,Z7615,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4464 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6120,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6807 u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4783 u76 76) u127 127),Z456,Z456⟩,⟨Z1392,Z5627,Z1392,Z1392⟩,⟨Z2299,Z6322,Z2299,Z2299⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5777 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6474 u104 104),Z2576,Z2576⟩,⟨Z3735,(R Z7446 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z926 20),(R Z5299 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1836,(R Z5966 u68 68),Z1836,Z1836⟩,⟨(R u62 Z2790 62),Z6672,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3998 u76 76),Z7705,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37762 ok37762)
